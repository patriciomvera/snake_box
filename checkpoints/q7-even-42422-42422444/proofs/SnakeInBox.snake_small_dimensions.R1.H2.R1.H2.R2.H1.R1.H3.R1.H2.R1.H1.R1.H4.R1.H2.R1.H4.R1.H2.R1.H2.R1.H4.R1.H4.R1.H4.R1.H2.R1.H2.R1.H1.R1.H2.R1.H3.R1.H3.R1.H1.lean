import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39797 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 137454523727976) (lf 1106053)) (node (lf 100617059377319) (lf 9371864816135868874792) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 78072573599758) (lf 114912455614601) (lf 114912455614601)) (node (lf 942187) (lf 84671925010446) (lf 942187) (lf 942187))) (node (node (lf 1207006483456327693) (lf 3318163) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 96768768655502) (lf 9298059828740921819182) (lf 96768768655502) (lf 96768768655502)) (node (lf 5302181903) (lf 17248583748) (lf 5302181903) (lf 5302181903)) (node (lf 8523751503) (lf 9076897040647423164430) (lf 8523751503) (lf 8523751503))) (node (node (lf 7674638256168252833928) (lf 1117010368419266646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 8855355999663247949896) (lf 16711622839) (lf 16711622839)) (node (lf 14564368581) (lf 6124958618387998687240) (lf 14564368581) (lf 14564368581)) (node (lf 136905775440055) (lf 8560027925209495666714) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10478020867438799962124) (lf 8855355975473992138780) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105505) (lf 9372063014101892137072) (lf 2105505) (lf 2105505)) (node (lf 138003407855771) (lf 639588114377064460) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 7748524313849688014884) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 9076897073632771997770) (lf 13221798021)) (node (lf 57727112241189) (lf 7527055302971760164908) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 141300532297750) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 738668411462385678) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3309929) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686383) (lf 9298239972726016966702) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 16509747233) (lf 7583965263) (lf 7583965263)) (node (lf 140753663492272) (lf 882795691481792534) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 116560313385092) (lf 9150404794865009737744) (lf 116560313385092) (lf 116560313385092)) (node (lf 8389107765) (lf 9372081006510169096264) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415303) (lf 909801896485765128) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 111061009776666) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915343) (lf 9371729702649489375262) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377215173) (lf 10805641224) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853205) (lf 1098955282677153804) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 11140956198) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1188989886728962057) (lf 3522881) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318121808009) (lf 8855355984270085161004) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058123378647646346) (lf 1157536165243994138) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835915977) (lf 134149948997646) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96216999387271) (lf 3178869) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363716799950966136868) (lf 9372026952319524274228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 1157552660871446598) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 13153894422) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210760) (lf 7526983234382605828120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 9372062994310682837068) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 91268592222216) (lf 8120901657) (lf 8120901657)) (node (lf 68727732068443) (lf 9002902905366661087258) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1319071) (lf 9150666011339979096094) (lf 1319071) (lf 1319071)) (node (lf 179226167279687) (lf 1157516373094875148) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523604047) (lf 111060070252556) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 9076897053841562697766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793297612932) (lf 3490121) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 9298239971626505338924) (lf 59927477723149) (lf 59927477723149)) (node (lf 112713566560397) (lf 1125990077601628196) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255266891) (lf 7748542316153569624078) (lf 8255266891) (lf 8255266891))) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 9150666024534118629430) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 1157562557281550418) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982617780) (lf 111057922768918) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 102815008792731) (lf 9372062965723380514840) (lf 102815008792731) (lf 102815008792731)) (node (lf 499761) (lf 9298239993616737894484) (lf 499761) (lf 499761)) (node (lf 67626072694811) (lf 7748524298456525225992) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578660539) (lf 91270471270436) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125905424130181) (lf 7600878305864728363048) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 1157509776159227918) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 9076897039547911536652) (lf 729169) (lf 729169)) (node (lf 3326223) (lf 135253218738246) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 135256305746036) (lf 1597575)) (node (lf 127005875314855) (lf 8855392010868080934952) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455598217) (lf 1098966829294845966) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876163) (lf 7748326143371455447054) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 3490145) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719405) (lf 9150503890549486485550) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 13557309514) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648386740367212622) (lf 747682203089190934) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 10537345157) (lf 1144052856904466556) (lf 10537345157) (lf 10537345157)) (node (lf 12416524441) (lf 8855365006862502707272) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 7453124191697502322696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371723990) (lf 9224110711864247484442) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10478164998020239958028) (lf 9371927859933582409756) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1663171) (lf 141300398063649) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675162) (lf 7748272099076415275020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 9224263839749136498724) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3506473) (lf 9076843034835289964626) (lf 11208351879)) (node (lf 89462576903014139050622984) (lf 9371729710346070769708) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486246156383649867) (lf 141302814277654) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16577781927) (lf 7231871352502177021966) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653521) (lf 9372080992216517935150) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 17249026170) (lf 7583965257) (lf 7583965257)) (node (lf 8255348851) (lf 1044925280483049494) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838675991) (lf 9371864802941729341456) (lf 5838675991) (lf 5838675991)) (node (lf 12685107381) (lf 8855392030659290234956) (lf 12685107381) (lf 12685107381)) (node (lf 135804653068487) (lf 6051225685288554807304) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456441) (lf 134150754304026) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572614550798358) (lf 9371765731446508404766) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747289221) (lf 1157536164036034568) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 84671790792716) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 7305793449980110340134) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92919001325703) (lf 3227973) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289417) (lf 7896134299634698403884) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 1157560354500165658) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 7453367389375915655182) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198697611) (lf 3342709) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515701) (lf 9371846809433940754486) (lf 1515701) (lf 1515701)) (node (lf 6107603027) (lf 1157562556476244038) (lf 6107603027) (lf 6107603027)) (node (lf 13724936103172250681428) (lf 15570108438) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 972878685320454280) (lf 6715371531134182948888) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341855) (lf 8855401038958056620110) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 107761266884616) (lf 14564384921) (lf 14564384921)) (node (lf 69827243696187) (lf 8560235090792355086362) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1351717) (lf 8855211866882985787432) (lf 1351717) (lf 1351717)) (node (lf 113812943986823) (lf 882794047046451212) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070927) (lf 134149814779916) (lf 14967070927) (lf 14967070927)) (node (lf 3227913) (lf 111063828348996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10403029131) (lf 3244363) (lf 10403029131) (lf 10403029131)) (node (lf 846773498580074636) (lf 7600869301964008489006) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769924) (lf 17248337958) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792478797) (lf 9076707889463073259534) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82209907429036952849055752) (lf 3244411) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 8855337977568157040698) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262711230546) (lf 1157562558757945448) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 1044950569250865174) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 6862900449926877265948) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 8855419057754612645974) (lf 1564857) (lf 1564857)) (node (lf 121510733439179) (lf 9224263824355973709832) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052860663316666) (lf 9076545771971115532324) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 810742502202318980) (lf 9371765736944066543656) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729796874311) (lf 747686058359308302) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827025) (lf 9529638926) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 13556875338) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1122437) (lf 3260709) (lf 8560199086184591867974) (lf 1122437)) (node (lf 1035927981531660455) (lf 8855419032465845207080) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107132035209) (lf 1157562552718147598) (lf 128107132035209) (lf 128107132035209)) (node (lf 128658297356482) (lf 9076491716680959082510) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 86321394720901) (lf 3195235) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702993) (lf 9150512897748741242926) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 14093918290) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1974385) (lf 945840589646282774) (lf 1974385) (lf 1974385))) (node (node (lf 14295670937) (lf 6346391609265000529936) (lf 14295670937) (lf 14295670937)) (node (lf 67624193450011) (lf 8855401035659521736776) (lf 67624193450011) (lf 67624193450011)) (node (lf 47834326425623) (lf 9002650693891923230728) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050110474928310) (lf 7748380193164053757978) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 103914386186381) (lf 6715371534432717832222) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463857270853) (lf 141303619682337) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869909) (lf 738667307118805004) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 9003056033251550101540) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3424565) (lf 9224471030620763357266) (lf 1122313)) (node (lf 101716168335525) (lf 8043618180232095678508) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509478091) (lf 141304022384662) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642313) (lf 9002758783581515202574) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 12483739828) (lf 8855337974269622157364) (lf 12483739828) (lf 12483739828)) (node (lf 14027448521) (lf 1157540566109143108) (lf 14027448521) (lf 14027448521)) (node (lf 8255332435) (lf 1125990074983677974) (lf 8255332435) (lf 8255332435))) (node (node (lf 3691241495) (lf 5829873772398985314328) (lf 3691241495) (lf 3691241495)) (node (lf 12685058221) (lf 9298122895628379537484) (lf 12685058221) (lf 12685058221)) (node (lf 1108004270019068102) (lf 8559982879317617229832) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302812360888) (lf 7748515301152875118618) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999887088878043278) (lf 9371783745845017919518) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8412634141899923931268) (lf 1157559253780561928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832738461) (lf 6125057699778824273932) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 9076680881059448520742) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111941) (lf 3162439) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118005452542083208) (lf 8855392013067104190508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 882795697723179044) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 9076680867865308987406) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198828687) (lf 3277175) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443220149) (lf 8855364996966898057270) (lf 16443220149) (lf 16443220149)) (node (lf 7718264915) (lf 141300801044554) (lf 7718264915) (lf 7718264915)) (node (lf 136905641205973) (lf 16778215446) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 50029859676187) (lf 9371729699350954491928) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 8855419053356566134862) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 127552476479496) (lf 16711885001) (lf 16711885001)) (node (lf 114248065300118170422165562) (lf 9224317877447106904090) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 160532187643941) (lf 7895990182247599030312) (lf 160532187643941) (lf 160532187643941)) (node (lf 127008023109831) (lf 945844441829752844) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114587351) (lf 8560181039900245147660) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 134153572876356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13624369291) (lf 3277139) (lf 13624369291) (lf 13624369291)) (node (lf 103365704188044) (lf 9371765740242601426990) (lf 103365704188044) (lf 103365704188044)) (node (lf 990904631520952460) (lf 1157540564095877158) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930605) (lf 9002956941965119864846) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97316511015049) (lf 3441021) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107989974287311014) (lf 9371873833230728282170) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368595) (lf 1157560360539963508) (lf 14564368595) (lf 14564368595)) (node (lf 66528440148023) (lf 1108019656671526934) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073868939) (lf 9297870667660967264284) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548473) (lf 9372062999808240975958) (lf 1548473) (lf 1548473)) (node (lf 138003542139035) (lf 9224281838754483224584) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 111061680865316) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1026919682631049348) (lf 7527172394363048755240) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485877828) (lf 10805690382) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810641) (lf 945833992576483342) (lf 1810641) (lf 1810641)) (node (lf 3375385) (lf 127557442535506) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 11074117765) (lf 3211559) (lf 945866979670638666) (lf 11074117765)) (node (lf 1384489) (lf 9372026945722454507560) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 270358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 7305649321597894688782) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9150548926545760272430) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 884769) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129722695761) (lf 1107970178647539734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295670917) (lf 9371720687753653223440) (lf 14295670917) (lf 14295670917)) (node (lf 16845889723) (lf 9298239987019668127816) (lf 16845889723) (lf 16845889723)) (node (lf 65426780905495) (lf 747672307484508168) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077785) (lf 9076545766473557393434) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117414157133615939724) (lf 9371720695450234617886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521466949) (lf 1157503178686709768) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369941) (lf 909804095509020684) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 108862791794726) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 7527172396562072010796) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314800843) (lf 17248239642) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068098120) (lf 111060204470286) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1216014783430770703) (lf 3441009) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1523894) (lf 8855392017465150701620) (lf 1523894) (lf 1523894)) (node (lf 16174948557) (lf 1157560357318737988) (lf 16174948557) (lf 16174948557)) (node (lf 66528306159669) (lf 91266713174038) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10256777044239291973655) (lf 9371648634557661675544) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16980091053) (lf 9150666036628746534988) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 9224065665972369047560) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 9224254827052323602458) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 8855364983772758523934) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 725164211797442572) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 7453232280287582666764) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 9002920926362240368678) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 3293511) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 9150566939844758159404) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 1157552658589745188) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255283307) (lf 891790798793261070) (lf 8255283307) (lf 8255283307))) (node (node (lf 7600842271574581174410) (lf 3408249) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443187381) (lf 8855401025763917086774) (lf 16443187381) (lf 16443187381)) (node (lf 117661972979906) (lf 1157552661676752978) (lf 117661972979906) (lf 117661972979906)) (node (lf 139104664330421) (lf 1107993268392067094) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3959676955) (lf 9371864807339775852568) (lf 3959676955) (lf 3959676955)) (node (lf 12819226783) (lf 9372026966613175435342) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978123) (lf 137448081276936) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067163835) (lf 1125984577426128922) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 95119098552453) (lf 9297942731852075089960) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 1157559254048997388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587295) (lf 9002956940865608237068) (lf 17114587295) (lf 17114587295)) (node (lf 3162383) (lf 115462009143366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 42333143965709) (lf 3473749) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154436111) (lf 9371783754641110941742) (lf 3154436111) (lf 3154436111)) (node (lf 5302214727) (lf 1157560355305472038) (lf 5302214727) (lf 5302214727)) (node (lf 13429788193594314407980) (lf 9224416950041839468558) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114910844559501) (lf 3506559) (lf 114910844559501) (lf 114910844559501)) (node (lf 8120639513) (lf 9371927876426256826426) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 7748263089678137262088) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086666477846582) (lf 90170288537626) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 981886983818403978) (lf 9371765730346996776988) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515697) (lf 9372026973210245202010) (lf 1515697) (lf 1515697)) (node (lf 122610245001371) (lf 9224317867551502254088) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672658288700) (lf 134151425392676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1324087980348211239) (lf 8855337967672552390696) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125765) (lf 1157532865903755278) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105561) (lf 1107963581577740302) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 137453047332946) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1138821) (lf 3490077) (lf 16375513196) (lf 1138821)) (node (lf 96218610196615) (lf 7896134297435675148328) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906183) (lf 88520216379406) (lf 128107668906183) (lf 128107668906183)) (node (lf 23757471850) (lf 7231817309306648477710) (lf 23757471850) (lf 23757471850))) (node (node (lf 1207006484530069517) (lf 3408225) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 104465417232526) (lf 9371846805035894243374) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858300615) (lf 13288128545) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523751471) (lf 9224470993237368012814) (lf 8523751471) (lf 8523751471))) (node (node (lf 221207) (lf 1135039060579942512) (lf 221207) (lf 221207)) (node (lf 12416622761) (lf 9150503904843137646664) (lf 12416622761) (lf 12416622761)) (node (lf 16443449557) (lf 78074452492296) (lf 16443449557) (lf 16443449557)) (node (lf 136905775308983) (lf 738675008532152346) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164982626875817996) (lf 9371864809538799108124) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445588753034933305504) (lf 9372081028500401651824) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003407790235) (lf 6051171644292049518604) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345000124) (lf 8560181053094384680996) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597689991) (lf 3408169) (lf 9224471026222716846154) (lf 9597689991)) (node (lf 57727112241161) (lf 7600842279266732589100) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 141300800765974) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 9002749776382260445198) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 3342697) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686313) (lf 9372026949020989390894) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 17248993398) (lf 5436448841) (lf 5436448841)) (node (lf 140753663295664) (lf 891802890870751254) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 116560313417860) (lf 9371765723749927010320) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094009373) (lf 8855365009061525962828) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 945830694041600008) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 115459056353306) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696838159) (lf 7527091324072197799966) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111478853765) (lf 17248092168) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853197) (lf 1107962482066112524) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 134151559610406) (lf 1056893) (lf 1056893)))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289445) (lf 9150503889449974857772) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058124478159274122) (lf 1157552657918656538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608430249) (lf 135249460641806) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431687) (lf 3228021) (lf 113809185431687) (lf 113809185431687)) (node (lf 1387172460931514421) (lf 9372080995515052818484) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1728595) (lf 141300532609094) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 13288128534) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774792) (lf 7822131139562495524888) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228309023) (lf 9372081008709192351820) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 7305658325498614562824) (lf 14564384981) (lf 14564384981)) (node (lf 68727732068411) (lf 9076689881661633511450) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1319069) (lf 9298239963929923944478) (lf 1319069) (lf 1319069)) (node (lf 179226167328839) (lf 9395511308) (lf 179226167328839) (lf 179226167328839)) (node (lf 6375989279) (lf 115458116829196) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 9224471006431507546150) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454317793767399558) (lf 3539273) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90673421238059478307602444) (lf 9372026947921477763116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 1157562554194542628) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 8560199055398266290190) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361882121) (lf 3539321) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544570728470) (lf 9372026953419035902006) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 64327403610181) (lf 141302814310504) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027413064843444) (lf 1098989367538040854) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 120407194837147) (lf 9372080980121890029592) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 9372026969911710318676) (lf 466993) (lf 466993)) (node (lf 67626072629275) (lf 8560181037701221892104) (lf 67626072629275) (lf 67626072629275)) (node (lf 138004481663163) (lf 7231871364596804927524) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 99517413499013) (lf 7896026211044618059816) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 738678859104550926) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 693632409685639182) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375377) (lf 137452242026566) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 137455329034356) (lf 1597579)) (node (lf 127004935774343) (lf 8043744278822639026216) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906181) (lf 1157559254183215118) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 8559982882616152113166) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3514795) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719401) (lf 9298077843139431333934) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 17248632906) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648386740367212590) (lf 10334978070) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 12147990681) (lf 7526956208386795044880) (lf 12147990681) (lf 12147990681)) (node (lf 16711622825) (lf 9150512912042392404040) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 7748272096877392019464) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723958) (lf 91269800181786) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10537361549) (lf 9150666010240467468316) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 141300800765985) (lf 1728707) (lf 1728707)) (node (lf 9224371956933029609626) (lf 639588120148426764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523833463) (lf 9076707901557701165092) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 9224416987425234813010) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 7527082324569524437036) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246157188956235) (lf 17247862806) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15503777959) (lf 7305658328797149446158) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582788) (lf 3309933) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686377) (lf 9371765743541136310324) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 1157533969039278148) (lf 5436416017) (lf 5436416017)) (node (lf 7852679251) (lf 90167201529878) (lf 7852679251) (lf 7852679251))) (node (node (lf 30238650343447) (lf 9372026932528314974224) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 9298113888429124780108) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571270) (lf 84671522357256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 135250265948186) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664369572614550798350) (lf 8043618172535514284062) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125907840311429) (lf 1157540562082611208) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353237) (lf 8559982881516640485388) (lf 16980353237) (lf 16980353237)) (node (lf 2105593) (lf 7453367402570055188518) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110511187370119) (lf 3260741) (lf 110511187370119) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 8855364991469339918380) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 1157562553523453978) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 7748515294555805351950) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938911367) (lf 3162487) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443187381) (lf 9298077847537477845046) (lf 16443187381) (lf 16443187381)) (node (lf 7718215763) (lf 1157540566511796298) (lf 7718215763) (lf 7718215763)) (node (lf 13724936103172250681396) (lf 884758) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1269787) (lf 8855193843688383250456) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9150548944137946316878) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 108860778528776) (lf 14564368585) (lf 14564368585)) (node (lf 69827243499579) (lf 945840591391571994) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078370853) (lf 9371720700947792756776) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 1157532865769537548) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587355) (lf 135249326424076) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 115461874925636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624254603) (lf 3293515) (lf 13624254603) (lf 13624254603)) (node (lf 103365905588388) (lf 7600878309163263246382) (lf 103365905588388) (lf 103365905588388)) (node (lf 8117504253868195217548) (lf 1157532867514368038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 9224281842053018107918) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724190736521) (lf 3277179) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292327) (lf 8855355991966666555450) (lf 12819292327) (lf 12819292327)) (node (lf 12544308438262711230532) (lf 141303619682412) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511283) (lf 115455969345558) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 102815008776331) (lf 7526983236581629083676) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564849) (lf 9150666042126304673878) (lf 1564849) (lf 1564849)) (node (lf 138003542139091) (lf 7748542312855034740744) (lf 138003542139091) (lf 138003542139091)) (node (lf 1135045110511911098) (lf 9224119724561060380708) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1026919682631073957) (lf 7379535391378320605224) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259986953) (lf 747675612126429198) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 882783596853772302) (lf 2105567) (lf 2105567)) (node (lf 3522833) (lf 134153975529546) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 11074084997) (lf 3309861) (lf 1044943972449714246) (lf 11074084997)) (node (lf 1035923583082487942) (lf 9150566937645734903848) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906121) (lf 141297579147286) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 9224065669270903930894) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3228003) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703085) (lf 9298086850338686091310) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 17248698450) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194665) (lf 1044919782924828694) (lf 7584194665) (lf 7584194665))) (node (node (lf 12147990661) (lf 7526983229984559317008) (lf 12147990661) (lf 12147990661)) (node (lf 12685107355) (lf 9150548940839411433544) (lf 12685107355) (lf 12685107355)) (node (lf 65426781003799) (lf 9076437670186895654920) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 8560036932408750424090) (lf 2039929) (lf 2039929))) (node (node (lf 12684861581) (lf 7895963155152276619294) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857270853) (lf 141303753916449) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869901) (lf 9395421196) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889951) (lf 9224416962136467374116) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 9224480037820018114642) (lf 22541666230281)) (node (lf 92919941079177) (lf 8855274919476792344620) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813212455051) (lf 1157516374034399258) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642281) (lf 9224119712466432475150) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863553039) (lf 3309935) (lf 43433863553039) (lf 43433863553039)) (node (lf 12483739828) (lf 8855355988668131672116) (lf 12483739828) (lf 12483739828)) (node (lf 16174948559) (lf 1157552660737228868) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 11140382742) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 7526974227183351070744) (lf 5838725143) (lf 5838725143)) (node (lf 12685058205) (lf 8855419052257054507084) (lf 12685058205) (lf 12685058205)) (node (lf 1108007568621101254) (lf 693629116653715464) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812229816) (lf 8560172040397571784730) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999903581619609754) (lf 9150485867354883948574) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8412670170696942895236) (lf 1157560353292206088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353181) (lf 90169349013516) (lf 16980353181) (lf 16980353181)) (node (lf 3252619) (lf 9224254833649393369126) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123400) (lf 9298113870836938735660) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59929625468997) (lf 1157532867380150308) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150666052578913616040) (lf 9224254820455253835790) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6420178585566483398790) (lf 3309943) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482917) (lf 9150512902146787754038) (lf 1482917) (lf 1482917)) (node (lf 12470512453668972429395) (lf 1157559258209747018) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 136905641074869) (lf 891820483057057814) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3959660571) (lf 7527091320773662916632) (lf 3959660571) (lf 3959660571)) (node (lf 12819292335) (lf 9371927887421373104206) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 9127690248) (lf 14564270233) (lf 14564270233)) (node (lf 114248139087094465260372026) (lf 9076843004048964386842) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 160532187676709) (lf 8043564134837543878696) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393151111) (lf 1157540562351046668) (lf 118211393151111) (lf 118211393151111)) (node (lf 14967038111) (lf 9002902897670079692812) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 135253084520516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 909811796654784651) (lf 3293523) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 846773498580074636) (lf 7600896323561772761134) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 1157552658723962918) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129722466349) (lf 9076743918260092289038) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114910844559503) (lf 3506557) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639543) (lf 8855392020763685584954) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 1157562559563251828) (lf 121510330785989) (lf 121510330785989)) (node (lf 65428660084791) (lf 1126034055449444374) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 837756402579759242) (lf 9371657643955939688476) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548465) (lf 9372081014206750490710) (lf 1548465) (lf 1548465)) (node (lf 122610245066955) (lf 8560235080896750436360) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019293) (lf 115459727441956) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1368103) (lf 7600959370658021179432) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 9530515470) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 1044913185855029262) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 14093746258) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13221601413) (lf 3227943) (lf 9076843030437243453514) (lf 13221601413)) (node (lf 26940786663461) (lf 9298275998224501112872) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 1318934) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 7453223274187839537166) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093893) (lf 3178857) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 9371909855430677545006) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 2105452) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279994892218925104) (lf 1125984577425457174) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 98966516727940) (lf 8855220860888101011472) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845856923) (lf 9372026963314640552008) (lf 16845856923) (lf 16845856923)) (node (lf 103367511432038939215052822) (lf 9126985736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 9224119719063502241818) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302559) (lf 7600842271570151194654) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 141296371154952) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 945832893064855564) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118423230) (lf 111061815083046) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1188972293469110281) (lf 3440961) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 101716168335497) (lf 7600977387255553949740) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478226456770) (lf 882794047985975322) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361844068098088) (lf 115458251046926) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 96216999387275) (lf 3457393) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 8855419039062914973748) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157562556342026308) (lf 14027432081) (lf 14027432081)) (node (lf 68727329415253) (lf 1098969576328445974) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253401) (lf 6198817661073102192664) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 9298239989218691383372) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 90169080578056) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979507) (lf 7748524308352129875994) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 270365) (lf 9371873817837565493278) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 1157509776025010188) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087583) (lf 9076545758776975998988) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 9076707902657212792870) (lf 3449251) (lf 3449251)))) (node (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 9298140892434703007788) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 141298250907684) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742795) (lf 9002902898769591320590) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842271574581174406) (lf 3424633) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685058213) (lf 9150548930943806783542) (lf 12685058213) (lf 12685058213)) (node (lf 119860996235458) (lf 141301337915474) (lf 119860996235458) (lf 119860996235458)) (node (lf 134705544077493) (lf 1126007667169984534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6107160603) (lf 9150666008041444212760) (lf 6107160603) (lf 6107160603)) (node (lf 17114325167) (lf 9298276019115222040654) (lf 17114325167) (lf 17114325167)) (node (lf 52232909840411) (lf 7453367386077380771848) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067032763) (lf 9076897047244492931098) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125905692598437) (lf 9371729708147047514152) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 1157560353560641548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 778329) (lf 9076743917160580661260) (lf 778329) (lf 778329)) (node (lf 3211535) (lf 127556637229126) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524477583) (lf 7600959373956556062766) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 1157562554328760358) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749316948012) (lf 1098956382189486094) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7674566190327676371080) (lf 927848737299611694) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 9150666026733141884986) (lf 12416639157) (lf 12416639157)) (node (lf 14295916741) (lf 639585915353808904) (lf 14295916741) (lf 14295916741)) (node (lf 13798705064518622036022) (lf 7231862351899992031258) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 981886983952621706) (lf 8043618171436002656284) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105529) (lf 9298276025712291807322) (lf 2105529) (lf 2105529)) (node (lf 138003676356763) (lf 9076897037348888281096) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792886373586534460) (lf 135250937036836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 161631296618535) (lf 9371846801737359360040) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147973) (lf 1157533965415399438) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 1125977980355657742) (lf 2105553) (lf 2105553)) (node (lf 3375389) (lf 15570141288) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1597573) (lf 3522845) (lf 16509747308) (lf 1597573)) (node (lf 127005338443943) (lf 8855364989270316662824) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147913) (lf 78073983500302) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892581) (lf 7305604285601620901902) (lf 1892581) (lf 1892581))) (node (node (lf 1207006484530167821) (lf 3440993) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 855780697969049742) (lf 7600977388355065577518) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300559) (lf 17248600134) (lf 114912858300559) (lf 114912858300559)) (node (lf 7583948847) (lf 9224480000436622770190) (lf 7583948847) (lf 7583948847))) (node (node (lf 679959) (lf 1144046259834699888) (lf 679959) (lf 679959)) (node (lf 12416622745) (lf 9298077857433082495048) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 7231763262812585050120) (lf 14832804037) (lf 14832804037)) (node (lf 140204310192311) (lf 9002749782979330211866) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958042) (lf 8855401011470265925660) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1614019) (lf 9372081032898448162936) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029675210) (lf 78074720927756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 891802893421166628) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11208302727) (lf 3424553) (lf 9224480033421971603530) (lf 11208302727)) (node (lf 57727649128485) (lf 8855220876281263800364) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829174317131) (lf 141301337702422) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257831) (lf 9224110705267177717774) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 3178861) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 9298276001523035996206) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 16778215457) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 909817289648668694) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 2080579607) (lf 9150485859658302554128) (lf 2080579607) (lf 2080579607)) (node (lf 8389107757) (lf 9150512914241415659596) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068499) (lf 1107960283042856968) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 127553684439066) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882882575) (lf 7896026205547059920926) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907571875973) (lf 1157532865501102088) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980353243) (lf 1125976880844029964) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 135251071254566) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160357) (lf 9298077842039919706156) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 141297579819034) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 137448483930126) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938927759) (lf 3277173) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 8855337975369133785142) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 1157559257941311558) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 13556596758) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416393353) (lf 9150296712871999160344) (lf 12416393353) (lf 12416393353)) (node (lf 4228243487) (lf 8855392031758801862734) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 7748380183268449107976) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 9224263834251578359834) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319065) (lf 9372026940224896368670) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 10805673996) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 127552744914956) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 9224480013630762303526) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793767399556) (lf 3162443) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 9298276000423524368428) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 11140382753) (lf 114912724033677) (lf 114912724033677)) (node (lf 16779141322) (lf 909805197302775822) (lf 16779141322) (lf 16779141322))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 9372062982216054931510) (lf 12416639143) (lf 12416639143)) (node (lf 64327672045637) (lf 1157559260223012968) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041811574325428) (lf 1107996566926999574) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 102814874558603) (lf 6346391615862070296604) (lf 102814874558603) (lf 102814874558603)) (node (lf 96718788214909369626001440) (lf 9298276022413756923988) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104575551798932480008470554) (lf 9002902895471056437256) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1144052860663447770) (lf 7305658340891777351716) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 125906229502117) (lf 8855256902879259574312) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1157515273717448718) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 738668406630432782) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 115462277578826) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 106661890015364) (lf 3195173) (lf 137455463252086) (lf 106661890015364)) (node (lf 100617059360903) (lf 8855401018067335692328) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502109321) (lf 1157560353694859278) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892547) (lf 693632415188598798) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 3539297) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719377) (lf 7896134300734210031662) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 14093533217) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648379043382935598) (lf 882790193923571734) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 14295474329) (lf 5829873768000938803216) (lf 14295474329) (lf 14295474329)) (node (lf 16711622809) (lf 9298086864632337252424) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 8559928836122088685576) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371592886) (lf 7231871359099246788634) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12684861595) (lf 9372026939125384740892) (lf 12684861595) (lf 12684861595)) (node (lf 1613893) (lf 141302814277665) (lf 1613893) (lf 1613893)) (node (lf 9224362949183415074970) (lf 9002650696090946486284) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523833439) (lf 9224281854147646013476) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 1108000964973789266) (lf 13356032135)) (node (lf 89464347826477860678565896) (lf 9371765739143089799212) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188972619) (lf 141303619682326) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1108013067185733798) (lf 7453232281387094294542) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 8855274923874838855732) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 1157536168062566468) (lf 7583965201) (lf 7583965201)) (node (lf 8255365235) (lf 1098968476816801814) (lf 8255365235) (lf 8255365235))) (node (node (lf 47830836387863) (lf 9298275985030361579536) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 9371900864724097204300) (lf 12685107357) (lf 12685107357)) (node (lf 999917878962176198) (lf 7305604282303086018568) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905641238713) (lf 137449289236506) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606218076303) (lf 8855274911780210950174) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670172896167502018) (lf 1157552656710696968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832803997) (lf 693631315676971020) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 8560172046994641551398) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261111943) (lf 3293509) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123428) (lf 9298086849239174463532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59929625469003) (lf 11006148641) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855486620552901755048) (lf 8560172033800502018062) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124955783) (lf 3211639) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058213) (lf 9371864823832450269238) (lf 12685058213) (lf 12685058213)) (node (lf 6107619411) (lf 1157552661139882058) (lf 6107619411) (lf 6107619411)) (node (lf 13724918087124272185396) (lf 16375513110) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 2080612379) (lf 7527046284777389129752) (lf 2080612379) (lf 2080612379)) (node (lf 12819325103) (lf 9298122896727891165262) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 111059801817096) (lf 16711885013) (lf 16711885013)) (node (lf 114248139091603013227069530) (lf 9002956948562189631514) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 1315079681447624741) (lf 7379481348182792060968) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118210990497927) (lf 1157533965281181708) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967070879) (lf 137448349712396) (lf 14967070879) (lf 14967070879)) (node (lf 3326217) (lf 127556503011396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10403045515) (lf 3342667) (lf 10403045515) (lf 10403045515)) (node (lf 96768634421388) (lf 7896026214343152943150) (lf 96768634421388) (lf 96768634421388)) (node (lf 936861435992506508) (lf 1157533967026012198) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 59930564993069) (lf 8560235084195285319694) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 97316511015053) (lf 3391869) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577454263) (lf 9298077849736501100602) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530437) (lf 141303753916524) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 1126015363751493654) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407194820747) (lf 8043492070646436053020) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564833) (lf 9298239994716249522262) (lf 1564833) (lf 1564833)) (node (lf 121510733439131) (lf 8560199052099731406856) (lf 121510733439131) (lf 121510733439131)) (node (lf 1144052309766652090) (lf 107763145932836) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1026915284316102788) (lf 8855274917277769089064) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259970569) (lf 1157516373229092878) (lf 57729259970569) (lf 57729259970569)) (node (lf 1826977) (lf 891790796242731022) (lf 1826977) (lf 1826977)) (node (lf 3162391) (lf 135253487173706) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 13221568645) (lf 3326245) (lf 9003056051943247773766) (lf 13221568645)) (node (lf 1035927981128999046) (lf 9150666016837537234984) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 141298250317846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 3260771) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 9371873826633658515502) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 15570108449) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584194641) (lf 84669643309078) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295474309) (lf 7895963147455695224848) (lf 14295474309) (lf 14295474309)) (node (lf 16845873339) (lf 9371909869724328706120) (lf 16845873339) (lf 16845873339)) (node (lf 52232641372183) (lf 9224011622776840503304) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528440393833) (lf 747682207786909722) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14832345229) (lf 6420241643651337650206) (lf 14832345229) (lf 14832345229)) (node (lf 178125984563269) (lf 141304022384673) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369947) (lf 882782497342144524) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118619870) (lf 1125990074984267812) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 1108019656671527020) (lf 40133852274697)) (node (lf 128104447402149) (lf 9297996777246626889772) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314784459) (lf 10335035418) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 107761669537806) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 1491124) (lf 9371864822732938641460) (lf 1491124) (lf 1491124)) (node (lf 14027448465) (lf 141300398391364) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867123) (lf 882796790993436694) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 8043483061248158040088) (lf 5838921751) (lf 5838921751)) (node (lf 16980091061) (lf 9150566957436944203852) (lf 16980091061) (lf 16980091061)) (node (lf 1108007568553951430) (lf 9002704737087451774984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302006923448) (lf 9002893898167406329882) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843104910) (lf 9298077834343338311710) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172895966150788) (lf 1157562552315494408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087639) (lf 91268860657676) (lf 6376087639) (lf 6376087639)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187435657) (lf 3227975) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034107016) (lf 8855401020266358947884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 1157536165915082788) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 7748524301755060109326) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 3342711) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154597) (lf 9371873831031705026614) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 1157560357721391178) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 909834881834975254) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 9371765728147973521432) (lf 6107144219) (lf 6107144219)) (node (lf 12819292319) (lf 9150666037728258162766) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 134149546344456) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140411) (lf 9224416956638909235226) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1315079681447624741) (lf 8855220874082240544808) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023044231) (lf 1157552656979132428) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114587343) (lf 9076689873965052117004) (lf 17114587343) (lf 17114587343)) (node (lf 3293453) (lf 137452107808836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8855274920576303972398) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 141298385125414) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 9224317870850037137422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316510998665) (lf 3359103) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 8855401027962940342330) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 1157562559697469558) (lf 134705007206611) (lf 134705007206611)) (node (lf 69826975031351) (lf 1126035154961088534) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981871590655615114) (lf 7527046286976412385308) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548449) (lf 9150666044325327929434) (lf 1548449) (lf 1548449)) (node (lf 138003676356819) (lf 9002956938666584981512) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732019261) (lf 127554355527716) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 30239724216359) (lf 7896107275837910876200) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 17248141326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810593) (lf 78072573509646) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 134154512400466) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1351813) (lf 3260711) (lf 9224416983027188301898) (lf 1351813)) (node (lf 31338833174565) (lf 9372062974519473537064) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 1056790) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 7748371179367729233934) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702697) (lf 9298140893534214635566) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 16375513121) (lf 5436465229) (lf 5436465229)) (node (lf 132506789224625) (lf 747687700647411734) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 116558702772356) (lf 7527082309176361648144) (lf 116558702772356) (lf 116558702772356)) (node (lf 1126004373065261210) (lf 9298276015816687157320) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441748167) (lf 882780298318888968) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943288) (lf 107762474844186) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 17044242358287) (lf 8855220868584682405918) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907840344261) (lf 1157516372826439688) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 1044912086343401484) (lf 8389369933) (lf 8389369933)) (node (lf 1153061708849987774) (lf 115459861659686) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1188989885655154697) (lf 3473729) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 128105521160359) (lf 7822338316140471222316) (lf 128105521160359) (lf 128105521160359)) (node (lf 8043708269824413548682) (lf 1157532866709061658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621357445551554600) (lf 127552879132686) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113809185431691) (lf 3482023) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864357) (lf 9150666023434607001652) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 1157536168196784198) (lf 16174948553) (lf 16174948553)) (node (lf 68727329415221) (lf 1107976775717404694) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48929945346057) (lf 6641539518842936737816) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341791) (lf 9372026965513663807564) (lf 4228341791) (lf 4228341791)) (node (lf 8120901717) (lf 7305649318299359805448) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 8560181047596826542106) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270361) (lf 8855419026968287068190) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 738678858970333196) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604055) (lf 107761535320076) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 9224281855247157641254) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379382255801213173892) (lf 3424585) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 9371927868729675431980) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 1157559255659610148) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007723) (lf 9076689875064563744782) (lf 1007723) (lf 1007723))) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443154597) (lf 9371909859828724056118) (lf 16443154597) (lf 16443154597)) (node (lf 119861130453186) (lf 1157559258746617938) (lf 119861130453186) (lf 119861130453186)) (node (lf 1135043461982748884) (lf 909835981346619414) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 50031738740763) (lf 9372026936926361485336) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 9372062995410194464846) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694859) (lf 7748515291257270468616) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791643) (lf 9224470999834437779482) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 99517145063557) (lf 9371756729744811786280) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 1157562552583929868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 761945) (lf 9076842996352382992396) (lf 761945) (lf 761945)) (node (lf 3244303) (lf 13288439878) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969049742) (lf 8855337970971087274030) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989323) (lf 13153894433) (lf 6375989323) (lf 6375989323)) (node (lf 13429788191944845393964) (lf 1107963581578444814) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7674638256168252850316) (lf 1144021519950659638) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9298239979323086733370) (lf 12416639145) (lf 12416639145)) (node (lf 16443416787) (lf 5682236760618164142088) (lf 16443416787) (lf 16443416787)) (node (lf 13798732086116386258998) (lf 7305649328194964455450) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1286173) (lf 9297996768450533867548) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 9372081016405773746266) (lf 1450145) (lf 1450145)) (node (lf 138003407855819) (lf 9224470989938833129480) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 137449960325156) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 161631833489447) (lf 8855355982071061905448) (lf 161631833489447) (lf 161631833489447)) (node (lf 110514274869385) (lf 1157536164438687758) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 6051225688587089690638) (lf 1712289) (lf 1712289)) (node (lf 3391773) (lf 134155988795496) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1138823) (lf 3359007) (lf 16778215532) (lf 1138823)) (node (lf 100616656707719) (lf 9150512894450206359592) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 141296774512654) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925349) (lf 7453178238191565750286) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465350049934) (lf 8855355985369596788782) (lf 104465350049934) (lf 104465350049934)) (node (lf 114912858267791) (lf 13556596769) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523472943) (lf 738675003700232214) (lf 8523472943) (lf 8523472943))) (node (node (lf 679963) (lf 1135043458626453624) (lf 679963) (lf 679963)) (node (lf 16711622837) (lf 9371864833728054919240) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 7305550239107557474312) (lf 16443416773) (lf 16443416773)) (node (lf 135805189939383) (lf 9076536759274302636058) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280076) (lf 8855419025868775440412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 2105377) (lf 1630403) (lf 1630403)) (node (lf 8191345281055680184474) (lf 7305550241306580729868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 9002902910864219226148) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 9003056058540317540434) (lf 13355786375)) (node (lf 57727112224777) (lf 9297942734051098345516) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063703115) (lf 127554154201110) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16577781959) (lf 91268994875406) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582794) (lf 3195245) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 9372062977818008420398) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 16778535034) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 945846087204503574) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691192343) (lf 9298077826646756917264) (lf 3691192343) (lf 3691192343)) (node (lf 8389107741) (lf 9298086866831360507980) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 1125974681820774408) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 10335649818) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52231030431767) (lf 9150404802561591132190) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377247941) (lf 1157533965012746248) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 6051225687487578062860) (lf 14832853149) (lf 14832853149)) (node (lf 2105599) (lf 137450094542886) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447385737) (lf 9371864818334892130348) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162635) (lf 1157559254988521498) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108474212521) (lf 7305793436785970806798) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198713999) (lf 3309941) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622757) (lf 9150485880549023481910) (lf 12416622757) (lf 12416622757)) (node (lf 5839167571) (lf 1157560357452955718) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 14093533206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14563877001) (lf 9297870665461944008728) (lf 14563877001) (lf 14563877001)) (node (lf 8523341871) (lf 8043744299713359953998) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 9076545756577952743432) (lf 16711885015) (lf 16711885015)) (node (lf 69827243696219) (lf 9224281848650087874586) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1319057) (lf 9372080983420424912926) (lf 1319057) (lf 1319057)) (node (lf 127007486189767) (lf 17248124940) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070935) (lf 9396125708) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 108864805060676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597722763) (lf 3195211) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 9372080991117006307372) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 11141390374) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 9002920913168100835342) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 9372080996614564446262) (lf 16577405111) (lf 16577405111)) (node (lf 12544200349672429731908) (lf 1157560359734657128) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9298276040562678857908) (lf 1126010965704917014) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407060603019) (lf 6641539521041959993372) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564861) (lf 9372081013107238862932) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357961242) (lf 9076689871766028861448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1144052860663447738) (lf 747687705345048612) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 125905692565637) (lf 9150404808059149271080) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 747675606019481614) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 747675606019391502) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 127556905664586) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 9463472261) (lf 3227941) (lf 8560181070686570725444) (lf 9463472261)) (node (lf 819750800968704134) (lf 9150548923247225389096) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595131529) (lf 1125988427059118094) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 9002704740385986658318) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835723) (lf 3162467) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288703017) (lf 8855364992568851546158) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 14094180434) (lf 122609439662223) (lf 122609439662223)) (node (lf 1648386739964330030) (lf 891797393312530454) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 14295441541) (lf 9371648630159615164432) (lf 14295441541) (lf 14295441541)) (node (lf 1531963) (lf 9371873840927309676616) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 639585921125171208) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117028512710705334) (lf 7305658335394219212826) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14832345243) (lf 9372080982320913285148) (lf 14832345243) (lf 14832345243)) (node (lf 46734412161093) (lf 17247862817) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956382669815962) (lf 9076437672385918910476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800639) (lf 1044925280752042020) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 891803995215036551) (lf 3391797) (lf 9076897078030818508882) (lf 891803995215036551)) (node (lf 97318121824421) (lf 7527109346167288709164) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 141303753916438) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 747675610717143054) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550856885) (lf 7527172400960118521908) (lf 12550856885) (lf 12550856885)) (node (lf 14027448525) (lf 945863684692525124) (lf 14027448525) (lf 14027448525)) (node (lf 7986896979) (lf 1107975676205760534) (lf 7986896979) (lf 7986896979))) (node (node (lf 47832447000599) (lf 9372080975723843518480) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 8855401037858544992332) (lf 16980091067) (lf 16980091067)) (node (lf 1108007568621101266) (lf 7748326140072920563720) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812360920) (lf 7305793443383040573466) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 855771900802187406) (lf 9297996769550045495326) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7822338331541218279556) (lf 141296371859464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353229) (lf 9224065668171392303116) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 882796793678037030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560081976655523119240) (lf 9371873825534146887724) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710733) (lf 17248321572) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 9002893891570336563214) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198697607) (lf 3252619) (lf 113811198697607) (lf 113811198697607)) (node (lf 1548469) (lf 7896134305132256542774) (lf 1548469) (lf 1548469)) (node (lf 7718232147) (lf 111061479817290) (lf 7718232147) (lf 7718232147)) (node (lf 13724936101522781667380) (lf 16509747222) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 32437673631771) (lf 7895990173451506008088) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 9371909873022863589454) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 115457848393736) (lf 14564368537) (lf 14564368537)) (node (lf 114248139091603013227069498) (lf 9076743924857162055706) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 160531650773029) (lf 7600842277067709333544) (lf 160531650773029) (lf 160531650773029)) (node (lf 127007083520135) (lf 1157536164304470028) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038159) (lf 7748524300655548481548) (lf 14967038159) (lf 14967038159)) (node (lf 3178765) (lf 13154222148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624270987) (lf 3391821) (lf 13624270987) (lf 13624270987)) (node (lf 103365905588364) (lf 9150404811357684154414) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989769868) (lf 1157536166049300518) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930637) (lf 945833994321805326) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059469) (lf 3416479) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577388711) (lf 8855364999165921312826) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771155) (lf 141304022384748) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 137447141638166) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073901723) (lf 9150296715071022415900) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 9372026971011221946454) (lf 2105535) (lf 2105535)) (node (lf 121510733373595) (lf 9076707886164538376200) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682362613892) (lf 9150422822457658785832) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729796874249) (lf 9529729038) (lf 57729796874249) (lf 57729796874249)) (node (lf 1810649) (lf 909805195020648462) (lf 1810649) (lf 1810649)) (node (lf 3277079) (lf 137452510462026) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1155205) (lf 3162407) (lf 9224416980828165046342) (lf 1155205)) (node (lf 1035927981531652230) (lf 9298239969427482083368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7969930299079227113608) (lf 141298384551958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 7231862345302922264590) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479126669) (lf 3309923) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 8855401021365870575662) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 17248878696) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7584194609) (lf 1098962979258581014) (lf 7584194609) (lf 7584194609))) (node (node (lf 14295670941) (lf 8855193839290336739344) (lf 14295670941) (lf 14295670941)) (node (lf 12819325083) (lf 8855419050058031251528) (lf 12819325083) (lf 12819325083)) (node (lf 65427317907479) (lf 738665108095549448) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393785) (lf 9002758790178584969242) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14832607389) (lf 7527046288075924013086) (lf 14832607389) (lf 14832607389)) (node (lf 178126521434181) (lf 1157502079175065608) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241869853) (lf 891789696731103244) (lf 6241869853) (lf 6241869853)) (node (lf 1153061709118619838) (lf 107763280150566) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 9224480056511715786868) (lf 40134926016521)) (node (lf 97318121824393) (lf 9371783753541599313964) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410282221707) (lf 10805788698) (lf 120410282221707) (lf 120410282221707)) (node (lf 66527500509225) (lf 108861181181966) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1216014782356914191) (lf 3408241) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1523892) (lf 8855364995867386429492) (lf 1523892) (lf 1523892)) (node (lf 14027432137) (lf 1157559257807093828) (lf 14027432137) (lf 14027432137)) (node (lf 66528306159701) (lf 909818389160312854) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 47832447049751) (lf 9297861658262689251352) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 9298140910026889052236) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 9076491713382424199176) (lf 5973401685) (lf 5973401685)) (node (lf 9445854496202495295672) (lf 9076680874462378754074) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 999903581619609742) (lf 9371864810638310735902) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 141296639590412) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 7305658327697637818380) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 909818391442309158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3260743) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1157540563961659428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893035) (lf 8560181040999756775438) (lf 893035) (lf 893035))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2007221) (lf 9371900852629469298742) (lf 2007221) (lf 2007221)) (node (lf 981902380739748034) (lf 1157562556744679498) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664461493) (lf 1098986069003108374) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50031738724379) (lf 9298077831044803428376) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 9298239990318203011150) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 135249057988616) (lf 1794139) (lf 1794139)) (node (lf 139105067163867) (lf 1107970178648211482) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 99517413531813) (lf 9150368779262130241576) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 141296640294924) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14966972575) (lf 8560235083095773691916) (lf 14966972575) (lf 14966972575)) (node (lf 3326221) (lf 111063962566726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 24740957921293) (lf 3424597) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 9297996778346138517550) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 1157559255793827878) (lf 5436465227) (lf 5436465227)) (node (lf 13429788193594314408012) (lf 9076842997451894620174) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 8855419042361449857082) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 76974940848136) (lf 14832804051) (lf 14832804051)) (node (lf 13798732086666477846614) (lf 6125057707475405668378) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 981886983952629915) (lf 9371720694350722990108) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 9298239996915272777818) (lf 2105533) (lf 2105533)) (node (lf 122610245066907) (lf 9076743914961557405704) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727329366077) (lf 11006738468) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1324087980348211239) (lf 8043681228427855724584) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455614661) (lf 882794047180668942) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777873) (lf 1098956382188781582) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 135254024044626) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1613957) (lf 3309863) (lf 1126010965705195594) (lf 1613957)) (node (lf 22542605918217) (lf 9372080988917983051816) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 2105366) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1099005867796758692) (lf 8560027918612425900046) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 112711552966797) (lf 3260777) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 9150666020136072118318) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 17248977012) (lf 5436465225) (lf 5436465225)) (node (lf 140753663492304) (lf 11006148630) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 116560313417880) (lf 7896026197850478526480) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074925) (lf 9372062992111659581512) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415315) (lf 891787497707847688) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 108861986488346) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696870927) (lf 9297942726354516951070) (lf 34636696870927) (lf 34636696870927)) (node (lf 112713432342661) (lf 9127075848) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369885) (lf 76973061881868) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 127554489745446) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989886728896521) (lf 3506497) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128104447402121) (lf 8043699245025388494892) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 1157533966220705818) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621361843598065704) (lf 9530343438) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 87420906365063) (lf 3506545) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299813) (lf 9298239976024551850036) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 1157540566243360838) (lf 14027399313) (lf 14027399313)) (node (lf 64329148440629) (lf 1125991174495322134) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10330573028833030774806) (lf 6715326495137909162008) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 8560027915313891016712) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 891797395863027738) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270353) (lf 9371927861033094037534) (lf 270353) (lf 270353)) (node (lf 179225630408775) (lf 1157515273583230988) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376054815) (lf 108861046964236) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 945847188461338662) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 9150666019036560490540) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 1157560355171254308) (lf 121509793849541) (lf 121509793849541)) (node (lf 876619) (lf 9224263827654508593166) (lf 876619) (lf 876619))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8855419040162426601526) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1157560358258262098) (lf 1744981) (lf 1744981)) (node (lf 1135043461982748852) (lf 1044946171204288534) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6107389979) (lf 9298275989428408090648) (lf 6107389979) (lf 6107389979)) (node (lf 516157) (lf 9372081009808703979598) (lf 516157) (lf 516157)) (node (lf 50033349713947) (lf 9076680864566774104072) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578791611) (lf 9224480007033692536858) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 125906229469349) (lf 7379517376979811090472) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 141296773808142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 761937) (lf 9224416948942327840780) (lf 761937) (lf 761937)) (node (lf 3293455) (lf 134153707094086) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1206988891270283277) (lf 3539291) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 104465417232550) (lf 9150485876150976970798) (lf 104465417232550) (lf 104465417232550)) (node (lf 5302214671) (lf 13154656324) (lf 5302214671) (lf 5302214671)) (node (lf 8523751531) (lf 1125977980356362254) (lf 8523751531) (lf 8523751531))) (node (node (lf 7674638256168252850312) (lf 1144026468625399884) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 9372026955618059157562) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 6051171642093026263048) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672215) (lf 7748371185964799000602) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069837) (lf 9371783744745506291740) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105521) (lf 9298276037806919712880) (lf 2105521) (lf 2105521)) (node (lf 120410684874907) (lf 9224479997138087886856) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 8560172045895129923620) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 161631833538599) (lf 9298077839840896450600) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035271) (lf 1157552657113350158) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 6125012664882062114830) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440925) (lf 135255500439656) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p39797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c5d78ce3080a103c8d884a111721eec46d91b3235a2b5c360853d0e4546b63d387ab15ca2ebc8d98ce3080a103c65a8cc307c2137c8d6853923730f048dbc397236b41c442851b385ee0be44f4805912a946b65d78ce3080a103c3d387ad15c646c425088b90f76236c3fa8b8f0f562b943d48ae70f3e1c8c39086c3235a2aac0a091a089431e9c3d68ae30f3e17ec2f985eb0d36129425084ad159a2b54491847301d612628d8c297053227a402b8922a35f17e41bd9108a35b1ba43d385f90bd6338c2028cc30a66146456e51ab8f4e1eb457187a915ce0e6c566866f175e103c67151a9895a03a28d3c3270b3e1c8c3bd91a591b2468e47788eca34304444aa519f8bf60e041bf809902014676360853d0b321c8c899c4e9226623628cdd195073146663d7880b03a5465e1c89195909e464e86281d2a32343940fe481590261ede440884c839b316465981cd102a1edc1cc518f8c5618428c6c0ad0505462e3d387ab15ca1eb45718631159218cc4f48059224a04828c4c84511ca232a8c3c04d00a20032845c607211546163bd88f10f7620c416151838a0e1b728c0cad50b8626a28bfc59f031145f61ca917b8c0621148bcc8e5111d29c6538868515a945de18d82b8a2eb186c8454b358f5a1eac59a866f16e945ce66d9171820a30aa8b7c31b02e545b6034800ca2d717ec2fc801b001e107a3e2c8e50f8945a63d487a70eca459e2c09058a1b7208486d83c0a2cb0dfc1b7802d005609f28b1c06d0019458615181d70495457e3d285390b6a178a8aec5390f4a0bcc1a086f106ca1c8489a883a87bf0e1c1ef5149896e45222c8c5910311456e2f58498a2b30dbc2f581b4a2af059400651558c2a0ed28a9c069014944fe0e185a7227d454641782c4a29f070c196834b0705453630b81eea2970a6c13751498736105a89fc5c90bfd2f2e1c284b10b92452489f85ff085e152c1da4bc997922f2c1c146a58f5a1a928a4c5a10b460ed28a3c42f0925451641c8364a2871a4c346513f896244fc2ff5141870a0eca883d1070e1544fe1fc8492a27b0e1c1e4800ca2771994308513980d2028289bc7c1111944d63dd88da8b23178c3fe88ef110513162c885b5098914de0e185b1013e0662262c537098a178c2738883226723bc43a48898f7e22242f148f591ee23d2898c253005a1072897c5510e6931466298c51070544b62f7841ea25718541d942b386320bac159512986320bac15c5127928e1b0c4a24bbd977e2ef41c1512585460cc4891c1d704d131866308c63070544860e291090bf20e0a88fc189058a1ffc46e8830a23b1894308511b86620a8c1c151198c3a11a288bc54b096e0e6c20f4c6798ce31a41c1511585fe046a889c02d0019444608d910f214d43f61c290fca21f153c884510d85a6046a885c1c50aa60522884c1c5029106be0e0834f035d1f6e3ed88e710cd441e30686290c4e00bc00650b38c0642cc0fd51058fba2152880c3272201440e05c881b0fbb233c3ee43d7870e0f5a880c7a30b3e0d940c4883921ff23bc3fe50fd89f6136a87dc8ef116d43e646788e8a1ef0e141fd83d6a1eb186c30848a591ca2292879c7af114a19da878c2dd03e11fbe45887eea1df1eb43d487a716be1a0c5ab50ed8f52289c54550eb84f22fd24f7c37f06de09fa4f6c37f06ee008400d827293d71eb43d589ef13d618c44f650d5a1aa0efa874c88110b1439e0fd81d121cb428440b50a980ce42a2866c7ad0f5643323dbc7b7109d438e83c83bea1c321b40ff90df8f6e208286ec8210786436e3db885aa1b3239c3ed50c988f6432286bc7ad0f56192432583e104320efc0fd90d590b2220440f50d387c20f941f58cb9176600541d850d1802a0032867c01d00192b863d687ab0c6a18dc57050cd8c6a18dc5b550cb802a4182864c65b20db41b43014869919e21a2863c6570c0543163db8814a187327c2708c80a17f42fc64950c18712006c23083b4a17f041c61c50bd82320032439c88110e542ee03d8bd6a173180c44a8871916221c285bc3fb0c9142d630190b39032239c44850b184420742857c27903fd42b623c8cc6a1570f941df50a980360032853c01d02454296227909ea14713e436e50a191ca202a3e7c8e50f9d427e32d909d8f6a10aa84dd04910d142663d587a909fa1b7284bc04701fd425607580232127019c06b50918cbe322a847c6f5154d42363788b5ca1171eac3d4908985aa1b7a836c89710d610b2513c7ad0f5241b4513505b9126416a843d073072921ae440886a8f6b21ac30187b5112d42163d78845072d420e3d687ab0f4e287450a868313ad4206033802b001941fe23c907d885a41ee1e19079a0a6219a83bc44920eb10ac1cc907390ca41c64728844a0df1eac3d385270e1141b63d687a90ce619d45504a27944e19bc512506b85c207f2834c7ab0f52419e16b86dea0cb003c307906380ce4186011800ca0bf019c006505d88920e6282dc6a70c05416660f81031871415e30183c320ab2244829c8e710a51ece3d990519126180a534c7ab0f5229a454886c31525413e3d8881903fd41362968708a09719cc33a8b76a093233c449504791ce2062822cc970442313a821c657193541063d587a90f4e1c3438482af0c0a1b7a81fc2ef207b18a4385503b86fe0dec100824ca07317ec2fc83c50829) (ReplayFast.packedGroup 6 0x1e7c8d385170cde248c04c8acc839b1acc06084df0f4e1eb457187ab15ca00fc56486310a7e1ea457385fb0be6338c338866f145a2b341c9847300ea026404f892312f2145c17b82f513d22aac0eb81cc8727141c060c7a70f5a2b8c3d58ae5007e2b2431887a915ce23f456b86c10182007c1d9912b0c323392060c7a90f4e2b9c3d58ae515ae1b043d68ae3007e2b2431888fd0bf617e42f9837b01822b34234847300d601d41c981f719d619c45168099013a027c491897922460bdc17c89e912aa00340249108872717cc2fd87a70f522b9c3d68ae3007e2b240608acd08e601d4234806b0f562b9431888fd06fe0dec6718671145a026404e809f124625e489182f705f20bd44f489551556075c12a804900190306337838f196900fe3d387ab15ca1eb457187a915ce17ec2fc8457006200fc566866f01822b5c3608ceb018a46ec20f40c58f561ea430c86dc81831e9c3d68ae3007e2b3425287a915ce19bc2ce845700621eac572879f0bf617e4250838d018a107431783930182248c14c869b116e1ee4437845900f225e408b850715561b0c67540c18f4e1eb45718457006217ec1c0837f01fe03040618a70872717ec22b80310bf2031420e862f09420e343d387ad15c600fc56684a50f522b9c337859d11fa1e7c1c0837f135201d422c886f0f7222dc34d8299124642a407f40c589420e8c1c687a70f5a2b8c3d48ae7007e2b343378b8f094a167422b80310f562b943cf837f06f60dbc1fd839319c618cc4f482530c56085c4d480750dce11648d5886f0f721f9444185e3018a248c14c918d01c903163d385fb07020dfc07f80c7018a46024d4c7a7007e2b3422b80310bf60e041bf89a889431e9c01f8acd08ae00c42fd838106fe12844d4c1012316248a250c4a10dcf1e9c3d68ae30f522b9c01f8acd0cde0e04034806722b2311460389a9033a30aa250c01708ae00c42fc85fb082e0e4c3d388fd00190e4e3d387ad15c61ea4573803f159a19bc22b80310bd60e041bf837b06ee0dbc01583cd036e44846158add135204b44aa403f88ae00c43d388fd0bf617e42f9838106fe0dec1bb836f007e27a41c9839b229211a4239806b002e003401580ff2242248c019895487271e9c3d68ae3007e27a422b80310f522b9c2fc837b072619c4516919f124600cc8df43938f521e9c57387ab15ca2b5c36087ad15c600fc4f4863319c633ac0fbc61303ed00fe22b80310f561ea42fd85f906fe0dec250911319d600fc317841f04aa0e6c1ce82dd0dcd00fe250911319d617ec2f98ce30c8e07dc1cd803f08e507de3d587a90db900fe2508219088a115c01883e10bf617e42f984df0736452465a8469072601ac42288470f5e1ec440b87c7007e1e9c47e80b3802e003201fc45707c21e9c015802d079200fc6038c7515aa02cc0fb511388ae00c43d387ab15ca1ea457388fd0bf617e42f9838106fe0dec36086c315ae2aac1cd9149022e11a4239801700d60034015802d01fe458405044a188ae00c43d387ab15ca1eb457187a915ce23f42fd85f90be60dec33891c1145a467c49184a108d211cc20f841700d601d404e809f0c5e25e48d585170d862aac8899160a3571e9c3d58ae511fa14e456e83cd0019145e3d487a715ce0c9c2cf87ad15c612b414c81bf0f562b943cf83810a2d448e3d487a715ce0c9c2cf87ad15c612b414c81bf0f562b943cf83810d8214f428bc72311b2236c3dc87bb0ffa1f9c442818701ca178c0a581a1015a45644d444a18f4e1ea457391c10f562b943cf838d07362b5c360853d0b321284317872311b21ee443a84ea89431ea43d38ae707362b5c3d58ae50d820e743d68ae308ae00c43388a2d06fe0dec12a81d70dce1a4c67244578f4e1eac57287ad15c61ea457385fb0bf20dfc1bd84a10c5e18cc4f48457175e107c12a86710cde18745168acd03ae0e6c55586e70d862ec222bc7a70f5a2b8c3d58ae5094218cc4f4862f0f522b9c3cf91b12366016402b8955124606f42a084ad22462b342ce866f231601d407487e50fce1fa43dc87bb0f7a21bc3fa888708b2115c0a085e3071a11f456a903915ba1c3428b8ceca3171e9c3d68ae30f522b9c337837f06ee2f5c03d826f1459448e3d387ad15c61eac57284a10c6627a402b892300b22554028804d236646c447e85fb0be60e041bb91ab08e611bc1cd839d2246462c516807712f2470e0cc91ad80e20032891c7a90f4e2b9c3d58ae515ae1b043d68ae306fe0ddc5eb8bd90ce21b9c8918a2ca3571e9c3d68ae3095a1eac5728541037a23f403a80e90fca1f9c3f487b90f761ef43fe87f5107a221c0a081a712f2023400641a78f521e9c573879f0bd60e041b7859f064e178c0c38365034e052c0d989a889431e9c3d68ae30f522b9c2fd85f3094219c43378a2d159a47048d691ab08e601d404c809f124625e40df82990b3e0c9c8d487e50f721ff40c451c18f4e1eac57285f906f60be48d991bfa21225528dec08f001946b63d387ab15ca2b5c3d48ae70d8246b45d68bb12377184c36e51ad8f4e1eac5728ad70a7a1ea457386c10f3e1c8c46f87bd104e236c3dd87e70f5a2b8c250866f159a19c451685fb0be60dfc1bb91b1235211cc139839d081e0724672822d0dce075c4f451a980ea026449181bf235112863d387ab15ca1eb457187a915ce)) (q (ReplayFast.packedGroup 6 0x141c062482b8bf60e041bf837b008a20ac12549e98d860c841618723105e23bc46c49b7881e0ec24d4c399130720540e847eb8c2641a2328c7c10fd5098e1bf82630f4e1ea45a187ad167a0ddc139865092f300cc5d6466784c6194c333495986f6095412680251253003c006482d833a2ffa333c7a70f522d0c3d68b3d0ca3291c3388c9a85834154301426385a61eac3d38b410f5a2cf41318a010c660b0400c87a916862ad40f786c30c36185c6724263858201d40e487a70f562d043d48b430f5a2cf43cf8651160e14fc254863104c6291c0eb8ab50d860c8417a87230cce23623d8c7ab0f521b7a131c2930ce20c94131869b21f620b2328c2c100ea07243d387a916861eb459e87b10062015c49481bf053212b407487e50f7220b43288ab503ae291c338832504c519463d387b100b2256402b89290f562d043d48b430d8619423d8c2c100321e9c3d58b410f522d0c3d886c30d822ad459681d7022e17ec1c0837f015602a403380fe8f630b0400c807503921eac3d38b410f522d0c2fd838106fe1ec449480ff00ce25e44c180a90b3e0c9c0eb8ab505ea06ec88f4979858200643d387a916861eb459e8095148e19c467588ff8c3643c23d8c7a70f522d0c3d68b3d0f62075c523867105ba33aa3d8c7ad0f4e2cf42568299037e0b0403a81c90f562d043d48b430f3e2ad419082f50ca22564162882f10621ee43dd87e510721ffc07283650f6245fc4c147b1815a1eac3d487a70702062c08691590dc226dc0cf8c468ccf1ee48a846518f561e9c5a0854105ea1ea45a183210f5a2cf42568299037e0b0403a81c90f3e17ac1c0836f058a20bc3dc87e50fe620e4072813f06ca02b40d181b7136d0b060e487ab0f4e2d043d68b3d058218c43198b071402199c4948651037e1ec40ec81d703b62ad43d587a716820bd43d48b4306421eb459e8633140218c458388ff058a20bc3dc87f312f200c402c89590a82050a4bcc62f0bf617e420f83b50a0e1a4c67549558bf617e41bf837b009a44c2491c02d04a51ec632887a70f5a2cf43d48b43148e19c467587af8c360b7438ec01d03e119463d387ab16821eb459e82c10c622c1c3198a010cce24a43d48b430d861b0455a8b2d03ae07745238651022e260a333c5fb07020dfc02b810085831e9c16082d31569177630b87ad0f56189411a864a8583248c30b87ab0f4e2d043d48b4305761b0c16086df19d50b063d587a90576248c30b86df0f4e1eb459e87a91686199c3d58b4105ea0c8436182bb1246185c0e4879f058220bc41887b90f76236447887230e3a177429f8779160e1ab400e860303de190c44887b110a6206444787af108a1eac3d38b410f522d0c3618b910642248c30b87ad167a17ec1c0837f0c96192410c8247046a0f840808c77125207ec0fe8299072a457465b83c107f63312491c37706fe1e9c3d68b3d0f522d0c671867104de291a47ec603213610a245dd17504d122e603688b780520032437c395102a073a431c0e907eb0fd43f3483d8ffa23bc3f9482b805203fa373c37f06ee1b9c0f1800f04e51b9e1bf8377001a194c0eb805f010e09ba329c37f06ee09aa328c17d04ae19c403b80ab17ad145e310862517662e74250c2e11735115e32986050ca10e4e5d38ba507ca2eb20e6c8bd10bd069e0108141802a0952060c37f06f60934129801320c100fe3d687ab0f521e9c3cf8ae715c62b9401f8ac9095214fc318839312aa06f417c8141145a0a4c338869b11721eec3fa8143018201d43d3839312aa00fc56485fb07020dfc01880350202248a060c7a70f5a2b8c01f8ac909521eac57286310f522b9c0a08a2d0ce21e7c149869b11761ef4443883d11721eec3fa88b70f721ff40e68ceb0d862aac1c9895505f206f4060853f022e04fc0d3897882831e9c3d68ae30f562b9401f8ac90c621ea4573837f06ee115c3618aab02822b343378ce304d61eb43d581e503ae194a1fac7bb0fea050a0a0c7a70f562b941c9895505f206f401f8ac90a7e1eb457184a909420fd403a809f013225e4491829923521f943f387e90f721eec3de87fd0fea20f444381a702810fd625087a70f562b943d48ae708ae1b0c555839312aa0be43d68ae3007e2b24318853f095217ec2f9837f06ee11cc139838d0392075c1fa89e910c60a5c11687c11055115e3d387ab15ca0e4c4aa82f9039a1eb4571803f159218c429f84a90f522b9c3cf85fb0be633ac391866f11be2b343de885f09420fd422b838d08e512863d3839312aa00fc5648031006a467c491439381821e9c3d68ae30f562b9401f8ac90c6214fc3d48ae70f3e0dfc1bb8517094204440868aab12f20c8417a87230726236413987b903924542250c0c10f4e1eac57287a909422b9a28bc1cd01821e9c3d68ae30f562b943d48ae7145a19c467584a18d8604445554459848e07b20e6c0c10f4e1eb457187ab15ca00fc564863109521ea4573879f0d66073430986df08b228b41498671064a1a6c45b87b911da1dec2cf811712f111660e686130f561ea43d6803f0c921b7c31286530d6603043d3837f06f60ddc8b081d7006209cc8d0845780ea1e9c3d68ae30f562b9401f8ac90c6214fc254879f05f21c8c46d87bb072606f43f38979012a248c14c80e8872701d43d387ad15c61eac572803f159218c429f87a915ce) (q (ReplayFast.packedGroup 6 0x2c44c68095125520ce000808b0f521e9c3d68b830f562e045b1811d0d82062c623819d18150cf62fd85f3063e426430c8468833f1e9c3d587ad1702022c4ae82f90a8206f403a87a917061e7c2f985eb184604fc1a287f30d661ee43fe88ed03121de44c687390316162c609856316f102d63d387ad0bd60dbc1c081b7138a1eac5c0808b12ba0be42a081bd0f522e0c3cf883308c202d45b7812d17be04fc3f987f50f721eec898883b131a062c04f80971826298c495819f05220d9205ac7a70f5a17ac1b78381036e27143d58b810116257417c85410f3e17e441c852d0a66130c37480b50d6613f438f913316c502d62f587a70f5a022c4ae836f070206dc4e28839000e17ec19e915b0f521e9c3d68b83120a0dfc1b78b590886198c1418aa3016a302c6038771182120e63d687a70bf60e041bf83d3004e0f345ac80ff163624ac01a80b1173120ce3d387ad0bd60dbc1c081b7138a001c045895d120a1eac1bf837b12c20d140968b6f106610f421f833d0c0e182c013802d079a29c43248252906717ec411c5eb07a612621a2c7a70f561eb45c0808b12ba0be42a081bd00ea1ea45c18c2d027e1b0436187f316c62b043dc81170ffa06244c6433d8f4e1eb42f5836f070206dc4e287a917061eac5c085f90a5a13542bf8b630d82311c605819d185906863d387ad0bd60dbc1c081b7138a1ea45c187ab170217ec2fc85bb0b8616fc5bc8b5916de0f4c296849309aa15fc2178b6312c21b0462381a118150a5630b8648851b1ea43d387ad17061eac5c086c10d862d8c0888ac0845323dc419408b86fe0dec1bb836f2242003c03a87ad0f4e1ea45c189050f562e04045800d0092012c43f80430046286422b8ae3138a24ac17b8b8d18522ffc14a81a3033a4404621818b131903a62c487390ef1022e1c087a90f4e1eb45c187ab170217ac1b78067036e2714074898d021a2e3c046808b16c6199c53186c10cea33aa074c1b900ce00c403a87a90f4e1eb45c187ab17021e7c1bf836f0b3e0c9c0c487fd0f72208c41c80e914c60a3450c82f7051e0d941a28343067a2a8c01f8aff04fa07cc157822903962b02146c7a70f5a01640298b1b12560a448aa40e98f521e9c3d68b830b3e06e403a81890ffa1ee43f2806700620dfc1bb836f010e023c4958667094e03a414682951546286413e823304d545563d687a7095606ec3f285f906f603a4018803522a344244ae4be18f5a1e9c2fd85f307020dfc1bb846b086e01bc038843316f203f40cc915916b224ac4c689c5016205445f051318bf617cc3fe818900ea11ca662ccc5185a1eb43d385f90bd6337429691238a222dba88fc2f90e3e050c470888b0ff132ae6408c8507ca325a45bc06f116d2d0631a8b409557330423c8ccc95072a0c54a83b9153506261938188893b1eb43d384a5093a2d621c9caab072632ac1f58cb2973b0b4c0904ae38f5a1e9c5ce863115c52e763d687a7173a2c6a4bcc63312f1444e2f9838106ee470c08e4c7589be04723dec7bd0fd121fe2fc85eb07020dec1b79109004606da3e0c7c110fd2b5e05e800c93bb007c1da49cb803e455218fc31f0f521eac16b86e0919b050c41e81888f63239c466431f863e1824834431f8f620c7c31584fd09be03144b086670bf217ac8ba82d7056a194c16f82ef0a5e28b467683dd196a336c61586af07c2144c37e9189072d0c7e35986670f561ea43d3879f06fe0dec8ba82d720d2194c3098a2d049a338c63a8c5b0442287450f89dd1396167418f82f523091fae03491588f6303142fd85f90f621fac20a47b18f561ea416b90fb0cce031416b84fd0f561e9c2fc85eb0f6218143098653145a32d46618ce307ca413456b50fb8c361b7a555c39307da2aaa56bc5eb0bf214ac3d38ad7162a330c66d850f19d942262fc85fb082e1eb43d587a90c26115c8448a0095af1eb43d487a7164219bc58d4a2d8f5a1ea43d38a2d15ae2e0a878c2bb0dbd422e00b8b3d80d60032596c10112552b8e31b8a1895ab186c0f749618cce1e9c2fd85f906fe0dec0628ad515c62cb459e841f171e2584016825314e219bc6718cb5175e31d411183ed13f5258600480c515c62cf456a8b8f165a199c1bf837b12c20954129820b211643d284dcced156b32e42248cd492c317ec2fc841f0f4e29c44b0866f156a338c5cec63313f52e3e3d587a9021a042c3704b41806e2eb259ec1f715a92cb63d487a70bf617e41c0837f06f62cb401580ff221224bc4b181f70f521e9c3d58b850f5a2e0c2fd85f9083e2c84318803517592cb63d487a70f562e143d68b830bf617e420b81f7156a2c82571c025004e2b8c3028b078f561ea43d385f90bd60dec1b782d7056a1b8417884fd20992b8e5718ad495cb1eac3d487a7170a1bc45b94ae38f561ea436f81170db92b762f18723226a221256bc67314cd2b560008ad505ae048a56ac0010f561e9c2fc85eb06f60dbc27e82d702362b248d780270a5a1ec43028709159b0bc415a4a2d8f5a1e9c5164ac986fe0dec1bb836f004a448255ac631072632cc555c3e7198125863d687ab0bf217ec20b84570f4e2c7c4b08a1d00720e4a538c7ad0f56115c3d38b8112ba286458d863700722eb2516c66f0cea298a0fbc6130f561ea40fb81170dbd28063d687ab0bf617e41bf837b0496105c3128648818b) (ReplayFast.packedGroup 6 0xc9c2cf81bb01161e7c2fd85f3030a1ffc40187bb0f7e21dc47984eb0ef60e342358667063e11545ec40e983760be40a1883d030903163d387ab0f5a2e040748b630a7a1ea45c186c1033e0314038814b064e167c0dd817d120a1e7c0088185001a04743fe804900961ee450c8ae311b20bdc39140e9833e03143d687a701d22de42bf8071176e022c2fd85f90be606842848473063d06863d687a7120a17e42f5838106de00540068023004e06dc29689c516de04b44ae828d0a0e33120cfc7ad0f4e03140a581a1033e2d8a0d0c7a70f561eb45c0837f06de0ddc1bd912112ba0be42a085fb0702022c080892b0f522e0c193859f03761e7c2fc86c1220206143dc87ff0fe623643dd81430e4621dc01a862f09d62c6c1c6841e833f1e9c3d6837f06de0ddc1bd8bb7224225742fd83810116040449580c501d22de42bf8071120a17e42f581a1001a16d41318033143225541a286430a5a067c5b7812d1389098e3d387ad0bf60dfc1c0808b020224ac2fc8b97016a01e48a482628b6b1e9c3d6837f06de0ddc1bd912112ba17ec1c0808b020224ac2fc85eb163629c401a8345175614b48918ba683431e9c3d6837f06de0ddc1bd8bb7224225742fd83810116040449580c501d22de42bf81a1163600d40828baa858721141cc41a18f561ea42fd85f90be60e8c20f85090232184c36f40e9818a01c43d487a70f5a2e0c193817d120a1eac5c0879f0bf217ac1c0837f06f60ddc1b7855701d2176c2db85bb0b6a2d644e28b6f036e033424585330dd205e40068c13002244844ae81a105f218bc31087210e16236415787b9158220bc36182c281d3155c062807102fa05d40a58421176e1ea43d387ad17060c9c2cf81bb011624142fd85f3030a1fec3e1887d0aca130c074860b033e003400e801f08e609a20cfc5eb06de0e040db87ad0f561e9c2fc887f005600a44ae852d0e12067a074c5eb06de0e04062807102fa05d40db808b0f5a1e9c48285fb0be611042218473019a038e00f800c818b022c3d687a70bd60e041b781b3138a03a45bc81510b762eec062895d0f4e1eac3d68b8105f215043d48b83064e167c0dd808b0f3e17ec1c0837f030a1ff43dc87f31106050c2f1803101c62cb2062c7a70f5a0dbc2f58381036627140a8808b0bf617cc1468c47063e031423940e98f521e9c3d68b83064e167c0dd808b0bf617cc81f88ed12ba0a340c28c4710060c7c3df88f301d211ca476cbb70f4e1eb41b785eb070206cc09289c48b231e9c3d6836f0bd62edc1c081b3138a1ea45c187ab17021e7c2fc85f30a820be4096812b16de00fc26a852f0b121ba439c88ed0d861642476c3270b3e1de48d2871e84d30ddc1bf826911d940fe0818bb681d30c9c2cf879f0be617ac359861913d203a25dbc08b176e30ac3d387ad01160ddc1bf903f04e6298c12f8c14a2bb18741d9515b8bf617cc1bf837700e209bc8aac46f226728b4333503f839240fc3dc882f0f521e9c3d68b83064e1eac5c082c505a62b02898c06f00190b1636182f5058944063d387ad0bf60dfc1c0808b020224ac43a87fd0f522e0c2cf81bb0f562e042f986c10a7a06242758079071a11cc131503f8f4e1eb40dd87ab17021fcc81f895d0a820be409f503f8f4e1eb481f8ac1051a0b5c61650a396de1bc401f503f8f521e9c3d68b830f562e0436182bb011617ec2f98c2d0dc20c7c611c50708e5304e3d587a7207d301e177870a904f1fdc45e8826919b06f44664aa38f521e9c3d68b830b3e16644c6811716c528063d587a70e1527a63d587a92145272e2fd838106fe031c07f496181661fae1c080670fd5022e04587ad0f4e241400b8863001923b63338a2d1935236e63b8c5d043e2ec2431c06920b120e630a8648906709f45514591855e2b02253c37f06de0d861018284868b001c00087ad0f4e1eac2f5838106fe0dec1b7802b005a06dc129824b138a188c30b88390c922dbc89e812d16b202c45ef40b5800e00043d687a70bd60e041b7913d00562d645cc81b701622712045c7a70f561eb45c0808b12ba0be42a080750f522e0c482837b06ee02d41b0832706420c944c68ac114c6062c08b8537012a199c49584a70b2200c401a8033163628644aa916103ae272c323802d140102d63d387ab0f5a2e04045895d05f2150403a87a917061e7c1c080b50bbe167c2cc859d131a2d8c333818b022e027c04b8ac114c624ac361829103ee45644e283450e4618bc2c8803500662c6c4aa8a188b2306f44314345837a236c47087bb0f7e1f9c41d87f901ca0d940d1813e83ef1ea43d387ad17061eac5c0811715821b0c4ae85f90056008c014914903422c6c0fb8035176102d63d387ab0f5a2e04045895d05f215043cf80b50056008c01481a10c5e164439087230dd21acc0cf83448b231e9c3d587ad1702022c4ae82f90a8206f403a87a917061e7c2fc85eb07020dbc46c88e10f721efc3fe87f9031204fc4c6818b036627140968b6f0a5a130c8ce89e9093b2d8c08b8ac0834317ec2fc837f06f6094c20e8a70833f1eb43d385f90bd60dec1b7853305e22dbc097803e816b1e9c3d587ad1702022c4ae8541037a01d43cf85fb0bf217cc2f5838106de06dc4e281a1016a067c0968b6f1072124c2968b59067a20cc26a84fb16f211a43338423093a33445fe8591145a)))) (q (q (ReplayFast.packedGroup 6 0x2c8431885fb0bd60d845ff8cc10ef63334249847b16bd0d862fd837f0b2e1eb43d585eb06de115c24c8361063f1ea43d38b5f063e022a3bdc7a70f5217ec1bf838101fe24bc04587ab170a165c5908631000224245ff8bad0ef60e4c070861d076211845ea45978f761ea43d3859716bd1efe1c085fb06fe425a2cbc001000e1ea43d3808b0f5617e42f5837f06de1a14554828515920834012802d12c62b9c88385968f7717ec2f583c909311ee63d687ab070217ec1bf80ff008e011422b4643853212b407245c38f561e9c31087088b2f14cc1a24565a2d600321d9c92f12f2287a18fc685155105763d487a70fd601a403389c7105a310a047c7a90f4e24242fd85f3063e023c83486050c0e18640ae908b08d1023e04787a90f4e0e042fd837f06f6000447f8565005a00ac013824b01fe24bc3218613076515963d487a70bf617e483486050c32184c20a8b2107260094583433d95ce02d63868344811f023c05a418180220032047c31f0f521e9c4848017011e060400641ab8c26060e310861083030c7c0c087a70f520264497809f131e005c03a837f06ee06ac210808b095a06fc3d487a70f562e142fc85eb159221fc4e3833d16be10bc5be85970b7605440c187fb100a23dc421887d111a15948af84c316e60f4c296433d81161ea43d3837f06de1a1413f8aa88357046c16e826a8303022c3d387a9063e026449784ad0532027c4c7808f002e01d448483810bd60dbc3dc833d029602cc3dd81ab06be2d7c0c081b7138d0d7e2fd85eb092d06ae1c085f906f6008c01581492112141c08e4181837e02c42e180e50fc61fa447b88bd100e20040d5835f03011eee3d487a70f562e1404583810bf617ac1bf837b06de190c3bd80250046093424981b7143e2d7c4e3863301622ffa3dcc7ab0f5217ec2f982dd08d2141c370433d8f521e9c19e8b7d070217ac1b787b90366271a19ec5f30bd60cf42c347b9811612b414c81bf0f521e9c2fd85eb0b2e05440c18c410ffa23bc3f280e508fe02b424b8b5e8ef7022c3d487a70bf617e41bf837b04aa107450f8b411641190e3d487a70f562e1404583810bf20dfc1bd802d004e09340a48a1f12f2258a2edc069016516d63d587a9063e16d430c9182833f067c33345b7870e00541fe83b08b6b17ec2c8c5f308e513ae30c89e8868b1ea43d38ae5068a2dca274c88b10051276311841e87671eb43d586230c950d160978c2e851b0ea4239415d8bf617cc308861908e5053e0a7898912fe05744b9414f829e26c40a88af884c71a4c62141f785ae0ada062c667145a03120abc3fd00bd053e0ab814f137d03a630c8610818b1e9c1bf837717ae09bc062890f00fa2462062c07900f625da05ac37f06ee22ea045c7ad0f4e17ec2f9838106fe0ddc482808b018a26340cc80b5002203a45c7831f03ee009c006806d17c203f41fe805c83ef0ddc04585f307021e9c3d680c5131a03a418f80b50022066448285fb03ee0034038846e83ef1e9c3d587ad170203144c6826301d22e3c4ae81bd016a00c43cf8541223e1ba42fc85eb06f60dbc01282f10a66428a074c0b504c6022c1c087a70f5a17ec2f5837f06de03a4011802501fa302c0db892b138a02bc41940e986ee022c2f983810f4e1eb4062898d016a00441318199120a00348ad8cea816b098c04580b503ee2f6205ac0e9011617cc3d487ab0bf602d461186e0816b1e9c3d680c5131a022c2f9828d171e03a448285fb022e0ecc05a911308dd02d63d387ad12ba17ec1bf8381011604044958345143229c401980b487671eb43d3808b0be603144c6811716c62a8c14687ab17022e3c4ae82f90a8203a413189050f3e17ec2fc8473071a186427583b310ea10743dc862f11b21c8a146c7ab0f52044c08a86e083ef03a43d387ad0bf60dfc1c0808b020224ac13185f31762038460581f7003e11ca0fbc7a70f5a17ec1bf8381011604044958263176217cc1bb80c5131a066403691af12ba00cc50c80e9120a0dec006802903ee2e7412540e98f4e1eb42fd837f0702022c080892b04c617e41bd831f176203a450c803322a1098e3d387ad018a26343d48b830f562e0436086c3093903a63d387ad0bf60dfc1c0808b020224ac074831f0f522e0c3d58b81224a2b043618bb117b2038460585f301160ddc1c087a70f5a03144c6819900da0c7c5ec8667120a0dfc675827308aa00740ed8cb7001a0ed427d802b198903a6333808b0f5a1e9c5318a2d2175031604587a90f4e1eb45c187ab170217ec1c0837f06f60ddc1b780e902024484495895d018a199c03c8b970066286418f8bd90d862b04892819f945a2f5a062c5fb011603142f9846e81d31ea43d387ad17060c9c2cf87ab170200c40cf8b6304c60a344ae854101d10b16009800c851b098c06287a90f4e1eb45c183270b3e06ec04587ab17021e7c2fd85f306fe0ddc1468111158206143ff88030f761efc41888f3058a1dec0e4827322a9098e062808b0f5a1e9c2fd85f30bd60e041b7814b036627140a7815115fe2de42c3859112ba0a3419e84fb17b232dc669846b0896199a0cfc0c50f521e9c3d68b83064e167c3d58b810f3e17cc2f5838106de1b0429e819f029606cc4e2815116f2162c2c3873909861de40d0c8f10f7621dc274419f8f4e1eac3d68b810a7a1ea45c186c1018a) (q (ReplayFast.packedGroup 6 0x242400640c5806602bc01187a90f4e24241c085f306fe0ddc5a1826f14ce067c134807d0026263c8b18198815f1ea43d383810bf60dfc1bb8101125e02bc13787a70f522d0c533807b033d02be2fd859100731e9c3d485f30066007c057806d06ee0e0403381990bf60dfc484803900de039c08085fb0be60dfc1bb826f08de0312073c615081e11bc1d840af8f521e9c48480af001902d686d81fc815f0e041bd80330bf2008c0a480290072023c30a87ad0f5617ac1bf836f015e0bc4310864b0b86092c29682d309f60482057c7a70f520e041bd80330bf2008c0a489630072023c3d58ae7016a1eac3d385f90bd614cc310870a80731ea43d387ab170a242404585fb0bf202bc07380390c6218cc5908a1f230e107201cc0e7015e1ea43d38909003e003401987a90f4e0e042fd85f906fe0dec0118029175a107412981491642287c01c896281cf02bc01980ad0f521e9c3d58b8501160e042fd85f90be60ddc033806d0332263c0dd8c970c6218cc5908a1f083a015c018829700b224bc4b184ad05f215041fa80e6827f11bc1d740af871a00cc3d487a70f562e14484808b0f3e0e042f985eb06ee0edc015813f164212a4318853f07e22e3442e885f11ba22f44428879015e42a40068bd500da01bc6218199199a263c0bf85e30ab62df42c384c309f6139c5b340af802a0084057413f87fa1e9c3d48033005602bc0108909070217cc1bb90a9001a01b40cc837b05a64442057c7a90f4e1eac5c2808b06fe0dec12a8a1f0c66325a047c7ad0f56188c01ac3fb107100ce5fa8597070217e41bd8035011e10140a487a90f4e258c3d387a90bf60dfc1c08597006a023c20280ff125e17ac1bd836f036e271c05780b115522d7c1e28b730b8604b41a28b9b15ce00cc1788201143d025e00b8120811f00d409f85970f521e9c3d58b8501160e042f5837f06f60dbc0478633143e095402b8059125e258c0db89c7015e02c45548b5f20760f1419e408f806a1ea43d383810bf20dec0478963012e0522047c7a90f4e1eac5c28541011d025e01a85970f521e9c1c085eb06de004402a892f036e30a44e3819d0162310c5af913d02ba456c671408f828600c404b808e828704fc3d487a70f562e1404583810bf60dfc1bd80ff04aa0eca047c7a90f4e1eac5c282f9011e339409f8c59171a0f842cb808b0f3e2eb40a1829707fa1fe4659888b11c220a445f87210d361a9c2f090c703e6225c447822b11022394426880b072a19cc0e740358b2e0edc3d487a70f562e140458b21095218c429f803507e6217c45e87f7045a2e340d1896305f2050a0d1c7a70f52068c561808b0f562e145908631006a08b45c684a90a7e165c1db83f310ba2374442879f070217ac1b78111021606dc6148b67131e271c0d2859b0bc5068e01a808b0f521e9c3d58b85164218c41168bad027e00445c6808f19ca3164254853f0b2e0edc1f98861111620fc1b089090f3e0e042fd85eb06fe0dbc17a82bf001a06dc614815d138e068c07e8365053224ba116c7ab0f5a165c31186490c2a0d843d487a712120f6c1ee845701162c842548b850a7e0edc31883f310be22f43fb8861111622fc41f88e1011e0e042fc85eb06f60dbc0db89c7037208b42938261176205245d989630e2e050a130c7a90f4e17ac1b78381036e271c0dc813f06c21eac5c2890901161e7c1bd8011047e003432982f114ce2b9c14982f306861a6c1b28a2d04c20c8c12e8b43131e02345df422d827e0d843d487a70f562e14484808b0f3e17ec2fc85eb0a5e124c37480110e420d8c34d800d0ca628b45a18433092d00d63d487a716420e042fd85f906fe0dec01880ff125e00d40a48962827f0a543d387a90bf60dfc1c0822d01fe24bc0df8597076e17e42f5837b06de05240db8963138e00d40198b21143e04fc1e28b5f063e02c45ef812b15ce080413e413f8f521e9c3d58b850a820be4047837b06de2dcc09685bf185a04fc3f888f710f6146c374871515ca30a457385dd05e1124e5d2808f17621ea43d385f90be62eac28484e116cd0a565d1822d83921ea43d387ab170a022c0188295052e124c02b8055143e258c31982f7045a06f42a088270285124e04787a90f4e1eac5c2808b06fe0dbc3bd8633143e08cc3e18c770926302a3e1c7a70f520a543d58b8501161dec3198a1f00b2258c119892f037e025c14b803106fe0dbc38d871902861fd446e87e701ce0a1455487bb84f231a2116c2f704591dee2cb8295080a0d841bf836f0bc208cc3158283042517865ff87a90f4e0dfc1b7877a852b00742cb83610f521e9c3d58b8501160dfc1b78b210c620a545ff85e100be08cc3bdcc73092709e424945e1870217ec1bf80fd0b2e0a5404587a90f4e1eac5c28b210c6200741b08909001a057461442958f5a1eac31182948bbf189c837459786fe0dbc2fd85eb09320a0c18f44a588c201ac051409780621ea43d387ab170a022c1c085fb06fe17842ef84ad094a24bc5a180fd00ae015404c809700ea287c4b18a67131e0bdc19188cc852f022c3d487a7052e0a6450f8057125d0d862f5836f06c2009401385fb06fe1264142831e86c31ea43d3859716420e042fd85f90bd60dfc1bd836f01fe24bc1b0802d029206dc4b189c7006a2e640578493850a2aa21b0c08b0f521e9c3d58b850b2e) (ReplayFast.packedGroup 6 0x11fc2408cbc8f83112484f46858f561a1486687c091b31a14589863313e9234e0e9880b8c0645e440548cd8f5a1ea40458b770e7e2bda45fc6570ff922f644a885491771b0450448b5804207b2449c6a90cba1dc4863875121f2224a3f4c8e50fd122b63d487a7169a2d3c39e8b46913343540ff4895919e22ba43fc65d0d5a1e2c3d9428d8bf617cc146487da08e211a43dc66f0ccd21e68bd839890ef3354668878b226521d61f0821908ad217e330856308591ece3a987b311d1211632e9056907b1eb43d58b1716ea18dc508482f8f5a1eac41741d5844207523f4c80b0442073a36ac6d50fd2331a36ac6d510e920c65ae8a910d062d523f3c7ad0f4e1f9c54640c1818220b63d3860b0f5220862cb876690071eac3d3808b16e218c458a47fb959e1bbc5a547e9997e144c61046d58a1e146461246858f5a217a2f0c6811695165e18d905881830dfc1b787e917ea0304315827f0bc2200a060cca90cba1eac3d3837f06f60ddc1b78c850b2e18843148c9704fe319c342870d05be307c3fd8c930a22019430687ad0daa030441e87f10d06217a3fdc65d00ca18341bb836f105a1b54060831d0fe21c5c340868310411c5e3f887ad0f561c1c39f89eb15f618dc57447078f5a1eac3d487168d0b18a4310865d00ca183430587ab0bf217ac1bb836f0a161c1c15c831d0a5a1b54060857f0fe21fe422184750786215446788af0d0a20c4419868c8d0b1eb43d481f50d06285c39e8a108b2f32a4651878b0116165c31287fa8b2f32a4651878b0d5a32143d3837f06f60ddc1b7827f18ce211443b82df0b2e324c28786848b2f0ddc1b7882d0b2d21de01f82e1183d21d666f8511185d1a160458a9b0dfa1a144698863a1d20f0a42fca0d219a2c423f8c7ab0f4e022c57187f10c6a2c7a42ecc2910b3041466c48458bf217ac29945e18c4e0194306860b091600ac2f08442907b209c3d687a71072208423a83b915061a0453e4839982e1444638482183fe207c4108881106a216445a83bf0d1a18c431a9082904f1eb43d58826906718cc31a8a7e90631ea43d389db13b21cf44e9482f953e275431b8a7c905b18342bf84dc90531ac466f4827953227443198a969013312c162c103186101361268253009a0b12403c4930f5a1e9c577868315e1200e03283810bd60dbc245802b036603722cbc31d06f6165a3ffc7ad0f4e29cc53c868114e91ff644a86028ff31eb43d587f915c22b143198ac68ff31eb43d589e513ce18c44ef47f7a16a07f23f4cbf519521fa43128629192e328c3c587f901151fa664580650c1a1eb43d585fb0bd60dfc1b7827f0fee18843138c97190a124423c80c10daa1fa43f547f799461e2c04587f70c461fee64b87f98d26326a3fbcca306fe0dbc1bd837718ce322c2fd85f90bd632142488479183e14cc17882e10a322b3a3facad913c618cc56d47e98fd21a0c5028b550c6e2c223f9ca05140e18c44f947f18f561e9c5718a1c85331eac3d382988fd71eb43d58a91151e18c453d47e98f561e9c5718b5c8fcf2d3c3418b4885330a643f386ef0dda29b23f3c7a70f560a6401f86f115351f96433868f0fc7239c45647c3a1ba07fa2f0c06501ba05bc2f047c18c62283a3bdd0b503fd1d2e44c86028e93224430147458a160f0a3a1c7ad0f561ea433a86730e2f2dfc50b863716311b56032860d0bf617e420a90cb08391a6e3a58745006517861bd836f0b2d170e3a48743006516fe23c8cc28b371834302801b0761165e17882b88b23112461e45678d02246c058899c8ab728943408a228a831cf451a451b87ca0e5228bc23303d9139e517874b147d12b6518873f14b512a65ee844f19dd124e34386850115106e227836288331eb43d389bb13721a0c4cd406580ca326a1fad175193d0f1e16990a6876730e464587a70be617ac654858b0ac61e2c5a94361966e2ccc3388a3e8687180c82a83be80cb218c032800306860dfc1bb826f178e183430285fb0be617ac645846f089e0ec41b08363078e12421b1c6670f5a1ea41b18b2286c30d8423c8c97011e32121b1c681147619c4593406590c6019464b8c810f5a17ec2f9837f06f60ddc1b78bc70686322c235844b193609bc1b1862b18ce09fc3498a8721d601b482c4363992e32043d687a90bf617e4642841507ca2c1451c867116010d863d68c9b0cce0dfc1b7869308f21a1c6428a870c5609fa1a2c715193d0196640837f06de188c312827f190a218c5e3806519160d0e038905880cb1eb42fd85f30bd6108423c844b092211ac59186670d062a12031c0650002018a19ec6d50c210cee15280fc8647197c346842910d622ca18fc5cb0f390a66537908f15310a5e34586330df10a560a2812085270e2c0bd84dd0ba606da134c4190bee106a130c33b0f0908b62579146835312dc2d185fe834b07140db41a3897e03f20cfc2a504dd05fe00a8615136d05762f285e908dd05262a285cf096217fa0a1c0110bea17941a781b3036e05ac83040e78352159c3e08808818b00748a640af871613f426d403980d610f2019c03900661eb43d587a90f4e17ec2fc837f06f60dbc0578023005600a420b8b210726115c12586170c923204642862107ce0bc428b8ae6815f02bc00b803300ce039a057c0af002217cc2fd8039018a11ac019806f015e008c073c7a90f4e))) (q (ReplayFast.packedGroup 6 0x10ea221c389088510f61c4843c88830e2422047878f521e1a39bc7ab0e6d1e763d3879c8e6b1eac39a47338f561cca398c7ab0e611cbe3d5872e836307040d841b5838206d23cdc7a70f351e663d387988f2f1e9c3cb47958f4e1e523c2c7a90f091e0e3d487828f031ea43c0477f8f521dfa0bfc38502fd20960268a008a6f0cdc29b422b84560d9441d88dd104921061b285e3226e210241bc83706c927461b288431081273e01583de939b019c07580a4938b08840fe49bf8cc219647f449bb8cae401a457c6610a1e157483e449b8c064124457449584f23e62143c49b0bd21252140c28106d60a1a4dcc449072926de26f83969367197c21442998ace124c14c49b1855e046a4d3d053101920a63568828911f223c301498d8f6a10b42ab898d09bb0e2c26e49a58cbe41b24cec415002a10723fdc7650aae41b22b3c5670f561e9c3fd499b8f561e9c0458b5d0c622c3a4c7c8e908f22ff24c6c50b20ad26268da83c0912341e421648538d6a1af455e48198cba180c44888e710a620641e1849303fd25fe42882c391ca0b0a4bbd1b7077d24be8da8394923f0b7c15a491b8ee23392487d175049924266638cc1199225e43c5808a920b013430848f1801e45b2477c7a90f4e23ba46cc04d0f561e9c2fc85eb209921361f2882d89c20e5a403c3e507211ffe02687ab0f4e1c2c38487eb85be142c3e147e1906a1f823f3d10303fd1f7e44087de879f0f94428907107210e8e440884d07310e7e28c83c2841717ec2fc83a10829030640387fe80cb2694058891e809b0e8c032860d06fe0dec02686250416082400682b503ba004412a404d87460194306837f06f6013431187e6809b236406087bb0bd617ec056849906de0dfc142839f07460194306860b06f620b449583cf0c5e01343f5482d81821eec2f585fb015a12643d4836f06fe0a1454987a7152a0ddc416831d14e623c439f8a2311ee33ba478c37706de20b418e82b70746075c32945678f561e9c2b3908d007d159e37686f515a50e8e1d1862b0bd617ec06080ad093218944bb8567121e23a4316c7bf192d159e1d1897706fe0dbc06080ad050618ac2f585fb093218a431287a70ace20bc4788ce719d21e2c54a45678746189464b83a312ee18ac2f585fb018202b424c83b389261efa1d1c3a30766188c64b43b387460e7c06080ad00ca183430585fb0bd612641d9892b079f17ac2fd80c1015a12643d3837f06de09f43dd88e9152a1ea454987ad151e159c31083cf1945159e3168c72879f17ac2fd80c1015a12641bd836f0dd20bc448d43b381821eec2f585fb015a12641bf836f04fa1ea43d383770766243c2b3831d0c420ae416f88d9152a2a4c53983cf0e7e33d246cc8d901810f3e3d487a7152a2a4c53989050e7e31ec3e18cc887670e7c3059169018223a43dd85eb0bf602b424c837f06de09f42b386210766328a1d1c62f06fe0dbc06080ad04fa0e7c032860d0bf617e41e787bb07450f3e1cf837f06de0304056827d00ca183430585fb0bd60f3c24c87bb125e24221e7c62f06fe0dbc06080ad04fa1eec2b343a3905e0f3c1e5800d09b20e8c008841e92f31a4c66149778c561894032860d0bf617e420a841d12c700948684921934e02c449049258e2a1bea3f9c9b3016224923dfc7ad0fe61efc31b863316111efe3d687ab16aa18d4585462d818223a41cf860b22d21eac3d3862d198233a4666867f0e7a10b443388e710a620641e190af0a160b7c38645678bd617ec06080ad09320e048ac8567105e23c462189630831159e2f585fb018202b424c838122b2019430685f9082a107400a800d0f7e159c484899b1886258e0ce8c288acf0e0406080ad22b21eb43d384810ace30fc610819d1341257611181fc925f23a4495c57f0885246e53587ab0f4e2a543778a909233197c216490f873e182c475c7a90f4e15f43b248d191622342413c8b111d50e7e06080ad06fe0dbc1cf862b0c4e0a14413850b0f76243c14c8ca2921f0e7c313862b06f60dbc17849098f5a1eac4e78a910c662a3a482c7ab0f4e2a543768a9090670abc36f4827873e18ac1bf862300ca18341bd87e701820e7c31587bb0c4e17e42f5852f018202b4315836f06fe0a1431386230c161ea43d38a9b104e339c3c5882119d11f9e12682530026009c006439f906618a436a837f10660dbc06080ad050617e42f586290a5617ec24c87e7073e082424984810532331a1cfc5eb0c1618342fd80c1015a20cc24c80650bf218a4295837f06de0a0c3f388e9087e18944788685083a0e7c47fc025001923c62408cc08ff71fec5a7439f8bf617e41cf8414905f1eac41747f38f5a1eac3f947f58f5a1eac3fa48ef8b061d9241cc7ab11e120ce2fc85eb0a5a030441987bb015a0dbc1bf82850bd617ec24c86210c161eac3d487a70e1a0b7c477883911fe1d9c46c87ad0f561ea43d38a8f152a2a445498a730e7e33246748631113123fe06085eb0bf602b424c87a70f561c3482082af193e29a446cc481190920e641c8c6c90672364651482f905e20cc4eb8631139923c641e8a130c6227da46cc5f90bd614ac06080ad06fe0dbc13e87bb11b223c247bc7ad0f522a3c3388a9291e317ac2fd80c1015a1264477c7ad0f4e2a3454b868115352366649850f19091a163d5868511b123b63b8803291d3) (q (ReplayFast.packedGroup 6 0x1eb43d587a7153e1a045534a4f999a32f41f28cac9453332465d83e519d11d063a087470065156e527855b1451293e24987ad0f4e292c3418a4e905f009410943b3876620ba1a2c345194524be1f2892ea34346d41df492f925e0efa4acc37f12b115960338564a33f0c0439a519d800e000c07e80fb05520182199c199066604828c6c5ad23170cb40cc51898b42162a8c3c0210761461619b826ea307181c305840307ba151c324518187060b9411e8214a2ff0a843515179805a085a8b0c281050600b414e8214a2bf152c2a183d6a2bb006c8a0515b8d26456633d8bf9913641425fbcbf717f217fa8aac7150c7545461f0864ca29b00740f6514981ba03548a3c29f0201451628783c2a27b143c578513788f210a2613cc29184e0e0a3ebc7d710d944ce3bc91a3228931b626f8c6ca2473b4c1ab91230f0d44be16982b6a257142c892c4df09b1448e2f2879ca23f137c26b511b8b021372889c469014d44460818eb4a20f11246105103871645b2880c38b22c543be0d980dca1af0cc414d8382998b1db43b385a519892f4e5e98bd10705434638a863ea19b138436750c78e2a1b2a85dc2cd151d42a615386a292574144301886921d224aa851c8d1103941ee312907a99fb380c1f38cfca12f0b7c0fe508f88f610a2846c3e71a61422628783c0a10f12cc1ed507d93d2125a83dc235042526e61f689b8a0f30b5415a433b89760cea837c01920bd415e15b87590dc941561f0850b07b91d163a284d8a09b10a4339868ca093019c05950418c0a0f6a81fc62307b540ee26f905c95f3103c57c4a69889229a2751cefd02063a8a055cefb02063a82053c0ab0006029a774c4db09b214745c24ed38ed61d9c1ab831e9d4f1db43b2832f0f0d3a1e0818ed2998b0cd43c34cc186021cca618cc31014532fe2168c6d8aae136a634c4f509b5310e77f81031d4d24ae23d892a987b30f47a44c3f87fa0f6c23a8429002a11141d74c3d82063ba2495c92b077d2f8630187b717c130c619b826a984b1124611d0510c0621a43db8c218856155c5f04bfd8a160f025f0c4db09be0e622ddc3ff08062e1426e84db0a4613d42ff40e78b76039a5eec61507f60ec2534cae30c0611d43db8a689777160426d4bb789ee136a5d8c4fb09b2136c1d7851d07ee2e12500c3e114012eb627d84d9075e136c2e3840d0a652dbe2858b6e974f0c2c3994b9d87c20ec25c7c5d109b92e162b585750bfd2e0e2a284d897031dac3c383670f392df62d584da96f313cc26d4b7389f213625b8c42d16df155c26e4abda0a2180c43487b715791326264839896cf03b40504b63820a3a1a5afd0e915e12d76301847b10c52d6623c88fc96a70c6c4734b4f89661a8a5a6c01f07612d1e87483c0968704146f24b37820a3a8a596c5470a5d2c86349863c963f08e41094b1b8e66115a58bc6130c212c560168ae6962700541fe914096230fdc1ed4b0f8c460fec1ed4b07843e073a57fc2c115e12be600a88dc95ef12bc1d84ae78c462b9a578c47907852bbe23c83ba95d30b840ff4ae787f60f72572c2c107812b8e22488fc95c31934324830b15b7151c3994ad9870a18543084acf80220182564d07308512b1e11190b2958b087c8594ac385be0ae2560c30f05612af61cc84c908552aa6075805e95470fac1e04a9b87da34b254cc23303d12a5e38a86cc952311ec83d8428951f0c5415b455f8892157c84e4a8d88ea23f24fac61d13e92a0e25d80fe94ff15540904a7d820a3a4a53dc355036d29e622780e1010529d615d86e294e70f9c1e04a7185ae27da500ca0107b529be11381ce94db08640e74a6b83a622a618788a894d30f6c533c3e1072928ee84384289463212444d867c945f01a400d8a2d870a0032074c38501d1289638a8a238e921ec437d4a1f820a3a2250ec2df14330b4c15a4a11820e3c3a507c76f0d2219da506c2d513ed281e30e80210769280623a842893ef0c6c15b49f5804207c2495c42907c211141d848e780d2062c0bc48e587fa009c02e48cf889e10a2462c01922d923060838f1291630bec17848a985760ada445c47b078522060c580170245039e0dc80e6827f0e1409f4861809a435a421c07112550a56008829482af00540ab4189837606223d1c30322351c8e3d287228e431e9439041878376061a0c2c1bb03091e463d087908e3f1e9438f40e5837e03923bcc7a30ef120164218804906b222c43047d7906a1f5a3e6c8350f991f5644087d48f9722043e5489d9162231244dc8cf11511f4e46787d2912f239c44e47c791ce1f1a446c8e51181221e472889a8c07225c30145e3911a178a442c8870bc5220e44285e2907f220c2f14365907e0d924f9c78b0cba1a3a4f4c385215126ee32e89ba93cf198c47741a58ba60692116c5c904590c7e3d3831e93cb1eac89742618f52098219dc1c70675068e0e381a2894b006c25249df8042457201cc38900712776195914a8c8706fc32149d3870a277246ec385225520ee24990ee8203071c08040fb838e03ea07fc1c701fd0ec61c283b081fb071c07e41998386066221fc389087d06de0e081b6836707040d946a38f5a1a8a350c7ad0d411a7e3d6869e875f0e141d743b5870a0ed226cc38b09b1135e1c584d6875b0e141d643dd870e0f721ecc38707b10f6e1c383da89b70e2c26d443b8712) (ReplayFast.packedGroup 6 0x233423a8c13085a319c8e08866919b18bc02682f507670f6c8b283b28dcf0f842fc85eb19860f9465a877309f614b2179cc9b0c620f84317883f05e61c1c44788a50cee11140d388cc85eb01341bf837b0dcd0bce41f86370c620f8431782f3088a19d417a88cc9207335c2248cba919b322c438c449190120fe32d8c8a85e7427417946e787b6009c49142f3830e335c31883e10bf617cc17984690ee648cc26f804d0f561e9c38a86c319aa1c2c384850b0b22332c85c84d28b231eb43d487a709aa241c3b442f38c6e18c41f0862f009a1eb43d587a9166627f43fe81a710e2293c65683ed1752009c1ee850b05e6332c2ef84d50dba482466a42f38f561ea426991eb09be23320c3c3e10f561ea439c86e70116326c32c89030e7a1cec3b8818705e6164441f909d119b1b74669483f8f5a17ec2f98469111e41c4599808b009a1eac3d384df24321c2459786ed073232e22c8c7730a0e16423bac02b07b51dce2fd85f322820eb400d846e8b23427466942f38f5a1eac2fd85f30bd62dd459c858508de11a400d84fb2281061e64d89030ee21b9c1f087ad0f56111433a818714be0bcc4f683b085e70dfc1bb826b22ea24120c3c9030dce022c39e87390be617ac1bb836f030e052c2c5831d1199061e31783e10dce11144818c9b0cea18dc17a87710cb2022c3d587a9030e17042c8844905e643c4669459181162a9c65642f3993618bc1f086e7088a240c33a863705ea022c2c8873b0cb20fb42248455149e2f3c5d488d3070e01a401390cf18a9061e64d862f07c21b9c22289030cea18dc17a85910eea14fc25187730f3e20fc17990ff030d1dd65c48449171516462c88c4085eb1eb41d889ed034e27220c3c73907c21b9c64d808b12061cf43b987750c6e0bd43b8862f009a1eac3d4818707da11245278cd317521b74013921907b9061e045804d0f5a1eac3d487a7195a32dc22786dd030e486438489850dda2ad217ac4450c5e1eb441c8987034e061c22a844f19590bce64d89030ee614fc3cf84a3111218dc22287710dce022c39e873907c218bc3d685f90be617ac17982f50b0a20e40d38ab50dda14bc5b442f58c6e240c64d84450dce022c39e83e10c5e1eb42fc85eb06f60dbc1c582f502ca05a441c81a7156a1bbc3768adf16d20bc429984db005a47f217ac637088a326c48187710dce022c39e873f0e720f8431787ad0f561ea44f588cd034e2ad43768af524321b74579838f196d0bce4708739009a17cc2f586e90e3e0bcc17a8abb0b0a0e2c89d4abb8f5a233456f8907855e2aea482ccd3089232da481c7a90f5a1b9c4818b7a8dcf1b9c1f089070d2624124cdc0150761241633087390bf617ac33289050b7e1244553899aa44b33b48b9c5df22e51bde3c586f6a417336c2ef8ceca2bb01349128830953f013423a9225153d241e31887ab0f52241c5bdc73916cb013489d41a7834e0ec259ac88d111d29660eb826a8dcf18c431a873907c218bc02687ab0f5217ec2f98cd10cb229645278cad08d20e1c1f68ba9004e0f743738b3f0ce60e3c5b2921916f61d043a587fd218a22740e786c918aa45d466946e799a21ce43d587a90ce21dc43378a4319a6199c39e8b3524321b9c3704a5999a218c41f0862f24161dc452c8cd30fe2141c8ae520ba416334432c863107c218bc91387fd113a457426f86c92467141c66941a786fe0dec0d3515d870a45740a0520b8d621aa49054a5999a21ce43d585f30bd61cf4338877119a613ac2c28a5913da48c62839140a45f009c0ab4c078d52301a916c01100bd48ae11081faa45332041f68ba2a44f0f843d587a90e0e18d43188a1aa44b45941ed522380420032910c5dd04fd30a60818c28a43f1a9c3558ce70bbe336290eccd519a6486e3538602933b17ec2fc899ca43317cc2f584d50b09485e8bd8390a42b437c45152138cbe4272908c2df241f0aec15a520d8ece1d9418d8586a417332c2758cd2a4131c54669520780ce0a0a902c38722ca0032901c02712510d0e1f2834298d731ac6098cb8a40319743a451ff833a02e28fec115001947ee35491f98cba180a8cad195072947de87483be980f01343d587a70d5a301c67849e793ce41628fac5df19ba30b60828c2c90bb177c42e51f3982631c2482c387120947c60818c2c924b1a9c49251ef8bf217cc26a8508a3db09e40fd51e7870e479a8f5c6ab09c2134a8f4c02707b9479e0138180a3cb33cc8f1c6a70d5633d42ef8ce0a3c3419460851dfa3c233d42ef8ce10d56477a8f0c6a723bf45d467941e383c60ada8eec649192d476e8bd8396a3b3473c37e5055a0aa18fa418ca9f0f5a1eac3d38830a3af041461450678f561ea48338c9ea3ab1a0455051d38d521c543c591d18df2473e46887fc828317ec2f9837f06f6277c0a0813ea39b10bc2c251cb99b2138467251c999be1e2c67050eb86fe0dec1bb836f21d6319a8decca90f16328a04ec09d2379471e674878b19cd19fe33f8602a38b00b412551c3a322073a8e0d04703f946fe3a488970c7d46ee06b80db212f01b40d948e9856a411c84b486191d221828dbc4790cbe438e871842890c31eec43051b386fe0dec1bb836f18cd1f363e6885aa36300a44f4455b8f5a1e9c2ad51ab88f232128d4c233105d469e0b8800ca347304c6734aa78e761cf48364a9f8926))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc23485970b73185464b45978bf617cc23484450cb601343d687ab192e023c3248c8507c20d1a295c5fb0bd6125c1bf836f0506069c32d8187009a23dc3dd802d0426086429584450852219c2cac897164114ae1bf836f050617ec2f5849711ee095c1b186751075106e2fd85f306fe0ddc137846f08362f1a1a3c47b21c50a2e22290e2834f419c64d8c8b030e17ec2f985eb0922069c2378c8506fe0ddc137847903ae0d8a0d3c5fb0bd6124483381a71916326c0c3862f0f5a17e4145841d0a563212145c595190a075e22684470cb61eb43d587a90f3e0dfc1bb869308f2022c5aa8b570e361c6433a86c30eee1ad45258ab720a21d2413581d7112a414c502914315de0a2c1a385bd170e21022cac65b0b2a25e42c8847f12462fea2c8c7ad0f5616421ddc50b0775165632d87ad0f561a4c23c85918ee62d52295c69308f22c220d3cc8b193641a40c3862f0f5a17ec2fc85f308d210540d38cb708921a4c58041a78bf617cc23485f90c5e105443887ad0f561ea41bf837716022c1458182f90d8618cc51c81a7155d13ae27d84d887d3112417cc7ad0f522c043388b04834f29644f84187834e03942fd85eb06fe0dbc2488187182609fc418418787d217ec0d385eb030e0134275838b0c22124407285910a1613743b182b90a160dfc1b7883104fe080417c8c8487d317ec0d385eb009a13ac1c586110922039431785f306fe0dbc65e83eb10622ea429583e88b23069c2f580e50f5a1eac2fc85910a662daa2c8c5fb034e17ac24880e50f5617e44bc84790a662d2a295c28320ca11ba275c1a701ca0f843d687ab0bf617e42f588d90a56124436a8b6b0bc2200a1f7c7a90f4e17cc2f5920c85f30f8434283b90f7d061e0d381870c5e28a41c28b6483eb00b41ee41a787c2039464d81f5191617ec2f5915d092e00ac17c81a707dd12ae6098ca287df17ec2f5915d092e1a4c31787ad0f560dfc1bd91b319261aac1f78c9f121e285217cc04d0bf617ac8ae849700561a4c54f865720a21d244348895112e450c31d82750432084c1f78c71020e0be21f7c02b070e18bc82c904500da433a17ccc3308522b8c2278c81145e2f020facc9b107e326c07283e105f20fbc02685fb0bd60dfc1bd837706de1a4c54f915d092e41443a4802b112a225c3d883dd228618ec285827504321bec10981f518cd0fbe2ef8ca285f3177c64d80e50f5a1eac3d485fb0be60dfc1bb8c8b19461a9c64f84eb22ea11a4640826b0892290c59f867116710bce31782f50f7d069e02683dd0bf217ac2c841578d4e2892072c1870f521e9c0d3855701ca165c67740e582ae039417986310116069c2dc818707c218bc3cf837f06f620fc2558b9523be31ec1f78253176a489c2ca82f887df335c026802707de2a341ed44ab8aae1ea43d3859687df11142db890285f31d2c86f853f0c6e0fbc44490b303fa23e41a38904852309e4859415785e60f84466863101ca18bc1bf837b049a18dc3d6837704d62724913832510720bcc04583e10bf617cc2f5836f092e09fc01589d519360d1c144874313fa0a4423480eb02ad0a465c381a7244e1654318808b0b7218dc29f87ad0f3e2e8c1f78841235e0be44a540e585e618c404581a70b7214fc31b83e10c5e01343d6879f0bf617ac1bf837b06ee00b41ed86e7120e09541359227042627242ca89cb1072245c03a81bf09560a442f1865101ca02b424b49079916241c17983e1009a00b41ed86e704ea11d43189229230e111419149858fc61a32483c6e705e60f84026802d07b6069c2ab87a90f4e17ec2f5837f06de125c48389850ed2000c00c810101a60c6c0d9498585e600b40268217070e069c2ab87a90f4e241c3b4837f06ee0abc00681f100ce09ba483c38716c91b9e37383e105e60e1c016804d07b617ec2f5801100ba241c0758496920f0dfc2fd8ad701f9241637787909073326c627825f178d1b9e1f082f3005a01341ee81a70aae1b9c3d587a90dbe304c1a248338be60ddc033806d03311b9e2fc85eb0222136c2c8cc130a5d0bce0d38557009a1eac3d487a705e616443b4870b10661eac02687a705e61c243738c9f190a17ec2f585910f4e1ea40d385570eca124432a86370c62322c3d687a906fe0ddc41c890508462d5c50286c30cea2adc52c8a4a920b1eb423c8b229073111423c87738f5a1ea45ab86b511f91646179862f030e0f8402687ab0f4e17ec2f98cef19ae28a4664883f070a0fac5da80150762111423786110e12142c54891e085e7061c1f0862f05e628a467a87730e2a141c67942f38f52069c2ab87a70eca3214318808b0c1e0bcc37687150bf617ac248862f0f5a17e46558c8b193e11e4275852b16910fa61f08a4f13362ea2179c5fb0bd61244318808b034e16e429f81870f5a1ea43cf8b9319aa331c85683e921a62d5c2228595064622241a388f90f21069e318808b05e61bac651890505e6180431786310c6e061c1f0804d0f561e9c2fd85f30e12142c2c88907145233243b983eb24322ed441c81a7088a11bc5488c111247008c4f449078f4e24143d488d922ce165e2cb87688a2f004c28b4591809a1e9c3d587090e160f8466b8a4f0ee623643d687a909d613542c88cd30d862dda482cc8b05e618c431b808b0dd60f8465187ab009a1e9c38582df0c020dfc1bd837706de) (q (ReplayFast.packedGroup 6 0x79c13189ef050b00cc3d687a923aa2a4a131c1e504ae079c2f986150c2e053c30487ad0f5617ec1bf837b06de122c1e983c5050a115c876824b08e610cc49441e79076122c87541e5819e053c04d81e7011600cc14986930ee20b1435881e5019e026c0a781e701161a4c0198771058a1ac4149866704c6195c30485fb0be61854309861708e631740358017111e428460988d9039e003401388da858b33643098cdc83cf026c0a780cf03ce098c25683a70e72195c303804d0be617ac2b08cd90d2619ec33c84450ee20b1466e85890c3601c462b843f08ea4144447889521421a340e78a6f04ea08641108bab105e31c22b0c09b029e033c0f38263095a0e9c39c86570c0e17e42f985eb06fe0dec1bb836f0c2a184c30b85091962337462b87710cfa223c222845521420b145e981d30b120aec44043a78cae1aa439d8cdd0cf2184c1d344ad8f5601343d3870b05be033c04d88a7208e12b43548cdd23e6184c30d8cd9138a315a256c89b029e195c82843a78d2633620f3c263019e053c0f386b10f5601343d3870b05be195c60984ad074e45622a0c89b0cf512b6358865717f219ec33e86930ee231cc3098c76874f1a0c3bd41e78c0e11142f980cf0e72026c2f582c50b1201c421f826306fe0ddc1d3826b04de079c2f987390bd616243d5804d0f4e1c24304916d07a623621d3c607088a17cc0678739013617ac162858900e210fc131814f182623644f7848b21d6289a162c7390f520dfc1bb836f088201c4035831d04de12b434d854084c7033c39c814f0136181c3d4837f06ee0dbc131844505261e2c8e482c5088201c4035831d189209bc2b084ac858b1ce4131829323921e2c41486570f5217e42f985eb06fe0ddc2c482c519e21dc41d386150c2e32e428484e104d6294a1d3c65719ce1a4c5fc8678858b182430c86130c3632e46738c5f08aa2f6c44790a1039e29bc1108bb30bb6009463c4293811619bc01942639052195c3d687ab04c61e2c019877103ca18543098617196e317444790a120e2073c43a839483cb022c34986570f561ea40f286190c3632cc62c888f214241c40e9839905760a3626f86e084c720a40cd41e5811600cc349891a8337195c447915b114a339c33e86130ee233c2067c19b019e32a20cdc09b217d053e0a78c2a82a342d4857414f8136041466d40cf8c0e23ba04dc09b18561dcc04d86e708ea181c2bf83810526137426d84450916142c26f83a7198632d404fc97f0785026e30385fb0be6098c0cd828d03ca098c373860711d617ec2f5837706de0c741628717093201bc404809f0d0630e4349814f0bd617ec24c809b23e2184c614409b86ee0dfc13586090f521dc453b8a351126033c41c85e102a225f404d800c829f185c64b409f8c0e23ac0f282c510120dbc1bb831d04c6066c37387a706fe00cc33786710ee2199c51b842f04d609bc04f861b029e311a38bc60711d6177c38c42c58c0e23ac1b78377063a1c6a0f2c26303361b9c30388eb06ee0dbc162831d0f7610bc38d808b0f5a1eac3d485fb0bf20dfc1bb8afd15f62bac33a8a3304d6076c30e861b0c2e079455686c319e633943c5871719e2177c20a47bb83360b14411860711d61eec045482389b6181c475836f06ee0c7437386090bf617cc2f5837f093201bc22083a708e60adc1698017217a045c13580c301410b1630385fb0be60a36038857f070205d426d83a7031611ca131c6e70c0e17ac1b782c504c6208c41f81b7036603342bf83812202136c00b828c907f181c47587ad0f52270c41f857f137a1cf4654483f8f5a1ea44e1837706de0c74625873f1359208e1628c3904c61a0c41186e70c0e1ea42fd85f90be617ac038857f070205d414984dd09b6122c29983a7182611cc4f7809f133e19c44ca48238dce182430385eb06de06dc0d980cd0afe208c1c04263858a1b9c30485eb06de022c019866f0cce10bc2198263036e06cc0668823a202136c2ed828c84c7022c019866f0cce19c43d3837f06ee2664135826f013e185c0ba8262858b181c475836f06ee052c18e85eb03661eb4162871b13590b161b7814b0bd606cc34982c506de0ddc18e87a90e36325c4d7861310071dc464f47bb8bbe46f23bbcc2b0ee7040c62247438fbe02e2149c60705260e06038857f08810a4e2fd85f30dce10bc26d83a708e613742198609070217ac1b781b7052605d404d882322ad1b9e30388eb0c120ddc1b78843063a0dbc303860906fe0ddc373861d0ca209cc41c801f0e86003403787638506156a3a1c36f06ee0dfc1bd85f30c0e182442186e70ca2066430e82731072007c27d811d224200944f7855a8dcf181c47586e70e3701343d587a706fe0dec1bb836f1952170c15c82df0e32177c3848c13190a142c40c8c668e33326c8de86850116184c37dc693192d024e04981008dcf17ac1b786070c12210c0d985fb0be60dfc060827f050600a403780d5087e11cc049800c8d0b32a48de88ed193d19460358461087d1786339867115d9165e8d58421034e17ec2f584910d2618bc82186b30f5a1eac3d4837f06ee2d5c5aa86c10d6a1b0c5a29051156e082c44a87bf2286077c13a826b0c3e156c1d386751645164635386ab241514ae2fd85f308d2111432d85eb092e10a443288a50b2e1a4c2c8867b193e186429545978bf6) (ReplayFast.packedGroup 6 0x1ea41bf836f00660a143409165142e0f6c1ce83a507fa2cec2278477240a481c23ecbbf044e2e5a23bcbff08a727a45ea428d81361eb43d485fb0be611a4146866708a61a0459d428d851a17ec2f9822508fe11d42dc8c9b0c1217e42f5837f06f60ddc1b78449089e2fdc6598bc9005615941d94453993617ec04d85f308d21c6c0f3828d0c3e124c23a85b9212201343d689fd150e45941ed83e1189e17ec04d85f308d21eb43d58b3901160c941c8c39519010c9617b86b310921edc44d86030cf61cec375832503962acc36d8b290b3214f43bc91a50e3d0a362fd809b0be611a411285b91936079c3d687ab0c5e184c22b83e1051a1c6c2fd809b0be611a423f847708fa11d4848837f06f60ddc1b7839118a2317422486f6872317ec04d85f308d242443d683910f7627f4504844908a50e4604585fb013617cc23487ad0f561efc2248b390dee0e423dfc607009a1ea43d385fb0bf217cc2f58cb717ee1dc40158cbb07be47bc3b247bb8f5a0dfc1bb87bb165219d41358a508f771eb43d5879f0b32114c2248b3904c60bdc29e8b9115b91aee89a888288a732dc13186bb0d8e19d4469428d8f5a1ea4019868110e22cea112c49308ea16e464d81e701361824303804d0f5a1eac3d487a70bf617cc2f58b8b18aa0a3401982850d0217048b28b7f142e0f6c1f087bb08d232b459d8455179e08946668613080a334c5d4821f18de08542288b610d8a138455f8ccb0bb60abc26d87670b15114604d8cad0b7242442fc85f309be14241cb85df0f6e4872112c7ad0f5217ec04d85f308d22cec22884530f562dfc17b90910c5e089430f87bf09be1b6c1cb8abf1092072c44d86788f7f1acc3d487ab0f5a2dfc019879f16c21b8429e82bb1112178c470871f0dd61e3c469825d13a11eee04d861507fa33341138ba8851b026c0f38c5508ea16e464d87ad0f560a3430a8619199a334c34983b307420ff45d48773844e22ec50a43b3809a0eca146cc9b013617ec2f98469051a1c6e340887a851b026c0f38c55195a17ec2f984690b72326c84887ad0f560a34669861f08ae0f8437b86750e2e1c6635586a71996177c66a47178e96223c862907103a61b1c1cb46f78f5a1eac59c83950d6a45ea146c08b0136079c62a8cad0bf617cc234849308ea16e464d90910f5a1eac3098ccd051a19d412f89fd16722a1c5e782270c6e45945d48395001e1edc37b8602851b079c1bf837704d6026c3098ccd0116079c62a8cad0bf617cc23485b91936424402687ad0f561ea4520855b14be272422a91650c6e2f3c1ed916b0dee223c469907105760a341cb46f78136182430387a90f4e17cc2f5873b0dd6335c66a87650bbe45b42c345b9813616e4316d1ab191516e60f3837706fe09ac04d85fb0bd6124464d87ad0f5217cc3168a4d16ae1a4c33985b9164d18b60f3837706fe09ac04d85fb0bd6124464d85f30dee19d41b18469073a185431646f783ce0ddc1bf826b013617ec2f5849119361eb42f98a4b0d2619bc1b185b98b7211a234dc9f30d5a126a2dfd16919b51646016821485871ab48e786f683cf026c848861d0c36185c1618cb519d6338c2df859103ce137c2708cdb0bbe1364676850b0ffa234450e892483cf187430d82c30c2e026c2df8ceb0b2242440f3888f0c3a421465a4635910e223a0f3c61d0c360074161861719c6026c2df81e70d3632d430485fb0bd60f841f6863522ba2ebc8418497004e0326064800c8dcf1edc1cb469b8d3633aa0f3c2c30c3633ac04d861d0c2e16fc67181e70d371c5491241e78586187465a809b19a242442fd85f32232186c675861719c6079c2258bd7003216fc2c885eb111e221c31c83e107da45745d78497004e2aa22dfcce319a217ec2fc85eb092210542df87be85870b0c33fc09b1915079e3d687ab03ce2ce44fe86b50d8218dc90b42c38bf6026c2f991190c2e186c30e86070f5a1eac3d487a70586339465984490cce158490f84ad19ce1e2c67487650bc22cec59c82630dda47bc59745e18f4e1ea430387650aae026c84886810b131ed421345618bf6026c2f991190cce185c30d8ce521221eb43d587a90bd612445558b2708522c94591886b0d6a19fa256c61710b90b0e16184490c3a32021d3c6070136177c1f742c38d26022c2fd809b0be6446430b861b0c3a424402687ad0f561e9c3cf85f903ce2ce44fe82f70c6e2c0420a82c317220e44594853d0b320e9c678871f0e12238481c8b230b8211dc44443a785ee1e2c3c786eb22b60c941479132872332dc2fc85f309be14241c885df0f6e33c4375860285871eb43d58b390bf217cc38a82630d6a1b04284888f0bbe41c41c88cb884c71eb43d58b390d822ca20f3c7ad0f561ea459d89ff0c662cfa0f2c069031602a20a7c37f06f6009c8e240cf8c6a073a04dc0cf0136324a067c0cf029e195c0f283a704c6053c32b80cf0586079434983a70136079c3d487ad0bf217cc30e850921862d821d3c0cf0e721c62162c5570ea10b0e067814f03ca1ce438c87710cae30b4131c61b03cf1eac02687a70e160b7c3588c130e96437c0828c17138a30520f2c0cf029e475c3098803019e00cc3c585f323ae184c2fc809b0c2a142435881e5029e195c3d687a903ce33c465c84e116c2223c33982c283cf026c46c91d7009a1e9c3d587091826))) (q (ReplayFast.packedGroup 6 0x2cfc3388a42833707340cd80370282077c2fd809b0be644640f081db0c3a424410c8225196a0a3419283e50c620be46618bd7153e0d2622588fc864b01343d587a7237e1c5467687090a16180c8748aef22e6330a17cc5fb0bd60f941f68cc3175e0bd44e68496851b0a3431a863a851b0be465a87ad0bf217cc38a86c10d8633b45588ab907ca0a3217cccb50f5a1eac3d485f90be62afc5bf8b190d8a1c541f28b6119da0a3666185df0a1108960e680370282077c2fd809b0be644640f0861d0c1217ac1bf837b06ee0dbc349859705ea125c01581e70892113c82f8bc883cf1eb43d587a916762ce43618ab2839b066c2fd809b0be6050488c861d212200dc6758cb70d261124045915b05f232ac17a847d08ea0e84679419b806e05040ef8607193e1aa4355819b0d2616fc677419b8f5a1eac3d4828d157e1ae45bf4141806e0dfc1bd824d0336050467286a72345050664f803706fe0dec126819b180e0954012861f002a026c3048607009a1ea43d385fb0bd61aac3538c1319da337c67a85970eca0bd41ee800d092e13540338140833700dc04d90910bf617ac0cd8c5b18ba31642cb82f508ea125c62d860906fe0dec1bb836f11fa113c5de806712b1066e0cd883901364244301886b006e0dfc1bd824d04aa009430f8609009a176c64f8c9b192e30e42cb8c3f020e13ec649419b8136424444790a114da00de3d687ab19360e44349803708ae325a01bcc9b072200dc339832500661a4c11285b903ce066c64b84490c2a184c2028c53196e2e940e686a923c61a9c1d38cb8839b112404d90910e9618dc8628cbb160e1e2c635419b87c2326c1c880370ce60c9434982250b72079c04d90910f561ea462a8ccd0c2a184c6568cd30e321144301874b0f6e43141cb81d309c21b146658b5b078a136201bc39119361a4c2dc809b21221eb43d58037199a18543098457195a334c1f083950e3245ea01bc32500660e443418c9b0d261a5c11285b903ce026c02687ab0f521e9c3cf85fb0bd600dc0648b27151627fc59f8497078a034417b8709166226d437685390b7a06e41a48c5f19ce1c84309840511ae238c5d988f513a2087c3c8825d18f2301c0cd40c9813617ec2f9839d08d100de192803307221a0c11285b901361eb43d587a90bf617cc2f58457006e2d6c59f8a1b154a2c7424b846907564594063805f168224b201bc7ad0f56115c192803307221a0c11285b9013618243d485fb0be617ac01b8b05161a2a0423483ab092e4594064403799360e4434981e7171a0c9401986830d2a08942dc83b7013642443cf853f006e20d40e688e1074a1864672921f20a217844348ce9084e1e342ac8884874b026c3d485fb0be611a430f89ff0d660bdc39140378f5217ec2f985eb07e20fcc1c68469164e2a2c4ff8497018e00dc4934391864a08942dc83b71936026c02687ad0f561ea43d385fb0bd62dfc5ab8a17092e0bdc056802b074a1ba438483c508ae2c64383853f199a1c8446f81cd08ee0e4459d4477894611241f843a58bf6026c2f587a90f5a0c941128b57092e1eac5bf80330b72326c0f385f3074a1864309846916762ad43768b6d0cfe40e4224870719650e9601580ad01361eb43d4837f06ee0e4459d8477074a01d4227827318aa097c53044778f521eac3d68b7f0066026c30f8ab508ae1bb41e28b6c874b00ac05687a90f5a285c3d58b7f006618541d283fd078a2db423b86ed18be089c5d943a58c2a00ac38384528723026c2fd85f308de11a41ce80750c2a1c1c23b4325844a16e464d81e701361eb43d585fb0be60e94234867f064a187c22b8391011615942c48b3916460f1459786ed1945162604d909108922ad465b878b0d4e18dc4814565809a1eb43d587a70bf217cc38485df078a14245aa8b23168a11243608cb687230f842fd809b0be611a402687ab0f4e0dfc1bb866f07221c241e2826b06c50e46338866f0bf6026c2f984690cce42442c4839119e632ec8f2871718c50e4630387a90f4e1d942ab842710ca41c41c843259936184c37d86130b720c941d387a70f52181c3b28557011619fc2fd809b0be60e9423482251936079c84887ad0f560dfc1bb85650cea2ad431b86eb04d6297a31bc7a70f52181c3fd456581161eb43d58b3913fa109c432886920e241443758ce70c6e32e2192c08b0c2619fc2fd809b0be60e9423482250b72326c0f390910f5a1eac2b291c7064a162604d90910f161cec39e8ab50b11159604586130bf6026c2f984690f5a17ac2ef85850aca32cc67484490e7a2cca2b2c5f3013617ac2ef8585009a1e9c3d58709011617ec23490910f5a159439e83259976240c6318b3913fa0c9431bc637072915963d68b51078a20f21d2c619074a327a23ec78b23ea33c21d2cc9b0ee232a430387a90f4e20821d0c7a70f52181c3b2855701364244836428d8f5a1eac42942258b72326c0268475044a11fc1468615074a0e84349871b17fe0e743ba43a1874a0a3430c8615044a11d42dc8c9b03ce01342b2802b07b60e741d083fd0db627a423e8ce517aa113c131447d8f5a194c4f4847d1072113c52046db8f5a27f433a8653139115961d2828d0c321854112847f08ea16e40f387ad0f562f945ff8c0b07660e841fe877317310e961468615044a11fc24984750b72326c0f3804d0f5a) (q (ReplayFast.packedGroup 6 0x192c12384170213199456c40b180ca042402bc0b120b201b40f98037034e00fc2fd85eb06fe0dbc248827f01ae325c01b804d0f5a1eac1bf837b0c96192402b824a80cb02c40f9803700ca32144308bf4821341640a0806d006e069c01f812f02120034880860f07dd04262fd85f306fe0ddc4ce801900260084237826f0726042451c414180da00fc01b804d0f5a1eac2fd85f90c9619241238417026f0e14911412f99c600fc6458449089e114c65940b18162019601b8064821317ec2fc841d006e069c6718c8b0be611a4659839307d102c61bf837b06ee0dbc63380370f5a01343d5864907c2322c8488037190a11e483483bf193e414c3a486a7095500fe645803706fe0dec1bb836f000e000401f80b1034e321464d8c67192e00a42ee835f0f722fd4135847b083614ac05240b1807e00dc02687ad0f5600b4058810907a60f3432481d718e502c601f802d00562fb42fd837f004e03fc2f5836f036e00dc02687ad0f560dec1788c7901620f4c1e6864905ea31cc0c382f30fe21fe437787f2816300fc0168c7906f60dbc178802b17da322c1af847f0acd00fe6458037009a1eb43d585fb0be600fc3258649016200ac04783c9079a129c2348109025e30346768ab504f211fc542412f86f60dbc0f9810905e20a62058c0370f5a01343d5803f0c920f843258219190a307c0588ca30212209428582df016902c628c82e1016900fe01b803f00cb069c64b403f83e6322c2fd85f90bd60dfc1bd836f004e00ac88481b701fe094c0a083e107920f3408482f1007e01945ef8b99181a088c170899113c604b44a4406586f60dbc0f9810905e201943fa80b1044612845d940b19326280c058891480cb0dec1b781f305e217e48848065025e30ac5cd8c2f0cb6088c37986f1237d04be1708137025e2ecc111893a80cb1eb43d5847f15a227843198ad2807f0dec1b781f302120bc42f581b70f560dfc1bb8bff184e339c2b382e1007e0194376892082830dfc1bd837706de05042ef81db10b2309a0edc1f3028204241e981d786fe0dec0138253076505061bf837b03e6009c12985fb005603fc64580370bf217ac1b782f102820f4c29781d7030e0bcc3f887f903b611fc60641db8bd60dbc0db87ab05c21bbc3f98bde83af00dc1bf837b06ee0dbc5ff8ce3184e339c32d82e12132339490f8150829f411c8574141805617ac02685fb092e0f5a095c6ad0c05042602687ab0f4e1c22068c1cd167103263388b2881371eb43d4836080b32294432405186fe0dec1bb836f00a2113c5e4844900a332d42258bd6806f014401b85f901a2191c2fd861d083e08cc1b78059082a077c0f0861b0be60dec09085090bbe2b32028c0d1006e191c4aa80c90136181c02687a90f4e17ec2fc85f30bd60dfc1bd837706de0954126805100ae0164135814109221054105812b107204248a98283042e04841578c130ece2eb429686d51212162c654898f115904ae06880370c8e026c1bb837f04d60dec12a80c9029e0424095414f8bf217ec06880370c8e050420a8619013617ac248837706fe09ac1bd824d01920f8402687ab0f4e156c100870b193617ec2f5849106ee0dfc13587ad0f560a340a78ccd19a63354349871514bd053e2278bd517b2075c5e6414186ee0dfc13580d1006e0dec323825500ae01444aa80c9013618240a091531072458c09541418136322c068803706f60dfc32382550be6026c2f587a70f52181c0a087650b0e177c2ab83fd212203243d687ab1936325c6408ca30d2611240458b390dd642720a0c37f01a200dc1bd8647049a304c2f985eb0136162c1bb803701a2191c1bd837f04aa0ff430f826b12aa03241f08219009a17ec2fc81410212125c1ef80af0a5d05062f985eb0b160dbc1bb831d06fe09ac1bd88390b6a05040a78cbb095221bc630414f8f16426c273414190ee335a068c09b01a2322a095c5fb0bd60dfc1b784970ec5042600789cc81a300dc04d85fb0be617ac1bf837706de050430a861708d209ac0688007000220ac0a780a5092220e42ad820304fd03460a0861706ee0dfc1358c9b0bf6026c2f9861508d2184c026826308920a341ed8c9f0892185c1bb837f04d617ec04d85f30c2a11a484881db0bf6026c2f584970be6185423486670c2e0ddc1bf826b006e01343d587a90f4e0dbc41c8067044a1a0c0e6867121da09fc06880c7040226d405380a50e162b2c08486ef12ae04ac617428d8bf617ac248862d06c5098e0a08615190108962fd809b0be6185423486090f5a1ea40f38b3b217a098a0edc6670f5a1eac3d48a451486290435a868111f905060a08c9a833728843418a408283050434981da8283050430d861918b2066c65941db8282186c2fd809b0be61864234865310e2076a0cdc1410c3617ec04d85f30c3211a422487ab0f52066c37082bb0cce424401b82190c0e1e9c0e88813101e4284435889b044a1a4c340888f084e155c3a0876519d108960ed82570cf5066e0a086190c36194c26f84490bf6026c2f984690336076e01b837f06f6095404d87ad0bf617ac1b78a411072003c4e6849705060d8c2498a86833717ec04d85f30282186423484490cce42443408ac920b9050601b809b0bf617cc0a0861d2232077c0cd8ce319ca32cc22485610cce079c90f84ad0bc2471a0e6c7ab0f52) (ReplayFast.packedGroup 6 0x193a1d5c1c7038a0094009823300b50e9e00e81c3038a44321d2c7af0a110e8600b811c873b11141cc439b803e04721c9c1c3038a04721c8c4b305421a921c1c3e50c7a0dfe1df837ba1d222821bbc62b07b50dbe25e869e86c7150c1b0c5cf025d0d7e2be8440868b0d3c2e6816f03650c9e3818cc0864b151c39a42f986560ada179c5d105e50bd606d80d70ba60d5484b42f386ae1c143cc4299844618fc90a81fc8527064c146c01702350a162aa87368507185c0f542738afa136a131c5a30b52136a112c0a901460a9407f420b8bde0654101c4f703cf048c08e8305221100ce019918083c300cc86b41df80662ec20edc0330b75075e0198ee8839b00cc5c241a9806606a20a4c033029106260198bca830f00cc89f418580661e8a09ec033229d04be01985fe807f0e0c019c03f13ce00ca072c44508ea10fa060cb350d9500ce0198c9a8137126c347408b87321edc463404d85761b3a01bc6cf23262322019cca9018200cc3b8873d011619c40c382930d2600dc02687ad0f561ea464f8c970dba1b7c32484df05760f841cd8c81232e45d462740339952026c01f804d0f561e9c1bf837b06ee0dbc01991bd0e121c2c28582df01ca20ec6098c6721d6122c40c8c8481cb00cc8de8037009a1eb43d587a906fe0dbc09e827f01ca2a8423a8693025e477209ec033182646f2097c04d0f4e1eac384837f06f60ddc1b7827f18ce03943ff83c51909039641d8284818300dc01f8389009a18443d3837f06ee039434291bd22ea022c019818704d619c406040e5809a1eac3d3837f06f60ddc1b787090e16304c28582df18ce307c04d8ca9103232142ef81051925030621a8a5c813732a43d5804d0f4e039438585c30d521d0460989ef19360fd401f803707120134308837706fe09ac3d587a90136030415786df193d026e01f8431013503963568ca2813710e404d40d193060e5a047c2330429015e230817e80a3122c221403f983e075c3d687ab0f520dfc1bb8051011e00fc5bf867314ca09bc1358019025e014401f87ab0f520dfc1bb81d7011e1eb45bf867314ca09bc03380d0807f075c047805100ae0e1c01b804d0f5a1eac1bf83770cde19d452f826f0c2200fc83280d0807f1eac02887ad011e075c337837f06ee19d452f826f1916112401f85f906f644240c2813d01ca2e9209ec1bd00ae0e1c3d580510f5a023c0eb866f06fe0ddc33a8a5f04de09ac00c8c8b089a113c2238293007e1e7c09e81cd138217142f188050312003406888331315073602b83870f5601443d6808f03ae19bc1bf83770cea297c137803f12c106163d687ab0f52256c337895e811f17ec2f9808f08d211bc01f80e593d2034602885fb0bd60dfc1b784970309023e0eb8051011e1eb43d58b39030e0dfc1b786930d06325c9108a88811f014404785fb0be603442348057007e013407283db007e17ec2f5907c81cb015c2fd85f301a211a4028808f01ca0f1401f837f06de27a40c2c2831061039602b803f009a17ec2f5907d07bd034602881d70f5a1eac1bf8377167209ac0e6408f83ae1eb43d585fb0be60dfc1bb846f04e60342028c08f003e023c64580e5002e0142072c18503be015c2ef85f30bf214242fd84690f5203940ed810519b9076e35a86b71655039664080570bbe075c6458037009a1eb43d581db072a41741f080e50c92472a0edcc8b03ae196c8bd418583b6077c0c280371916075c32d804d0f5a1eac65186eb068a320464b86030c921edc53341df806e41a20c2cc8b10e2075a047c08f025d03262ca8748811f023c82c806d0bf617ac24b8bf503ae322c23f841a811f019c1bf836f050617ec2f5849700d2023c064841917ea067461c40c9991611fc5fa408f811e17ac1b781b3036e01b402b8387007e038a058c0eb00b9023e2f5836f036606dc036812f0bf617cc234808f0bd60dbc0d981b700da015c1c3803f19161ea400b90cf0162014441c8a44811f17ac1b781b3036e01b40648327011e04bc01b87ab0f520612064c5eb06de06cc0db806d006e1eac3d480c9025e023c0c2c6df02321b72058c057070e00fc1bf8377002e433c139408f8bd60dbc0d987a90f4e023c058816102c61da2058c5eb06de06dc0d9806d025e02c40eb8c8b0f5a0dfc1bb801d002e007c0288273130219c44ba40b1807e17ec2f981df08dd023e0588c8b03ae196c02b8037009a1eb43d58cf323ca1b040c285df19ea1c546748649011e0f848ed8cba830b02c40828ce0819317ac1b781b3036e01b402b8387007e0dfc1bd83770192060489040c98bd60dbc0d981b7015a01b40f085fb0be611bc2cf817d029602c402b8387007e322c1bf8377219e0614139880109d21ef447987790d821b0c06482030236004400f810100a224740f38a2b00ee190a101c057070e00fc85e40c98bf617cc23781d7191600dc3d689d300a2032451e41e18bd60dbc0d98057070e00fc2ed41df93d211a20edc1d701161a4c02b85fb0be6075c0c38469011e325a0ebc0b119de45c466d87770f521e9c2c0831b0ed1069e2ae909c830f0a4c333409b8f5a1ea404d8a3f14b619bc52b409b84ae1eb43d4904b0135050611181fa825f015c1c3803f001902c639c8057009a0e1c01b913a80cb003c8814057806e069c64b80b100ca015c2fd80370f5a01343d586490bf2)))) (q (q (ReplayFast.packedGroup 6 0x171c29949558afa0d7c1b1c363088521de30390e90f6e21da4a5c54d09b125262d0812e92771d2c16f90df03f922b600b8123031622b2496d109023524a60828df4924f04146f44921804e10141ee491d89c2246e0828df6922f041c0828de2922b149c26c490f9c0224260818de8920f0744362863e8cdb196c883466b8206381a01bc905006e19a61cc884f1096431444e866b03a500de3368669006d24163fe874b10f2227486286cf0cea074a481c65b184923e622484df09b6155c84f48f79c3623cc71048f58a221ef2408c66d0cd2074c42e889d102123ce32d844910f123be1f291da91db23ac33086591cc923ae735865b1cfd238e2ae866120ed23864d488df843e340a46dcbfd09b123660e281c3023d235e393845681a30f9c10f80d0919b118c09748c99bda040c70248c78832110a45dcdf502063832456ce09020637c2162ce451c8238ec71f84db0ee20b12442c06b110908b61b9832b065a08b2453ce450cb238fa116c06b0c12181c402843f045a029a442c57d06be118c3a04883a212442c2a483d690f7046c887812290ef0f0c072839890eb0b9c15a40338c4a00ca438c65b20991c6632b87188587197416143e98cbe0fa2329c34b0ca517fe31385fe90df195c8ad40c98cae0322430c65b15c517ae01585ea87e3186c1f845658c3a15921f9c3f707e5082e00b820a90bb1aac86648598d4e431a429c6a7152d077e00f81de8c770bf431d40b1801e02c235cc6210d71057e310815e9087186c3bb42518c32007c918424f84a20de412746f180de1bc20f2c01703c91d0e035874286bf198c1af449b804a126a253c617094d0ece30b83b290430d4441047b986aa1ee23d7c54d0f5d1bce03786f2894318ac25046478c46191a3c6c35d0f1918c61ae863083eb18ac0fa45bd875616f2142c30d05090c9e2a38326907f18748c342618b6609820dac78b056e0ad418782df10fe2dbc0da483d87da0e5a41dc4b501f920e619c88358b561e12419c387231d1fee33382b48f87120413c87c28b1f1ab43fd458d8b1e17942c648318a320f02415c895103520a62d28782904b395c23c8e62845b12d407f80fd001e003405480270459208e305860508b60ec4258843e90431d8440cc5cb0f352026447888d0d9d20160358440900709d406c469b8cba1a6a400c22121651ffe29384dc8ff71e2c37e47f989f2136a0a6c14d0382070c0bb8c368feb31d41cc46b98c261c94324415f8c261c9432541558fc61a2a0a9c6590d7105360a9815f0299054e0a681c10386054c0aa896882a7056c0a6c14d02a607040e1815912d905360e089ab038605344bd46d18da21cda3f9c71f1bc91fc618982b68fb718343ecc02322c51efe2e3852c8f7b0f94572416382c61eee2d381988f73174c0d947af860e1b4c39b47ad8a9e14221f4c47f04f20fa23d5c3dd09620f7a335c66b0d9d1ea622084af08851e9e00a83ae8f47168c237479f912e20323ccc3fd23d11e4626f81228f1b17643cc477785aa1b923b9c57f09b91d8e15b82fb05711d0e230843c893b179c2f483df093a0f623a0c6631d4d0fc61a581f107e22b521b1c4af04c613741b184da884b0e5421283be8e47195c447471f801e418a38dc62115b11c66828889522851c5e31183fb0c2a1932383c25f039d1bee32e90b28def0b5456a46f3838e0704378c02b0916035236dd0e5039d1b5639286de8d731dc435486b597f219f234bc6130e4a193a34ac25703a51a1626f811e8cff0bfc10a40c7896a031a333c30305f608522f1c3ed0e2a0e5c2f1863e81b70b4c06240d981b2001c06d4653862600fa323c405004e0f6a321c2b504e30ca415c426d84da0dcc138463b86f20dc417d826f03d118de030805b0a8a12fc0974633890242aa29ac65f226d14c629a85e70a6118c62ec81b6836b1a9c8ec41af836a06bc15c41b586aa0fbc0da85cd09b9166e230859a8c5b152c2a183dc8c1f18ac016858d0b16172429183de8bff1c4438585210e6d17ee2f285f1092d17e61328267007d17ce1ab85d10e0a1e722f5c2f507bd178e3db88a08bc301bc245843e8acb0e1c1e28565230e16a44ef44e789ce421c35245df8c5600b41bb83df0a8a107a1c8c2a10722139c1bb45dd8c4a19322e2c6290c21170e2a3872e8b7f12cc34f45bd8466004c01286170c4a41ec0f785170b7708541a982fb03c116e630e81ee8b6b1d0c459459f8f021e1c2f285a50f3a1db22cbc5a50f0916561ab879a83bb00040ee82128b1312dc89684728b0f084c30281ec8acf1e1437244a38c4a08d430b83070602128c0f740c7853e031c07e45658292173c4ef8543025d10662e384188ac312ec080455b8d2619ea2acc44b15920e6229fc7c7108e0e5a29cc7cf0fb114ae1f6839489d3137426d85430a650dde016837689cf12f435244ad802608cc25444ab8b5204ba149c2db052512a60f6833103dd129e11a862503da128e0008214894300b41ef449b8a2e08cc302821488e312bc24b446d88e217c4236449380262a6223ec5470e6d11de2ea879a88a70f9c1ca44518c5645e21bdc37b0c7d11362e485cf09b910e619c803e886b15f426e441b847e20ba20cc54503510fd623f842c87e7117c1fc812e87e30bf41e443ef86aa174c0db43e9885a1f6c05c43cd869e06da1e4c2a3065600fa1d9c2350c4a) (q (ReplayFast.packedGroup 6 0xd7e33582bb00d619a4482891b10ee11141af88a7111e42840e8821f1a1e34444e08d14923738c401b8e2e8cd301ac3038e2317c638844aa86691c4a1964447466b930619ac4bd49179a1e087c0e890a1131e223a335c9831236261c03582bb0c0e005c43b8445087e120c112818b122e19aa48dc06b120b182490148e18892343a464c0f7092d21de4708e268663028454180a884570cc413540d1830e08ac06848118316162a390c3070e6d0e4e32f8afe84572044035898f0c0a001c3338003071a187c115872109be136426d85c7057627ac44790a103a208641098215064e0d4c167839305de00fc29982a10a8a115a408c22b0e42137c26c8609002e003401288bb023a062c464822b0e42137c00b84d90c12003401288bb023a062c26d850b10ee263c40848bb860a202243bc57f0afa229c408c38d0c0643a41e083e719fa040c67d48098a9244223f9d17b10791c8639082bb070227ac01b8e3e8e4338dc035822b0c12181c00b800d004a1c846048e7b1a2225541f38e83072e19648bd4721845618240358721002e003401282bb0c0e00dc6018d0f12aa0f9c1cb87b7114e180a390c06b04560aec3038e2317c638844aa8e250d9b1dc432c8808845738ec48e822a8b3b0bbc108422b92360aec4c38037036b24a473740d1830e06d40688e370456263c26f84db0aae1364285860321d20f041c7909d1c71138e3b887508623074c33e82f79136203a115ce371c2a0e3430f8e4109be136c2bf84e309ca08ac17b865911750bde26d857d0afe0b16709828f820637ea115c2bb09b2136c2ab857f0afa18bc115850b0986223c3fe86032142209c87481d303a20f0c1e0828f043a0f8c45d825d17e62fbc1628e011c8a0c443b888410b821d32115c50b17ce2fac7178dff1c6619643b8888f0ffa180c850888d104e43a40e981d10d961d441e0825d04b20bdc18883e70455034671b81870b3a23dc15d8381045a034401b8e651a1e197c35dc03710f2223c22290a103a6095c35d80691c1a040c4c846bb801e02a46fa8103031638322cec1b5030e0aec70a87f31c82061c15d838d0c3e18bc0358607006e300c6028c0112aa37d44538879111e180c8509071111a21dc0e883970d9a1b3c28c850d0a2a08741f187210b3a1aea3f9c06b0c0e2fa47188e2f12aa27047194669a0e222341cc86cf088a1dc41af8e24836b260c0c381b511ee19a44b041b5830e0aec0da86690cd739bc01b8e708cd3041415d8df51bee24144088668836b01ac30486071c3a38647108107020a37f43f98cff07ce0e5c4bb87b708ea180c22186590b0638920c3c66b030e06d24efc0f70149061e26f838d1306136426d8097030e277a501c79d0ec927fe2fb8532919b117446649fd8912148c24e49f1a2c211424f7c34b13dd27b630289ec93df0d3422849ed8a3a18b426c49eb9c32388470d89e78cae11245ac49e3820638024f0c56321390d8622187a906c1277e2a485c7110a14ca4eace210f82386a4e8c34d042d27360128214939738e423c8e3680cb009403249c987ca11e44bb49c387ca14648dc49c18cb224124dec6570c0524b600b84f7032a048a0c3c61f002e061c28e8523005a181415b82b505ca0c9c496821313360ddc32383ff0416442c09781c30235266e1e2899b137924b611c823f027a24b20c3c02d0c0a136425087ab09ba13dc31685c9030e04bc0e2811a937b0f145a78456936b147420181f4935f0cac05349ad84ae464a4d5c26308d217dc25b84b9163526761ad879a93370a8422b49998b4a1dfa4bac9751c7526561f081f492eb00b430485db122d258673088f31cdd2566302870f0e1615242e8852c915b0c9c22b488585de0ad2335c1b5110a22b44c784df20a221a44408e010cd6180c3db8103220e37d2335c66b1bdd23666ff81031bcd221646c84df115a221403586090c0e005c26c8123001a148c28e819507a6258409748859c4e2214453888509be25d474187fd0c06234487484d91cb6130c03588d90c0e142c1e18475088610fc2b4857308ba04bc6fb851f12b20b842c7497589be136426f88d90c0643a4035860709b615a42b98975025e11744ca843e92eb147c4ba4995910a01ac303850b08ea173c24c83c30f5239642ab899c9307247471d41b5836a25ea1c0ce6711e639ea116c9831c5906d64c581b50cae197403586071806255473f41b58c0e21e42228381036a383c0818df6836b08b4035860710f2111421f8483100a15cc2b4855706be0e3430f8995180639fc4cc81b51cf926564ca8c0f133508b611688a7110b01ac30388850afa110c3d485d50931267e0868062845b21e4222822c933b265472f422d8c0e01ac1af8381056e0ad4116834b0639266e097851d09e213624ccc52700d6181c3028805087e0d7c2b48573090604bc39387090b2b1654387499591260c3c15b499387ce0e5a4c8cdf511e637ba4c7c65f1c71262e6f481051c75261e5a18e1c930723cc71749818b4216a422044278892109a4bfc22112f125f66fc81031c2125ee71c88f31c7d25e617081fd2146249246cc4df11b122b6456891b923639c2456c4df09c222b21b1c363088125d62998549012d25b61f283c092af13644ab84da92c3117421f495989be39cc00b895909b1257e1cb91b52111256e1f391b892b3048426d854912af) (ReplayFast.packedGroup 6 0x231c2e38b290a652dae08d81210b5a06625b4c6230c21091626c8b09003a036c1698121048a20225b2c5a10b9604ba5b0c21f21cd16e601085b896b73edc7d584551b712d5e26e852505e10d864c0836096a312cc8bf442f8b4610bc2c54b4b858e21d20f5c2d50c3607aa5a4c2ef0c521c42458c2b911620ada5a2c5310a5e15141ed4b4382e62d061aa82b893ab034c4ea80d6967f00a410746a589821a922ecc5d9036516ce2d9819896770ab407e4b3980020b5415a8b3387e20ada598c4d90002186459140c3814612d4061822486c7182c1b143618a860d82597c5a10a86171c0974b2d9d662cae0818f0a96472c8c8a04b2994fe1b8a593c44b08552c960c580a285f70bec18086de96470ed420c84da963b172c26e44aba2820ec42a184aa963711841d84b1984f23e5a586c25f03a52c2612380da960b03340bd4b038c36185c7fe4b0180e23be2537c06914dd2b3600c8acc818f18ac0634afd8cbe3fa2546c421151929761c48a5c875700941d5472b8c461caa047c629011d25563318954800b185c00246d58c261b5255fc613157d02c601180b091cb0054472476780e21d9a4bdc07112f52486311892095f7003c075802300bd2bd61c4802b22612bce0c5817295df0e1c8404aed85460ce41374aeb803a004469e4ae38442470a56fc4bd21512b7656e86130cd116ee30b85ba8cd318943344add8c4a191c4908405047e173c596864e939b189411f89cc818f00b40634ad7a21217bc0cc4ad3848e2abe00981ee800b001400485ba8de701bc245802b0de5031e3238405047e004406348b7871222da4e7c48b139d1dd62458774944f01bc5134aad955a2aba45ed143117a0efa557d053208e0efc55781fa8ecf198c3b3497b8cc625ea568c7130c9d2b360f781f1046217e2564c4b915912b2e3278ac985561a8a2ddc6250b752afe39286dc89c719642714abb8cba3f8a4bcc51312f12ae63c5874c956f1c0c3714ab5a15e3802063c213018e017a558c5d10f292abe10c9150895b19742564aad8d221a320a7c14f108d2aae86f90ae955308d40f64aa78cba3e9a552c65d1ff12a7e7f286611ff12a6632e8fee952f197c32e901e951b197c32e8f469517197432f8ee69513467c3714a5994b22a1e35886af20192a167af86af14b52a0e22a839485ef0bdc0e74a758ba21e6a2afc65b0abd1cae201872b0c911bce1ed86f307bd11de23b870892eb0aec4ba458f8e2629d2256c7fd11a2163a1d5c3ab0959231e39286e28de71bcc24588c70bc12a06392870894ef158c21548398dc620e436f4a6f919a04bc2b7843c895b12b48d482330a2e08540f7829b06a6199c01f45bba0f608d40f785bb03d929b633381e094cf0d443ce4a658b5e11ca530c6e50dba0c1c1924a5f87c20f6252ec6630c21296e7a786ad1ea129667fb86ad1ff128ae515861b0c2e405252bc65b20ed00ce0198d8094a7428453740cf88aa097c0674a51912e18f2527c279017129364338275209d291630286690c3d26de1f089b6948717a4234482b8cae20aa520c4490cb6280251fc12f039a13d426b4a3d891e121c0974a39844e2c82500c7b710d628041ca4a378cbe28d623f906c8ecf160c22046d78dae1d9a2dac2790b690c8e23f83228b6b195c2da4a3381d6028a2dac5b5228519a63348920944f1bcc5134a29888628a421f4a2b9f06184c7c34197832e047a23bc70f06ae11da514c42f06ee10642504a278bc2122c1bb88c709411a86350836f055a0aac02f4a258fae10aa510c3010e6d286e1a781b2912311ec448888a90571a4c4154a178bce06da50acf770c36400a504cf750c263de2502cf730c363fd24f5c25f232527562eb81b2938337643098dd69357368430c8d948db7088436d922a9307260c447499b9eea18747e640df88aa146a041c0df010526467d0825f1b69261e12981e8930741c428d497b8b06110a48bc3e7122d25d63b7831092c33cb432c8f2681bf037c02f492989de135a047c2ef011d028607580a0923b1dc442e491b8576074248bd1a108a5241e11389068cf70f9c1df40cf8c06414444787b711364284067839485ef0bdc33d49058a0210343d345418a82212247bc6571fe523861f3897690571a34415922a91bf0a7c01f48a78cae3f72067c0cf0cf521de177870e8b3f14441e1435986b206ca116c59f1da5061e1f290a120e2221c0e7851b0ce618f2068c5e50bde14b2019c18701a200cc11646bb888a21e2019c03312e906562e4918880670e34167861f005a18143048017001a01ac35d803305d60bbc15781948d770df42fa85fd0386071c1159112832b00b43048017001a01ac2ed86050cce181c01f8239042626ac2cf81e1053e3b4c0538195022e183c26d4033805a085415c823913de00ca335c50b094119a60168647047e20bc10a832713350e861f0850b03e908b6068822d030d0d7e32f874a845b0aec1c686050c3e19ac11684df09b6155c1af89d50cd2001c4c786bb08ea191c1ed83e10742223c850907103a20e5410f88e11a111aee4c7906d1c7119a6335822d09be136c2ab835f13aa0aec48283a1131e223c85088df03a10e8671787c11c590e060c5811c86bf136428e852309b6181c0358569120a22ec1af81c307410d7e03588cd025e120c21f422d85760d7c47b822d070200dc48b898f0d75))) (q (ReplayFast.packedGroup 6 0x244603b8b3086c701dc1b1490d80ee2d92485c077165d001603b8004919b01dc56645bb80ee16ea45ac07714dd22a603b8a2890bb01dc51f484b80ee28f2368c07712a9194e03b88cc8bf301dc2fc464580ee194a31bc0770c6d106603b841887e301dc1f8456580ee15921e4c07707910fce03b83f283c301dc0f041df80ee077a0edc07703b5075e03b81d6839b01dc0e641a980ee06a20a4c0770291062603b8188830b01dc0c2412f80ee04ba01fc077007d0fa62ab86070c0a3dd456c8f6d1eee28241f48f7d0c8a3dc432d86d11ee616043facef90e8b040c74f46d189c241d2322c3e90c8a3df2340ccc5056d0fa650486a91eee1dc42ab86811ee60fa47b781311ef63ddc32c87fd104e2ae21f4c6811ee628243548f751eee1964303860515b23db41f4860321d21edc1cc84df0e891a0630386051eea2b647b68a0909c21aa47bb87710732212442590f9113a138c454885c8c8b15f42c18baa87d33ddc50486590ee21aa444787fd114a209c33b86810e9904c629384dd0aae149c26c876709be04c42788374826300ac70a8e9f005a3d84302864507ae11d42418f710cbe09e41f4842d02624382322c0271a763a7c0168f6107c20fdc1ff8f6d1eea20f411188470f8e411c020812712b90dd603b85a10c0a04bc5b285c90e220dd41eb83010c8a1b423b3c0770c0a0f7c2e487ab09b227b44a446859d3e04147b945fd88b61a14001843e875301dc1d48685161e0df400385fc8d0b0fdc22d843f0762001c82045fd965e110a1d4c003075210fa2fac06d035a45222acc6010ab111ae32d88fc88b3196c215439b870a18642e2437d8c4643da1bac6270e110db630e88b480ef01dc1cd8bae838f196430141c5802a0e9a0e1c65715f90706160859e829b11e442f407d8d52138a03bc9a300ee2f5c5d7407b8026116203bc5f50bfa01dc23580170386071c1be9139134501e627e82d70dc901de60d807717a6053403b8c1b06ea244203bcc1b0206053403b8767186d01de0e381c312a601dc03c8bc9177101e603b814d06fa0dd40e381c3014e2e9460d407798360df403c807b024a01da03dc44b08aa333a03cc07b00f101de0e181c51266071c0e2894d00ee242a03dc1c70382070c03d896b00ee244a03dc1c70382070c03e807b121905360a681c703862f245e2414d97d20db45f48ca71912198463f844b038607140a685570856219483887f517b22504157868507311fd65f48c8918fe112c03a8bf10fea00445f280e1174105360e081c3038a05340ba8003136225025f4cc1b13462f5c0828c8e97cf00441d3499784be054a4b2c47501b124460828cae80f3071c0e081c3132e259403c891097cb306c0e381c1038a244c092890a97b7466443247f58386071463f8ca7178a3224330844b0856219483887f493472f6c60d49538206306a4a0cc1b038207144a089a3024a254a4a0cc1b03820714098812712812f8e00888fe97bf137c83a4bdb820630da5ebc1c103862f5a5ecc1c1038601b40b94bd78afe01c40ba4bd590262c1a45ec6571179233e32d88ce97a7040c61d480388ea200a5e8c65b152d2f3e13c869a979b087c0e84bcba1b607fa42bc85711a22492554c61715512f261be80a68737070c0e284fb07352f1e1d484da9783189456c4bbf87f623725dec6a7213d17b62c28174842308d4312821086eb0c6c2c0814c86db17b41ba85f506da0c742c5814c976b11ec1df4bb389020f0a5d8c2d705692e960828bd0874f0e245d2437d874e0dd41be826a975f323c0828c1a975b197c83a4bab9ee62ea60838ef88a031404282812e95a7185c5694ba5804644c25d1c35106392e6e16382b4887300842dc81f1045e10e25ccc5cf0a5d29fe2a68a7e8413082415a4b978a0e18643714b958c521c3a5c9c2d50c361b8a5c8c3e523712d062259074869f0d3c5a0427185de09c4442459d8c5216725bec4dd09b6150c2e785328f0f18a41778b888f031e043c3856b16f92e3e000820703d12e3603780dc88fb2e2c44287af05aa11f426c4b8b8e6a0c944a5468f89021a3a5c4c215053a085a5c3c23704f620ba5c2c7810b2e31a43c24b7f865e0c723cec79d063e2e3a5bbc30505692cee2a4854f09b12cce81e8b490a8e1c82062c23501892b56154810092e738b423c8e2a88b3185c22c49718a8616ac097496f80d201ac2c54969871246b24b3c70505e1251e56a878691bf0d4c46f494586960bc24a1c61d03d924f601181809053455c8c646c389822cea086c10d18311b0616a8b3286ab0a8c8c24327854a0aa40f4410d821a041464642f388561f5c040416d8c560eaa086c93700220e2c0b682b70fe227dc5bb80af09ba136c5db8c9d064e1e0c086816b20c20fba086c1bb03720bcc086896712e21b0c4b742f3837a06e4893893c82db0e2c0de81b9059e0b5c1578c9d127215dc2c08829194a05b41798117021613644a18947064e1b044a242f3837a06ec0dc893112d225c4088873f09b20bcc4b9416d80220d540b6800d004606da49cc2af09ba136c08b817702f201b41f74937986a24d60818c1890130bfc404473d837a06ec49a89370e7a24e25bdc2ff22112dde00881bb037e06e40b8816902de003408d80431219132e265874896eb0b9c16482b482771f2c3db8041072e04ec26f812096db184c27e84db09b2) (q (ReplayFast.packedGroup 6 0x1ac303843e8f9b2e546468b9f18ce185430e8c95189a089c3e68c6f8a1613aa633cb95191a319c5e184fb003631ae5ca81b11919319e5cf81bd037606fc63383e1007a1f243e98081088a318c4e94c6798c6007c8a04c63972a13ec6464c61837e06e462fc0b7220a0f0a57ec66115f91f360de81bf15461f3401d4c5d8f8a00ea619c0270f3230cc1ed446b889e11aa62dc38712d2458c6438bef037606fc22580810f9e2194613453f87ce14fc01e4c578b5a14225cac10518310cb6169912f001a0ad430483c884cb353432d8d52827b31645cd82d3056e0ad443d834b07920cb409e86050f0e07a410982652295256616b8884838f1aa40e34285850a25625c7c5c70b1529fe2fc8b8e8e5f29fc39743478cb60d1a45ec48111792d9e1778b9490ef0f94844479780ce2d9a3c3c2f1045e00fa3afc36b05d6094a3aac35b20621ab4817435b8d621abc81b420d9f9608160828ec083c7078c1068605040a4532106c1e306b62e6c106879b14ea1e5c2f382ef10ee129c83c8736841b1d541068a188eab44bc1ad8c5703c61d7c3aa829d0f0e085460f801d03d1316616988848673040c763431f820a3a2a0f1c35b17360a6c01f83390bf227740f081e305620bbc100831f0f2e12a4303876a98af0c5401f827f17370b945cd47e58cbe1f941fa4089847e02221fac65f07e90146037805098ab001c0019141075e181421983da98a72dd401288850c520bbc3c382b90652085a628c001189f189c2938c4b89ba1364624c3df0f5617242d0862d025d1de635691f88b670cb40b485b2834306843bc4c478b9212bc0974c459a563c7c1f58f24988315443994c3f8b9e12aa61dc615002a248457c85b70c8e150c2d485cf12aa04ba4d1c3fb0c46185429383dd07ae00045df89a309b930e639288c70b561b7a002c617000a44725b4c38716d12f1603586d087930d2c0f881ef05fa0f22540c62115010226312882f004a0e14207801502fe017c25d88ff017602245e24c3795ce2c3c1fd8c338b9e305a617c4db09b215a428f812e985b174c3b9464186021c043204c2b8c321b8c3728385003e094409082b702460c3419785b316ca455a320c64113c9114e22a845298531a9c38a91be984f11fc32f844b0851307e1578ed293c319844f045918c56164260dd0e9137924be23c892e9477112c51d4c17803e0ec48a084af0a0130560fa83e1008115961bb81f5095e1592609c3e71a652a6e54d83e521192a6e54d8f3c982329cc8da8452981f115443c4c0d8afa43f2605d19103a13026225865f1845301e26e84d90aae137c52b4c0582ea0f340bc4c0380d2005c0c588e715de0f340ba4bfd97fa180a600c47b13191e7e1f6822703a21e7c31f4bff88fe1a6a5fed0e90f6e0f045fdc50b224a0e5a5efc4d90aae2f7a373c65b0892260a1a3c449068d1b1623c8449125d039687487b7077e03941ca429992ba0a6440f86c50dcd2fe628d839507da3582061c00101850d862bf836109b92fde895892497eb2cd442c4bf38ada2eda5f8d05315e1245627d89148ecf1d9c26e4bed89f62eea5f5cee50a4e3b724c4c3e51312146a199c33302392fa61f58b4686c3181c2bf807106c1030e0c580c297cb09e436d46d78c0e0abc36b4b9d8002001c3a1846108ea11041df860717392f6626c856902911d8e26e836186c2136a2ecc44f02a50d7615b876303c103fe1ae85d8808f12fc02380fe97af0c643b6835705712f4e2fb854703ea12625e4c0270b6e0ff48204bc5853e03f25dcc43b087a181c00183b4861718545df90b70e2e00041858adb15cd2ebe1a583c891130ad41a582b680ef01dc83c45c189fa136224fc5c1093e22225d2c40b11b92e864f78ef897070c342aa910896cb012c8854b398b5212dc09749af865a26ba598cf6f1fba097c6df4b2f9fb61a4c7ee4b238a4a13724e8c2791c890ca6194834d007d08260f881ef056208244e883c8834f1ac40d34afd8d62157483649438cbe097c227869305ed24ce010802d0c56084c2c885b912860d4c4994af782462b8645d811c959b13b40974a978c0e182c5704a858d5e0b04844491189f22442537c4b515a929b6258812e94b714a41ef4a3f89aa1b9251ec3ff025d28a62a58b8293df36a412f8f26938f3fa42258fce937f007c27d81b0936316048bb893913ed12762e4849c935318ac25087ab0b9204ba4d1c5c90b4213b4425812f03122bda4b8c5cd0ba613724b5c65d02a1055634981550e9108ee11b823b007d255625784070761065626c819509b9254e27c81b0929b1014013805e87e300741f84941950a1ac452d46cf9df23c9c78e84491351138e4df8a970cb63fba1f4cf1f020e3f621ddc6630de506c64a084d882b30ae415a89ef065200fa098c68502623dbc7ba8f770c0e181456c8f6d07d211247b8844508aa36cc035843f08ea155c504857d1efa19643b886a9038e223c3fe90e9111a209c271830f056e0aec36784df071e0eec26c41319eea3ddc303860515b23db41f484491ee2111422a8db300d610fc2e485570c26282437986c11ee615a42be857f02621dfc7be8ef91ef61e543b888930f1606c40ac89c68d83041474f407780ee1b024a4c0771671250603b8b22926701dc53648df80ee237a255c0770955140603b8500887301dc21c491380ee25c21b0c07706c1) (ReplayFast.packedGroup 6 0xd6e355835a9873184c61c416d802605b21f8c2dd07e12f462108bd0972f0b5c5cb4b1b80362c6a217c5c9085d0eae00983aa918f184c463408f804a023a5d7c2fd175d2f0e1978bc2988f168c6234b398a962ce220dc625083500f601e8c8280ff01fc63e44ad8d5a12b2649c7250c261b7419a88c6991f1c3c2e8870a986309b41518c3087230e4461a40e3870a038a501cbd7140532361d38389001a0174035919c822b188c08a490b973e242a068c7110e1603445cf85d30a8e04ba645c25f160d2b2e56586489913097c71f40fb81f6017231bc4b3092d14862a284bf025d03f6290812e81f704bc2a480fd01f60aa431b46ff8dfe14ca643c1051bb532161b9827e99033c7c2878f2298ff073426e4a678ba2299a0f0c34d03c1283e2d185c7025d23ee2e484908b3309e447d41a18b320682422c48110891ae655f8a0f0d7131ee313852707ad2d1e5a3812a98f31f1c2bb812e8ab7195c2ad4af7910a0bbc31489548f5f0ad426e84d915ee1c4431087ae98ef171c29985ef0b1506360c6831302e52b8657084d885970b2c168803e8fdb003c577409785ae0adc2e084fd015e047c04b87ed0b4e462a63ac6630afa10ea55cc6ad157131ce2448483025e15346174c71889e21ba635c3e10191319632b87230d2643ca631c11100c5318623f8de698bf00fc2fc824103d121d6165887498bb0b748534ba58a9a2e9262dc84f218a211c8238c4d83fa30fe90881d0986f0f945904c35805a18ac10947438af21d0a60bc18b22711cae2bf8071087a122424184db09ba30142a185ad025d0c2e31183fb0c2a192439587270a9a0c2a4a9c48123da09e440d88950d190fce2448483003e140460b83f3076904561fd811489970efc4bb905309950d6606a835901ad1e46001817d8c32254a042c7cf20e202141cc817d0f2129e612f8a788d4b179c2f791cc855b0ab43524c198a8e14ca5fdc83121d204aa186c555061a1cd25f7c21f044235425e3c2791bd1024e027809297871d6c2cb4b9f8bd217dc2964b9997e2219a5cac45b025d1dce3b9912e96e308846054b358a9a1ebc8cf82b495ef0ae4410870c9587000400185c90b9a037252dc7250c0e182c35c864f0556092a51fc6b1111d289615a89558cce0ae249bc361137d24d603885730bd21794239843c8bfb120c2fe4931a0f2467c5c9486387ca20c2429c70f0e160d4453a46679712085c3338328903b18544df480f859e2a3a146c18b05191fbe22a825f14620e623f6c4d502d2047a3e9c37915b6182c3038a970556193a3e8c06f0da11f263548d548f8f137426d87c58a4613cc097478d8d4e2cd44294783803e18743b9c2d307930f2415a473d8eb628fa34cc2ef22ed14fe5c186e2836313e400d86190361111e3ce8764884b181437143bd8c4e296a179c4b1097e03520dfc9bd0902218a0dec65b0d32111c33b41bb8d4e35520dcc1031a3506a61f2816b97f625b20b2c6930d1104e6242843e822b18541ee83db12aa185461f408187ba2e641ed407f80fe2e542758c8c80ff06f40df8081173e045403f8c5d0fd901fe01e8c83172a323460c8081126e01fc63e85271942142c1c581bd037204e41708ac318ca007c27d802d22ae2bda08ac081173e01fc63e803d19060454626821f044e319464a802d0233185461b4115843202045cf807f18fa00f46418b95191a148c30e8021126631941118c9507f61c5c41f810f897212aa05bc61909f20eb45e3914080ff01fc5cf8081807a320c013810d172a323460c838b037a06ec0dc8103186a004415c82b5001a05ac0b291a71262044426d407f807a320c5ca8c8d1832149c650850b037a06fc0dc8103186a01fc0168c6505c204e43f687ef0f8a207401d895d0432087c64a80db189901fe5ca8c8d1362329401e8c83071606f40dd81b90bb62f0c0d48c5b176e02bc26d810f022a046449887f10f1a1e0c39e403d85e6321c5ca8c8d037e06e403f803d17de24d405b8c61186a4364285911b10ce32943308b70807b00f45cf808117862e54646838b0e3d01fe1798479190d00f61798c8700fe31f45ca8c8d037a06fc1f3803d0f921f1c3e28869108e214423c83e7084a0ef4216850b0aae447c1cb42f381022f0c0358b95191a0e2c60c82f3173e14fc0818c350afe062c47381750e3e174c1e6453f98322e5464681030ee630d2179cc1900fe31f45ca8c8d037a06fc1f3803d0f8a214408183c1186a142c3b94081926e02045f7807f18fa06f40df82f309be1f4429f8b9e8fa32e5464687cd871614e6011801122c50bce5ca8c8d00fe31f45dd8ca509b606a65ca8c8d037606fc2ab857f190e112c33082f2810324dc03f8c7d0102321c5ca8c8d037e06e42bf84dd0a16120462f4081837606fc0dc844b08f6020429c80b680ff318c3e68015021a31c45e18a2517de01fc1da8445228210341f08b95191a06ec0df80810fa2414c1e083bf0a1611ec26b8c870ae606a203fc1bb037e187464c8c4d04be01fc3e9880f241e074a512cc711786318c3e68015172a32340dd81bf18d6187426d83a7193231342ab8c8704be113c32d8a2500fd31ae3e68c63002a31aa638c7cd002a2e54646838b18e2418c5f74c718f9a318c00a810d172a323426d84d9057206c42ab850b061e186464e8c99112632945e28c870cb62242633d0c108c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117e22f8b949bc3149c533413980de04e26efc275083537765bc812e9bb717842d180509bb311140d34dd7866a307a5cccb990a6933464368cd097bf149c5ef87fe9bab26f424091f69ba718c406849a98c5613644d484dc8807188c3d5840307b9373e31487ff0a4e26a426c436380e215fc1b14daf820a346a6d6c1051d9136860828eda9107048c441811c9b37041474d454188aa15026cbc25f1b8536567fc87711fe915062a083949b1b136c652c573194933360818f4a998b0b8457490a30df932be09784730b8e10ea643c105020e3a3260dcc9d1d8d2fd60828f2297b30414766463d844618f2441c30511052a3e6c28c891c29100e201812e948b08bc118803e9437040c77643a198520e840ab4975918e25d455f49c1889219f24aac00712a91b5e303831905720adc1ab86d7198926ae287888a8137197c04d49818d4e1d524abc607089a12444ab8bd909b5255e4c0854b025d24964b88a1a91bf08843568c4c919713f4674489f860632ba3b3c6590fed08de11087f684031e1c0f440bb9b8e18140128b7b05be0bac17780bb083633341008dbd1b96371430c8dc9046e1dc432c88cb0d4e0aec5fa4237901e3732100c605004a02ec109823716f60bac666841b1b3a0bbc1c6861f05960adc547830f05be1d9c6e640bb804a2dec17280bb056e18141008b870c8a0bac65b889f004a2dec16f82ef0176232e15b830f0ecf372c6c984ad0ece21fa100c0bb004a2dec10089f711951d9e2ab850b0a261d9a100c2ef05be0802465cda90206364a3b3c4dd1b85080613a8dcb1b0a373434d84ad08ea120428584a11b7d02ee30480bb17c50556356878b02a902ee0128b7b055e080413a8d9d05de0b941758607000602ec088814705ae0b3c46f803f00be09ec1f0822d148a255c5bd82ef0ece187c31788cb124a36546cb8da312be366a492cc871b8e24940828dce924b1a9c60d88309197371c4e08da11b1a37823b3cb7b05de0b7c6e3838d0c2a1d9c49288cb135637646c6cd8d0eaa374c28981be8ecf1d9c6ef48cb9b8e24944658d97117a3602492cdd5117a363a465c7151196249428985191b9d232e6e388cb110e1a4c31c4a45a45e29126cfc9dd056d04f600e813c9b3b18148d482d3225e277424949a9805a26a242bc2e10a32215c4b64cffa18a437c67f4d33908e213c82390c519fd34460828d9299ff088461fcc3f1389178e44390a107da089c48385e285330fb414c879e896b181401384b4913f36940818dae8c7f1c5444f863e896b10041ed84b524593136447874b2142437c6264cfd8d5a19843a54acf85e22ddc17e8ace959b15cc2b48acd09b1065e16784f7032d33d617084ac934f30cc4d38aa292bf13844af437b844e0fac1bd8aa2808304a40204bf789aa20845a4489f9142227c3db88d117ee0e5a679d04724011c0e381885a99e30b2401f4cef80221f62676c01311fd315e090811b0c5a315a675c4df237133a626d8613056e2f0c3704ce784421c0c62d81a990b606a2672cdad0206367a14fc22105c2302a0d1c2cb196d02ee003800300c2016c05d829f034528c632d905d089228c2671c4dd0ed3188440c436786ce0c543ce876899c31e0419a8a8e96870b5c5a1411380060c6c4fb8583022605e23b3cb7b05de377416f8d9d0ece374466fc51909591d9e5bd82ef1bba0b7c6ce84ad0a16144c3b38dd699bb0b3c3f84cdb88f622ba66cc0710da1335e5b987f90a16155c4484829800e000c30482d302420adc414811a8fb318243ec4939857224e415b4cd58afa1ffa669c5270ecd2e2e0078b3c8e07437c8628c4c8ccf00a433346e189b20ad437083010e062e2a668c84f0cd9333e00d8465075d2dee3028a2486771524507409981320cea48fc04316f50c0e17e83030569092e17e824a85330aec48f82988e53181c305823d0e521c3c647864f0a5b1514296439d89be0e72654c36b1951333611d882e96ef0bfc5bb4ccb8186176a579c06915e52cf61c48b3c99933e1430b9012998f424c06c8001143605840514cc38c0e3a9a65ec605193132ee38a86a723a11fee0168b890ff6056265cc481073d32de54782b5196b0b9401f4cb388f20e7a658c9810a9612340974caf849200fa656c66301d132ae1fc851d07b932a615489d48cff17bc2a480b1027d0c26184867e82ab195c0aa45bf88ce0eba1b7c36f0b7e0f6a38cc47f0e31329e13c87189593193c564864896332c6471a4ae195c2048a652c569025d328e389845690331c94540870f06ae20622a6c6df0dca15348cf4ca18e2a41544924c9f804e353a09dc22307da04ea191c279064532760818f229937189c64cc02d110a25561778954992f087c6054c958b4605742c5424b853a080412549a98b4218b44d443c987920ada5d7c01d0c2e0b4c89780db056a2ebc0f8415f8e4a184c310815f0c9e12f420b4c83803e13ec46e4c7d85b20a52403c3e5100e44ac1e04c33844e0742594c50316512f4e32f907e89970f9426547e58aa22f4a3c3c2fd0f0d030e03480c28f4311fc3f241a78cc2069a24fc7a1093d17d62f485f496670bbc59944398c3a10e2196c01d06592ae632e8ab898570ff4619475f86d21d7a5a1c5071855109e32d8426935300b44d44b03862e2d0a23ecb9b08f928265818a088d4b1a946234093896e024a60bc017182d) (q (ReplayFast.packedGroup 6 0x2ad626c8a0b8aae142c5e948af99663a2a37acdff03ad170e8188b72806f00dc78e44d399663a3201bcf2b156a00dc50f438f8cc2143c0958873071d00de01b8ab50b863c8445786f4871f2a14269838f034d22be78f87b388f222ba37acf211e8a130c4a08a8d0a1e2bfa2e1d09f006e2ad426189411e422f342e18d9a8ddf428c1ed45c38cc241a479242b185760ac418787b30dde1bd450985c31415429e2258a00979b3c846cd84c312822f32851c47515f92f363308a3f21422bf423a86471a562f34647509f96c62ad655a8f2a9eaf42047ab509ba1f2230a833c4db18ef31dc26c4f499e923d441108cfd21be419a84cc449211d425e4e28d30a1273cec3a49053212332cc748508d8e92411c833d06b1d21316e8358e8a956b3c8401b90671e163c8c77c8f2d19fa437c35682df151a0e2c74588d520d636a455a821f0e3e34aa611c6a70d5a3d724cec71f1c0100de78e831f006d0a6615d8b70806f3cac01b899d1df2316c14c48d58896308a14cc2991df118fe3538f2885333c2c16f82991e463c947948f1f04420f9431f42999e4a3ca481d82210e2a228c46a82991942009c69550698442313281dccff1e49316e7908f0b18b642347928f2320d20aec6748d33207542367a586d705e20bfc04b4c5b98b60e1c308906905760adc3acc7590a99267618f899ca113041474c4a41800e2902843c1051d1d42160828e94933b3cac78e8f21006e267479190839e4e3c7c840c4490a6a2e64432850b20e2407e81d84d8933b0b7c7908f0b133a3c9c79181db1e8e0f7466890df15690f76015901f07b941fe32d8f26a0fb143c3578392a0ef197c43c4c5b9e4e3c9478f84490a37088462d851aa0cf3c845d89066984b196c61250699e4a0a7c74540379e422ec483480371e6e3d6c27086ab11e63d5a01bd06917623c743578ef9056a0aec7938f2909c200da834cf2b176241dc790499d9e4e3ca432d86a70c0641a44ce5077a0ce3c72834c449004e2802833c65f1e463c9c7948c258d4e30924cecd2b1df23c2c4ce8c8f843e1fda5cfc2bb192d267678582e11d1517fe5bd861088a311440f185fe8e1f0fac54245658aca20fa296c7250c520bbc5b38c8f173e14b456544ab8c521c2c3878c8f133a085c5cf852d0955418e89481a2a0c30adc15a854d061e1dbc3a7466b986a164413a82df0d3612b423a866aa0bf005c577505985960ada14bc219186a164413a82df052d1e0e3c1912ea0ab087c3a587f7218a0b7c9078c32a09f008403b480b9016322a090c01f172e0b5c2838120918f231c41a86d4a09b0f9c4af504b843e1d244479047214241160fe8bcda4222f3265ac6170305277611a82d500ee25240f582b70032277483d4773803a1dca4a2c4dd057220843d748e9908e0aec474458f856a251415b44a785d632d224dc01300ed0dee1bd858f134d083e11980250936078410742118422078425350438b4e162a820c61d137d40f61e1868703fd2db616b801116d940e616f8bb0a06f18144df50318a4e148c28e861909f238646ff812e817b02f424b502f84f240a2816c01d00ed40a641e887d0281407e70e83daa02b0ffc34e84568ebf0b5430d90790a9a1d7c3c3832f056d2b3e15a82b706962b3a5b4c61316d140461f68d8c9f57143c0ab4f5f84f222f27a3c56b18d13bb61f283468a831a4c5d0854090c311fc43046fb84f21bea774c557146d31d62248bde98ab0ff462a91e6881b103463a4edd8c221d742fe4bf796c63bfa532c4dd17ee13622d8c619137d110622087a914c902362d8808d03313b4e01f823905e12096412848108fe4042090cb8302413a9e23c83489c3b14744254c858baa1e525bcd0dd03f928861f590d5028126661f0883e88031004097477f8efe26645bc45fd8e12288438845b787ee120c2fe8e1d0b6d30be617857309b52f261a68c85063920d6197883492af186427c8b7302920eb2441c01f110502a600d80a8910713ac27d8149075d16de30383b0876b0ebc1da84b112ad0fe65e485b709120fe21e5c01f09f613ac1d783fd07950fe600f8483078a14041d743cb803e0fe427d8523075e0fdc1e283cb0f8e04bc2d388829cfb38e413c8f9a9c3b0004001843f0c160f6a63fcf9d04f238ea395c0710afe1cac21e45e18bc2122c2b3860b1c4131ce2b48b788b6f16dc30287988f8b13cc3e28c7f18f206541eb43f989da0fe41d683af000227b22b3cc730bc1109619a873506e20c1c2b34335884a0cd436e4e09869e06ca07fc0ff01b136363498e0898e7182c4e74335866a1e125dcc62718e611da5d2cae71bc600045d24a2d802a28b2255c001095510ee28e852308be363421d86071771363628e84830f8a36325dcc5230a3a117c21d860b17720fdc70e8b109773148c28e845f0f8a32945dc443b8bfa329421d4e6580362cf2730c3ff00de32940978e5b84c610f2718c01916791cae245872a9c4301bc01583590a420f6a33fc0150a8a150c33f4e1d80020ec270cc61914c216943fc45bf803613cc2df4e098282381e90a863c9bff0fdc8a083ad000237fa702c3f7004e2c4c3d386051bff12bc5884b819d4e299c5c04c8d804e005464640fd8a5203f26f6d02d0d2640a26f1c62307f618545654c75881204ba536c45f09e631d453683b0816f0fec05b4b9586b204048a3836b21dd) (ReplayFast.packedGroup 6 0xdc0168f331e422a344d48a250a160b7c0ab860f1e691b3e10a815913123c84546906709be1b3c4e186ad11e623bc79f498982b2085401b802d1e422a3451289a905be142c4c48157095a3d74307c8cb0c1d134e2698f2e8d9f3d5433086ce93873a6c4e18f448d9f0e2c7498f3d1eaa14648dc86ad02562a6c46a90e91b56222c36749898a1612b47aa4215842a3caa472c2e5135244a4407803f01e614a62b58bb6842b056410a42f58a32262210acf21006e08542948f1c842b00b451282df1352142c10a82f511970b5c4654215a0fe085217ac38b0c2213f485540f38a461474097802d1c3a09ec07982f4842b3c940ab8f2882b33c844728159042a3d3c4a08f510cc2424a10ac15911ca3c8410a8f371e5e3ce433086ad0e92414c26948e985be289210ac15911ca00dc79082151eae3d0a10acf21151a3cb43568f1f02561d2487487e3042922be1f38bfa847b43a4457421588f227cc33d8275083634aa0acc8e5006e23a47a88f4f1d222b74697815905be085410c8779095a1f2c2858129182908563358f4e82b300b410a8b89047a0562474c8e91e55238e01688e291d300dc472802d1352289428582df11d1263628589a88c1f02bc03c85a50c1d23a62568f2c91cb23947958f1d1e4214a678f8f271d16112429448e5806e3c8401688e511d23d3c7988f4d0d4e3d2c32d8a6891d33cac78e802d11d12436769803f202a04ba474c65f070e3ca479386a70c06235452080b31b5123967918037034726d430991291352076c7a3852306ee04bc25985dd0472068a471c9a9144a142c444c2df09591c1609783ff07b914a628c8b98856311e44c6424d89f62ad487e4121877e25dc42a84df10d232fa01bcf0b121a3c8401b88e9006e0ac4090890d11c60934790430b8c32141c16b81f711122dfc372424d9e4a0e1430c86110caa3be453e9084817b186428382d720ad00de1588121121a3c841fe802707b611d457e8d9b0242009c15883fd07b611d461580370f32238c4868f21017a18641fe8b75049a0aa4472865f0616186483688fd0aae11143d385050222330c38282b4817b00541c28027001a14a491784b50179048648682b11e422d8c0908d2b20fe0c2c82547ab803e13ec87e84d915c21494821479192221e4451645cb8b86149c3ff84d909da172c8c441cd8a4e32ac3d581cd0ffd243677c890d1461172e2e585fc95b30fac1bf4aad8d52412a518c8e3056228c41c28f210cbe3c9c7928a7d84421a4c4a18da91e3e1c7c4a98e009463238c7908f271e4a088478f8c4506fd267616f8b9e86ff11e41bf8b20921b00dc15888e31df231dc7918f210a4e1ffc3cc894509b2155c16f84ed0bfa172c486918907ee1d8463d865f056e11d415d842d192e219c823909691c70c7c471497588f20702474cf1f1d1614447948f1f1e4e1aac5af89bc91c73a34158487390a60ae241bc2df138920b627088e29033180c3db8873105a41b41dc91ea8e5f34cc4dc4703a14242c2171c22105c51b3e38f8e0a8c9f149c40c87fe883f149c26e84d9032a46246248c7b22be17a4013841e8b1b088479386cf11d24172185c6ab06150d7e11090b124221fda1a0d03b06bd0ac618f82b08617041474b42e387ca11e438183be85633c8c79082b11e4200dc83f8f2718ea3c7215fc64f097a1a8a15ec4490cb625d426f8a3123361dbc15d86d48307184c1c5818309fa02bc3ab8abe8563420c78e42898fc62ab201bc0371e1508a650f8f10806f2674158803715a22fc20a0c6a90e9643143a49047028230cc6478b0706820afc15e8289106e08a408282e2856326741858ef9006e3c8456c8735056216343978cfd21be41ac3d98e8e8e5f088453e458d9eba3d147aa850f16510ac677c8ad91e4200dc4ce830b098616341588735003e31f467e855d218a1cbc509c3fd004e1bba397c24f1a6a34c438a822103a2284c15d872e98fb34e47ae8f550f32142c594c97f1d350ac677c8ad9006e267418587350062093c10f84c30b1a1abc7908d9b0cc233f42ae8c8f218a0b7c15881d08e6b186400f850702422e5c16b8b2918fa1cd263bc6191856048262dcdd902fd2e9e222817e941f0944207812093db0f2c27d8c2b0f32009c70289ed0a46283c6ee430b9df200dc4ce830b1e423d24568c2630e2f13ec63b90fc84c70f2c27d90fd04c61364291858a885f0864568430b9e420c2c33086ad085e2074849442f86161ab4790866118762074697821f211902de1fd8615122213e405b8b0f085e0eb2185c615137e3d4201ac717006a0c2c5d34b8f89f22dcc3fc8e19171d26764ce8f2a85330b7c14c499da13e3be401b8f2118b61abc1c2907f1e4a32843a4874b0442414c82390c520d642b474a87071e3e36a44d5899c9943428c357907f1e523c943a48221112e1ec461483e1215a009c1ed8ca108ea0b7c47e82b5088a0aec3d384df0f19428e35784c30c3203a432a874920a642b461590a2a15b1abc85b4c5ba13e3be479090ad0c7e41fc79287490442411c62d50b7a0fe40c285ac2e115c542b684f803701d2186479184f92157136c26c875714c1427e01b8ad9103a2fc68448f4e95b300dc77c8f211d1a130c357909f15b219545f850a399022bc478f4bf18e9232045f88f1ea13f1abc61d8ad90caa40c68258d2a9d1b20747914bcd89b6))) (q (ReplayFast.packedGroup 6 0x16d616f90ae88b309e432f8ac488231a9c7fb4321889e116217dc2fb05e10c56613865f0f69068619081a082270c54208811316021b42205c1031d510c56208874482f718542058b1a822716d4208817b062a044c77f45b5882205ec18a85b51dfd174638f8d4e8823104408984110fa20c540bd8f22882310445e2831502f616d479144118b6a10422c1c62312751046208831502f63c8c2be84db09f63c72208c5b50b060c540bd8f230afa0edc33184dd09b61d8c5eb89290a16137c2a18003000e34ac5c8880f015e2edc792889f0e82174437f812f08221b0a2c1c31502f63c8c78f8e0104f224ec3118f2513de1b6a209c1130b6905ee0bd84130227160c4bd806f0712044c18d8b0522c51db64fb899d22ed17560828ec282f7198c209897b0b0601c40bd45b592f601c42c1866302f70c6c0bd85d50ed905ee8bb831b14f605ea209c315063d03961f380e4875312042da4147803e18541d48bbe8163104c0a380b0862b041c18a8103178a3b1a546c22118d50c5618a81070fa20ce253ec813103e411251cc481194d0c5618a8107020630347634a3184421c1a18ac315143f040c76044478cc615f43fc8446942717443a049a59b1211547374929886a09cc28584df12b522c628584df1721217621a82730206142c26f8b911d910c5618a8107067215f448484dd04e6040c7658d930a16137c22a8481013d111e6708bd7088d1b0e02f86c308ad0c56083831487530fcc1d448238d5640223c0c0171679166e1f090d08913195c0674189891218142cd801b08c219440c48804891301ac302859b218219444118cb0862b0c5419c42f78cae0bda1e8c57d0f02198c22187a907a2122442e47818a3a24a218ac9a50e02198c2be81f309ba136c5eb86270a4622c4501831509fa1e024d3c02717151af635e919a8e6b09cc21a857d0cc61ffc2918734934b0ce4380893b886a148c2be87ff04e6198c1c48a03067a338239acb810b561dac6f087648e03040c761458d84420fac4d392110169132e23c89a485c70c3c110893b0571098e4ba8323051600dc790858d1e46098c23c86af0d560b8c78b86291eb50b8e1718629143d0b8e35782e30c021cd42658a3085c73c4c3148f5284c725d4790828b064616347918a410d5611e43008f2505c63c741318f288b1b25d414580371e4228e435786ab0b1a284c7a1862b1e31163653e8a691e56189c7a0860517620b5c38086e3172e137c2c68f2e94fb3cf43138f5294d33bf43138f0694730c8c791486f84ae11144374a319e1a18a479b49759e42197c7908037064628e45188a690c523c4478789751d1129a67908323146229a453e8f4312ea3a6253ecf21064628c4534874920a644f48434a698e92414c7a790911e7528c651c8a3084530c8c1144a5f8cbe25d251cca3906463c8432f8f1f1e4625d47454a4186462fda51ccf210cbe3be44e180370e92411c11086271d1641ac7954a31806e18ac7854a2d88f20d0a509c6290c4e3c3a505c47514be476a4e1c28b1e490c8e01b83230c0a270a4e9cf190d4e3c5a191c32305163c84792892f08923c9a191c0370646189c78f432386463c7a397c9d324550c8e01b862b06463c2a1a0c9bf1e190c8e7908ef905160d04191863f1e4a088478e817d1e4e006c4a18da886473c841458ef906461cba4e9c703102d0c8e79282211e4e1a4c2248943064636a43f68e008e5f34ac792872f1e4d270e4df8f1c9283112c40346cf88f21b3a197c079015e07dc1978596920f1a446514717815e282c2e044ab8cbe0ac2145c0370c423cac79080370c460a2c255865f1e4632043578afe89571c5c01b428b806e40dc01b828b1e421884795865f0e2e12ac30190e9227a3c8a255c6af1e450a2e79080370c460a2c38b8b6d09551c5e3118f1e8957197c31084aa8ddf38443538e0e8d9f156426f8bcc895718fc158428b8c460a2c78f430787ce0482145c65f1e3a11e48408c13024108f61f58a38811b185404641598a32055a05bc73319820c1c15a408d8e4a12aa020c7cb21d20fac1138041154500de01b8159011a08f474580b717e9098e30c850704a2274c1f0828a847b3c840ac808d006e08f483f8e8b19323c7c23c81c10d563ca405e839a847b05640468ef9006e3c8c57b8885039a0bbc01282bb1e3e251440e8d2b0a16269c79241cd805a073205bc81d0429023604680b7047a42247909087020a1ecc74d423d816e02340ac823d0e2e3d3a11ec0b71e42023454681590d9e308c38b9092816f02340ac80b704c62fc205bc03702b208f43678f21011a00b405b8b63151a3cb47938f290ee2046479287150e921d2c4478897218a223450986ef0d9234ac1f089068d9f02341858158847b02340ac82631e4502de4a08c23016e170a046c31f02b23c8404686cf047a3c8a31fc63f1e5508f64e1823d1e55270e30c89c301d108f683f8f29047a486a4e1c4f916e61fe42ba8757131314cc2a386dc8d9f3c7c046c03702b23c8c016801f09f6077c071880f13da023457046698fa62d3a307c02904f62c7a269c47f15f9106e11f841b0cd21014323861316a219320acc31f02b23c8a12accbd106508561778af704e20ae4012831d06d20dac1a682550b3905660ac8f1d006e373c8418f2082b33c8c795821502b23c8454686cf1e721ab430190e909a6) (q (ReplayFast.packedGroup 6 0x19a680084ad1ffd063e40e818e86eb040c759418f831e1084311838b0cd2149c26e84d909e2155c26f8705138606548c4911107ae17a41f08375072e1844424865510d2040c630842c8e0b136426f8557124210841c5854b0aee11c46658f971b6a112c55390748cd3063c210866913861c143b5c1031d7d1c16713856307ea21ac081876a8cd3188c33484d909ba2484625854b0aae15dc7d384df1f2e198423a842d168221ac21084710e091dae3bc8ebc8e0b1de40618dba8cd3389c7d385230cc23e5c33482b9061e3e9443f847f0d5a0d242ab8c031b6919a628582df095a3e920c7c421031e270c4d4850b0c4600b451282df0206373c320ced1095a3b3a2d2c1031d71152e31184d909ba0f5c2a585770ada28f21e2c1031d610b462d2891309b5063e0c7862b005a289417582e51352148c28e8dcf08420f1424b84b30c820bac17282d08c8302dc22b8cdd1da5063e315802d1352148c28e818e8bf731e42b687c68b5b187c3328832831f0f6c32383ff031d0b4630985dd1da60b443f8458d82063a7228ac02d0c5614520c7c12f0ada063c001858c8407379c75a88611d71063e0c782028b1b063c60244d7825e15b426b85ad180915c62b68c688ab32b9c58784f90a4637fc24b4515962a2c3c29185fb08e2125c25989570069121e2438b1085b30b645b2450d9b8e1c7c6a943e39b7a1c7c6a442999b863f2c4918d4e84b7038c7e540838106096c08981030531020e12d808302260ce64d883218206098a041c3e301063fc212dc50d04b6020c02e811306423b220b5c7b702d50c861c58ec5064224ec2c6889f0a161edc26c84df09f6264c7604321913e43a43db886b12823b0487e855706423b2a12dc33904b60174761905f1b2608844a18eca8a1b0f8c76344cd9b8a1c7c6a843e3820a044c19c81070533098c4fb829922ed0ce60418ec8851301b44bf42778c0a2c4a12dc1131d89086e5008602824311e40584083824226c404141858c46148c382415f8432057a086c647080a19a2041c05d024201b4041897f0219020e0418121021b04343b68d4e821b36bc3b6812081631d248369053099a0f0a041c05d02420ce40c280b1010634446e1408380221f643ed89f705ae008c8bb82bb0022043416f85711f963b1c2258c0b0432087410d825b03a6465440983e10faa020a12dcfcb19223fd412d844b0cbe11e429a8b99236e0d2443385150a1a0f8c2ac828909ca09dc4204571840a112c0828ecd0d56138483b418582421dac02e40b1802227dc0368b53031602c407585710af62c0c89c80a3025e0614320476b80da479c7ec806d23ce1752320c4b715f50ce60898fe5034304147624121824218544df8338824304840898a1f04c50486089826313560ce40d0805d02060e2c09082b107ce24ea158c65f0d9e0ac2247cd4d037306e40edd0e90f6e242453941b9843e29f20d0c05d13660ce40d0811304c626ac0ed81b9043e040c32041db8c463d1c0ed83dc8673205c089833904c5068640b805d0342123c323840512423f2c334c4870c460f7429381d70ad631a42d5853b0cd22a5a29dc76514ce1daa247c1a102263a1c13141a1935601744d986230c8e10144908487091e06841ee851d0a4e075c2b58c690b5602dc501860715950686323847500ba1fb401188170cbe188c39c8dc3089628ec7f98a0111fa365c40988ab0ab2074c4e086bf0a7606824d9c1130e02098a4d5c11301d2098a4cec02b15cd25fe1c290ca92f7040c772493b9a361c7c6c948178226066e083826280bb066c089805d04c627dc8bb82df057626c45b88ff100ba044c131917705be27dc15d8b711b59066e49d811300ba098c40b898f1362066c18d8e3b03ee25ea0cdc81703e6044c02e8263050245dc71b8e3f070e1db468186471242009c61d85cf0be623c471a849708e22a3c13684490966066c523497b9c8211e435581c11bd1205e089805d04c626c440b494d93561abc1604817a2ee0b7c4fb82bb129a205a3f3c1330fcd205e40b8ff2929b205c438c1051d95205e23f8279215e207c40b881b10d6428444a887103a524ee089805d04c626c449d470b8c421c2a49dc1131c72044c7f2811300ba098c0899177063607dc16f90af21be3fac35581c30e9524a623f89b29213142c89289928f8b0f9c090c4790cbe048239ec51912fd017602e89088deb37cc6fc81571bed12e605785c1119607dc16b873c83bf13ec0ef846503ad017602e811309711a76353904a897306e410f84b901d119067608ecd0cbe3b2c63a8ecf0d4e313225cc27908fe47b440f87df10d602e40ad83f48493196c124414b8c4618544d183fb0dea13e427680350f8a1a7425c8b4f17ba0004587405d80ba1b0c0a5864102063b2444f90e9176a222c1f284eb8a1613ac7604641903a040c760865f1d9609262248a910a16301a0a5c11301d1017602e811301d2040c085827908fe20ac765410b82063b2202ec1130d86052c0f98701004e101432389210a3a149c291852923ce04bc03986ff08e203dc124801100ba203c567826b0216029a074c1031d8902f65cb80bd1762094432080e88fd709e432f90b28e171c9454087eb0e15232610c86fe913f0884409881f187d1ed632d90988d2f188434b4741890209e414446ff801e191c490894d0b9e2322361c1070671) (ReplayFast.packedGroup 6 0xb7c0a783d6824b009c2a580c31b2502e60198c4f004e149c26c89a3084213c45ba910917a21ffc2ab818f03e6026c1408b19017211d40d140b9885a219c86c80b9026604944a7409b8066149c26c84210c4e2f443ff84df0aae313c0138bdf168211142248103006e152c0618dc68067026c70a809b00661014742876d084e1aa43b58e80884f063c8348e76880b00cc04d84050eda063c6f988df1bf51016019809b0eda063c1e9832f0d390f4e17087f7044238f2019c32f01363854210840301361db40c780331d023a1472886a911aa412c6268d8f1192344a019c4210806188c04d876d031e0e1c34e904b07a637ac67d80331242191c20286110a46125c2598a9687a7063c04d876d0d3a1d2482384210806188c0f982e102062ba401b8b190eda063c34e888f20e2414443487490f620f4c82e84df09b2136c28585570dfa1a1c213469d8d4e2652019cdfb0eba198446a803287a710844768e7b0d3a108447683871cfe0f4c68788d5004e23c46c5409b865e026a31bc2e114f9039e0818eae813718dc32f818f013640240738f7a8e0b41a47ff4637831e1c1431b8f7c8e0b063c04d865f15120b8432f875d189a1bfe1108ec88b27187c89d44c38cc23df2073c0e70e961aa480640e799fe3ffa04dc18f0806039c261809b1d5d130e7bd8bd105c229dc7bc40e797a21bfa04dcbd109861d743a586030fc221ac23f827901360fd449480b90d361e3c2c9815b01cd1bfe210818f15221c144f98ef11dea1aa418a87eb2096368c10c86ff1a4927ce3ae9051112a11fc13c89f31da11c1613c87049523063c548900908423f4c806847f04f21aa41a48ac5189a372c4648d5695230b84544ca77201629f6356896a94ef1a9c0a84a0b94161d76353875c94e7250480586a72019250635686a920110f4e35683d28347152c0d1476d88421db2475c50b203d116635484588edb1984475463788fe2f3a201c637006a25041be84b30ed9080e2f785e70a3a100a0d1c1030515063e10181a31b9e1dac0c74a6d82060c8a51dc4ad1da108ee2568d58831f080c0c78a3b14da08ec0b64a6d9476080c016813c896b0b9417589131bae00fa11dc02d0c56289417589a90a4614744078529047612d40974a3b840618ac6e7802d144a0b7c4d4850b147629b4767865f02ae3b32536c18f147b26c421083209477063c4d8842104c6068c08549ab8546084a0c7c203005a18ac51282eb031e26ac4f7c13d05a644bc249832b063926ae0c78421040600b44d586651066274e6ce813c831f10842718203005a18ac51282df1352142c6e781a3031e274c19181030dea28ec77a8ef10ac627ba51dc157095a3bca505cef50d523bc24e9c203084200b40d1862b135216b428e85fb946e17ea4dbc1031da126563568e828ebb1ab477943d38d5240d2101c3d30972068c1e98203122a0d0629384d90ffe189c1c384f10bfa1d744108611225e187a101c3d30972080c1e9842113623acc4ca8103068225d430e8f0c84070f4c25c838d084226c40e189950406180c08187b710d619b478a499587aa274c35381031d750f4e0d1842107a620f6313841f0a4e1ffc3e0c5770b2b13645ba85c109e21cdc2ca85fc87a7068c21083d30f82291c51d8a6d0b8618642b88b7309f2109628e84248f830f4c3e0855721fa3e5a3e0c65f213a11141e58f9687a7068c1e98a470ed713f42e0851d14150f4e1e985cb0cc2223c838905110d219b41c6820302063c522e5c76b1e350f5678c81031d790f4e4ca83d3111e41c42e5855709b6137426f83d514ee0e622e5ca3d132a0f4c8288869164e172c1ea8a728b9741b4447907109b2137c2e5883d004e11fc68043d3947a265444790710f82155c26d84dd09be26dc1cc83d314ef112c539cdb5070e176a3e0c7c11f41282e4658bb105ae2a224dbc83d072e0f841ed80271a810f5e26c89b707ad172e505906c883f172c20f4a6d948e2e3c51d4a679f4a1ab47d34a47948e3f043568fc2948f1aa43538fc4947b068c7cf4a3b9f661ab47d84a37879643f46238b108437112c10d4a03805a18ac10b821305be08641d049ef8d5228da4cac6611f4d1c6613a8718852f416c44a87150d5a1e2c16182970a16265486849b38bc6223a4d5c0192205068e5d781a2921b006403b4115804204523eac44b0fa9068e317818f135626a42918dcf005a26d431181a3016e289489482e5101e14a448649ab8c5e063c3118375084226c401b438f8d5e0e3a228c2ef08a11d7e11a875e930313b4536495780ce331a104cb9b041118de21d86368c9f1884327432f91960cba185c0bd06150bf617e8ed292ab0ff464643358c0a0cd22f0c72b0bc125062fb8ba48e5313e470c42e985d21ca2491c29d19510b462f282d0839b18ac0e6477f99c21dfa01ac623006919fe2fb867e922744a465b47e58bce1f9224ec5c70939062600d81888837189420d490b8c522552484c6e91301227e1c5800c90830e2c87a48178c0a1fea3ecc4d512151f563308a7680f3232c03c45b788b616da041c1c9010508265bd82088f8f15c462581858a3a061231bc9a30c46156401a8523021d156630a862312221562087c10f000218dc587410f87f618540878bdc8edb188c01a8de3169e0de439947059db22ffc76d418f831e3e7c315802d144a0b7c4d48dcf0a16)))) (q (q (ReplayFast.packedGroup 6 0x4b4063814f0afe1cac03880b709b611143b184df0caa21e41e98dea835f053c2a580c7025a394c0d78e130afe1cac26d844509be27446fd839910fa2ba20d7c12d0a960a3a0a7c0c7025a152c0a78e270c56238a0a7ce3308620b12096c0c7029e04b40d7857f0ffe3dea0d7c0c7029e0c0409681af04f23abc180814f018e149c627848309b23a840138ea909be40a468b41af88ee1ffc08983b70ae6040c7838a690a4e120c2ca412d818e06bc0a78301069e3a7c08986e9073a1974096434f8602031c089814f1ef906be0d7834f185a06da096c2e10d5a07cc13c878b215e331440d850b21f2137426c85570ea60c3c15b81110502254409689a08603053c06383ff0b060c047b487ff090615fc1ea4301818e053c2c18f6307fe3dac3bc87b70b1a0c0477b458d829e16342c1c0c7029e0ffc315802d13522894218850b05be0f14256802d15ee3abc23bc1031e0d0f161e28f0887ff104c19e8e9d02063bda0a7c0c7029e02dc2c1848307fe11dc7678ed10d5a197413c869b209611d43238d1a88ef11dc3b444d782063d6223bc6370cd90ffe063814f016e11dc1ff8eb2816f120c311857f0e5601c41b0843109b6137428e8523180a2ce45648117127202dc39682b5062e0bc2241c5830c46149c3ff84d90ad22ee463d915f09ad11de59583ff935226d4291829f025e32945db429f89060ffc1bb414f818e152c308829f0d3a17f438284770e22149c62784d9004e137c0a747118ed62502382c7110afe01c41b084db09ba1ffc3b18b350a461954602870504c2045c36f89408e231c443b4c1031e5517f614f85fd0a96031c1ea857f0ffe3e921eac3d50e23189c29387ff0ddf15cc2ca469d853e152c063869d0dd719b4768469d8afe1ffc806466d82063cb214fc0c70a9617f4308829f1da21ab423bc54b0bfa3acc7688ec904421974626439d95622c743ca43018afe1cac1ce84da853f0a7c356863706010c0e2bf80710ec50c06553810308ee3c2a14fc6e9050240047d38221053e274415d82b5056e0d2c3ce82f106e20c0c180831d13b6275c2bf80710dd61d8c32a8c4c8c23031c3088ec11fa61ffc2bf864f82063c72308c5fd0a962c647ea86ad1f2e3f34679922a8bfb152c063802d15ee17f422c84311e5517f6016862b144a0b7c4d4850b147618ac081802d144a0b7c4d4850b095a10c4796454b818e13b625c873486ab40740ab9022818f00cc7b884ed136200cc063854b06aa39a47168e6b0a4e313c32e80271a12412c35485c11ccd0d5627689b1018e152c1aa865d006617f47f68c4f004e18443278d4d155a3faa308c5270ffe15dc31385948bfb00cc0638f9a86ab00cc8128fbd18a2313c3ff8279004e35c45b082bb056a0adc17383548a97031c01984ed1362152c6f78e2d1cd60b84356865d095a0f4c825850b124234222a5c0330bfa3adc7738a8b04f21ab42a545fd80663fbc31b8f9a818f26a4291802d0c56289417582e50a3a2bdc2768387018e00b457b89b107ed031e66e85db17e60bf401f80c7025e30d4150880907fe025c45645c98d4e408a2dac1031d4913b627683228a973134825869b0442348423a86471dbd13b601980e888630d84395857f135220cc26d852308622ce41bb44d787fe329223bc57f0e5611145f0442d9882192a19ec57d0cc60e1c315802d1066334c21a82730a760cf439a441f9d4a020c75b405d9c5a017470d417782ee0ae21f7c773024a00b44e9416d9b3a05b20bbc3ef02ed080685d877305a614a430286d7056a0664100863b0f0e21ec8a5882f05e10fde3b585ac87af0514088858e86d314a45f684fb21fa136457083330a3a1eec1b8910883af18ac0168cab09f628dc0eb42778cb63f3a0c7c6271346107c313852716e6268c62787ff09b2001c2bb84ed09ae17f41fb8c7b0f3611dc1b48736818713ec13b89ec8067030c6f4842100660f5c1a090bb031e07cc216807720f20b5400c82b706320bc43c3837904de07aa216c033208210841eb80330682070c4d880c3085a040c377420185a6007410082b4885b180c08187b710d638343368e02884f1a7474286a91d01030e32f84270c4e149c0c7847f04f21ffc2ab80c308590d0662885270c4e0e1c26e84d900ee0d040a5861d09da3b721a0cc5100ee2ebc1a0442787ae00cc4d884b9084e1dca24bc65b20fe11c60818eca884f109c795845982063b3a213c61d084e3b2c7608c251d99109e081863f1e4e240c78e43d7806610841eb8405975e20f21ebc18f03e600cc092c2d3225e007415a834b05e20dc45bb812486ab05a443d41a38d4e402a092c31d051a18ea061c7a110ce1e2482385b50e2102e60f7835503e100ce05c8033031e020c74f40b988420ce4019409b88fe293a019c4210066189c29387ff024a02e401987ff0aae313c01385270c4e10844d181a30eda026c7128de51c2e388c35486030f6e21ac08183d7164e00dc2e484710186360a04dc0b90eda00cc4d187ff0346313c013818f0136394c6828aad1c9d026e05c809b1bd102e601987ff0a4e189c21080b90249053e764902f1a3504963e0841e817300cc3ff818f1346068c0a780b9024a3a820d1c5270ed1053e01989a3189e009c0c780b9024a3b5c76d84591a3904963138bd10a4e136426f87ff0aae313c2108bdf168211140928945032a) (q (ReplayFast.packedGroup 6 0x2da08fc1f3023d033e356904a816f01440f9805d016e17942f785f10a522fcc5db8197194a047c0ca40b780ba00cc82f805100560e1c05b84dd09b21274278884b025e0f6425b8567035e162c04182d1019d06be03690bd05e605bc15b40b7806600ac285851d0a46387409780b700de178425b84bb03470f741b18358816f00cc82f876b00a202dc1688083069e0d9c32f88d50d5a068a0cbc5f1006600ac82f8bf309ee2edc5ca85a700062b82028c19700a2017411d80330056188c6258185023f17c4019802b20be2fcc27b8bb70b4e2b84001811f0c860ae44928bc9063a034c1b58100823f20243dc811f05920bc41b583530202034a0cbc05d00a200cc0158623189606141018a25035e0bac0cb8124847700cc015814f8c46312c2948184824b188c0158a2505ca0bf401f827b18690436322905881e700ac13d89231869014602e8033005601447b08f750c5626a41658a250a163dc416f865f02ae12b47bc80f31ef9014602e8033021a053c3e88051024a08ec1658f9f14ce26cc7d142cb806600ac4fe848b0c5626a421885df0be2388211dc655144e2a9a0a7c05d006600ac0a78eb31d923b1468d862b1352089c512850b0cbe0b7c1d0864101e63b320a7c339059601740868339024a1dac0a78fe71fd6178c54c888e829f00cc19c905f0ed6197c2d68300824b35044c68033005635043158a2505be08ea079cf4701e6418a086c03300563e5c7e6862b1352289428582df095a3f542768fc90cbe055c3b58fd080bb049402e89210066043428587ed066a188c1a0834f06ce2f4446a86ad0d4e3b448058103029d0d9e7f78cf51d890d3e6e68cf51b250d067ea8cf51d810b466d98e9f05a21ab419c8f7c85a33dc446a84c31362040c4ba42cb8d5a1a9c3b5900a819f020c4d88a6d1d41017609282cb05a20d040678f7d1d3e3ddc356865905c2303c46a84df1ee21364028850b00b9033e1a7825f1376033c3569001216a3b42067c25f08aa033c46a86b520023f9c3b880511ff90d3e7fd900704421ab44dd8c4c868313b404189b10e8a0c8a168c125016f0b447e68fd51d823db47e782210d5a02da168c0831ed90b2e09280330fda00c41c382cb099a37342868db304421ab432c8c4c859713b404189b11482040c6c84125824a0cd432384750066248408686230fda0e1c20d81c30cca2c5c52382cb1f6e36e47de8b5b1f720b440a942cb9b6a0d247cb412580660e1c1a081251f360736037893c824b00cc31582cb024a01bc24581cc868300cc1c3834112790b4612f8f60859700cc01583870c5626a45128b87024a0b9417585f105a200fc16585930ad60d9a165c2cb09ea1b821a0c4210ed6187c1a080330fda197c7cb8db508963e841a78a4711a90d3e019806d00061fb42948ce1069e04943058c1f05720c643ce87650aae2ef47d1434f901e14a40cc812307ae2daa1a0c62b10660494294866483af1d2c86f82e120d610bc511414f829e00da028c1d700a10cf653780d2866b00cc01582030c46122c4e7903f0a463982184cab1190a0f7a0efc01f03be0da20ebc57100660d8c2bf872b024a0f7488b84da80a301440eb43019f2e23546da4125806600ac09240518c1600cc015806f091601446ed843f07a215cc1ac84bb194a147427783d90aa20cd20ebc03300de122c37989cf0c0e148c710856909ea10f42d78a60839b15a472d414f806600ac3e34125824a312a0a5c02b090d0496291851d006610041ee405d8cd2055c256900a806701740a5814f006501760e6814b024a01720a5c03319aa052c39a41cd80660174016833d1b9e38c41f741af861244220a5c0330afa2f14331805d070e186c87a83d1000610d41398f470a761df436c894715da07c2096c657181d02de1708766806701745d78033025a07cc02e8405024900ce0a580b700ba00cc1a08ee4816f00cc4d880b6831f1ab42e4412d82960174019812d031e10147dd418f8066373c7f6414b8dd20174096812500660174315802d1352289428582df1532052c3328840825b00cc074c9b1018f03a479040b782063c8202ec0b7058a02dc02e83fb19050176019812d018e017473580b7031e39a43568e1b1cc638b4110865d0e96437c8358dee818f04b405b8033035e031c73441af825a00cc05b862b0b86399c7318715025a00cc0d78e6b131a0b0a0d7c1d7016d04b605b82c5039a02dc019812d122a3e2a096c12d039a00cc0d78f8d0c6e3a920d7c033025a07cc0d741cd816e0b140968083016e00cc0c7834f039a020c812901b0602088481083558d521bea1a7c12d010602dc0c781cd006602dc0968083031e020c180834f1dbe2a2c3ae827910010d3e04186371fdd0c0630c85c309f22dcc3948424825b02dc1628033076e04b4180818f1f7618ac01689a919562fac08185fb06450c0605b82c5025a00cc4d88323060224547dd4301858a00b457b897a858b16dc21d8acd09b907362ac8402825b04b40198f9a835f26c4536841e825b1ba405b8033025a145401980b70c56170c4d4802d144a0b7c28581c3029712b41aa412d805a18ac51282df1352142c0a589b10b860c8c08181c31dbe055c77140c7839a063a05bc0b7025a031c0d7857f0ffe390a0d7c0c7025a152c05b897d029f189c29387ff09061bba05bc12d1c2a04b448781af0d5a) (ReplayFast.packedGroup 6 0x189430743d1885a19320a5c61902950eb632e8377820a3b420a7c65d1da1052e27f83ac821f00b431583fb17822b9c58780810b9e043c8c140f38c2a052c1fd899d1596151c0404093805a18ac25085f5168902460168af70c562bd44e7848b00de0ddc51285450f7214bc07986f10b8e024c21e404f805a2bdc036838722c618ac4e7848b06ee053c2a2804f0a5e15e40d685f5012205d21e5c02517150e461fe8377079610cc1fc42ab805a18ac1c882ab09cd0f2e1c38962878b1eac568422384462b621dac56309950e7628c81be84772274101421589c2303a0d7c50f1089057e22489168263146467a40ab8d0a02ac4d887f481571a147be81310d523de405587171ee102ae7be81310d523de411d8e9f0d0a057c70a83411ef612041db8421035e3d8405582790c421c94671870b0be621ca0d7c88505de18a443986d30e4a136c2bf8214826306bc7b6823b1efa3a7c342815f1c2a0d047bd848106863dd431088450e920ea42858d3b09ba314c09887411ec10d0635685191089057e34281af1eda0e2c0af8f7106821b3c6d9871f0f8a34ea1a0c685035e3db411d815f1ee211e41c583410e3e0d246d94341835e3db411d83b50d09057e34281af04763df47b6838b076e108403783c51ef60e7405583cb0d523de449e86210e4a21cc16f8f61035e3db4342838b076e34ec1a083e70a16147c0af80b4879701bc1c583a9127a34ea1e2ce9f1eda1ab428c87bd1eea0f1467a8f60878b00a4312888914490ed669d83a987ce2ff21cec02915ed0e3e1cc83c3088a11d421e43838afe136c26e85430a66173c49a43698a1633aa1b3c3e7168d0d8e2ae838e86b301c45f143578a1e1ef21a7c5e718090d0631081ab0e4a21d4540887314b60d5c3cd85e90bce105a19ac2c10cf50cbe00180011586382406e41af835e1b047b9824d1ee10c063ec85330ba605d2101c2b5040621ca0d7c1af0c2a0cba0bdc615070a118402b817b16360bf46658407060222d2197c9bf0d0906be21083b703ae06bc11d8413181a2eaa180c48d0e850b2e3928852835f0b2c0d78baa858b12048a241af803e22dc2098f73058a3dcc35881ae85fb01c400f838908c2062c66584a5044a194425f8607169906be74f81af1c290bce59987610f26110c3d4849885a30fac6ea42cb803624dc27d801f21fa136463983330ae62cec5bb910918a614ca13fc0070da1006e035801a83af3dc413f81d6858b041475842ad89b622c426e427f9ec2044c11dc65d1ef9080e15d87130d9508062788c2e833b0f940ce41df8c0643a43db8806833b06743de41d781563dc20e0c1071e4106be24081c0815706bc5d480aa835f3d840558f751ede077c0d78071071224f40898f6d1efa34ec1f281d683bf06bc0898f6d1c2a3df424086b1068506be0d781c5022634ec7be83eb03af088c35880c91eed06be0898f7d1c2a1ac451c8f76815702ac7b841819c0e2572055c0ab1ec23dcc7b78181126e3dd470a8f6d1eee0f947af41818afe137428584db09be24dc0c08f7f0f9a256c69f4181926e15fc26e850b09b6137c5c88f6c815702ac0c041a389720cba0c0c5b51e4102ae0558ea281ff1aa47c3401b88c2006c27d83b518cd02ae6218f6103ae02ac07f8181034637f42408279144234a400a8b01113d068e05580ff0346005444f84fb21fa31cc2b98437081a1e9a0d1c1a3030302ac03780e301ff02ac07f81d7035e3a7c1c4818102062c020d7cef90347040c6f281df1a2d03fe07f81d6833b44ac8ed40ff871201bc0ce893d049e09a475080ff1a2d0676055819d1716040c77d8f0307ca15046d3419d849e09a408181a31a5102ae0558911035e044c0ce8f011f26387c7c88f8f090209e40e387df23fe3aa20cec113040238947848eb11f2a06741d442018406379475682011d55080e70a82030d5228e40818f028407040c78242018d5228e20d7c0ab1eea008c69d83eb1df2040c111891102263ac475686a901923aaa055c1af03ae02ac08983c507ca1d146fe848104f20d0c44c86a905be2ec478241df890209e451041af8046093c0d781d788163c020d7c02304d2068c69481031a2d068e05580ff84460fac0d18f7708ea088c808869304ea1a1c4fc89fb055a03fa0d1c3830d263dda0cbccf70bb634aa0cac44b157903ee00a83fd004e00cc3cc80fb07b5061622781a681f7173c04085f701f5053e036803307be03540d68b4481f715242f780fa81cf0ff401981f506ee173c33f852e81873dc430d8fea80bb3ddc041900680a3197c47e4033806600ac6278033005601444f482c501c6030c1e590fd00da077c64a405181ce00cc01586231896061419a8bf300ba00dc028845881cf039c02ec03300560e1c83783ef13620172073c195006600ac82f80e700de122c4fe81970bc211cc25d85890345039e028803320be06bc0a7876b01ce3fb46e5900d1282198446a41af832a01440d782cb1f4906be0288fa507ee00cc015862b11ca28920cac033070e07340ca40e7810626c40738262832b014401987cd08b20c8a0a7c0511fa5047e1f081d680bb00cc015838720de01741f74051806600ac1c3805120de0fbc019802b070e014483789b100b902de1bc827e80bb00741004051829e02dc019802b0c46312c0c2805100ba00cc015811f1895053e019802b029e))) (q (ReplayFast.packedGroup 6 0x28bc13140fb820a3b942698ef4817b18ac07d80bd0cd60864087870709a63662087c4d31dc102f66d28d271dde29e47734081812602f464d8081137600b41c38fd31f9e3f5452c874b0cd6431410c908b0905020614f802d0c56185458783fb193602043f28aca817b024c05e8fcb0126081405ec02d0c56326c18482ab1cca02f47fc826d1fe23fcc7fb84730f161a4c53140bd993618ac0168e65020a26ec7688d9301f63b247658a3f04be294c68d4093812602f410682551936043a05ec093041a02f412ac5d51fb102f605e8c9b038609547f88ff51fe63fdc7f286a70e32280a12acdad0c56326c0e1802d020e00dc8bb8a2f05be03ec0828ecf1d9a0e8468d40938126198c5e084130721024e04984130217042c79240938826024c12a8391943e3c7212ac4130615024e049866304aa187c4198fc684ab104c1f48663082618ac12a87fb07220b7c25383db1fed129e25383a102ae353c2898d1a894f3b34252c1031e51024e20980930cae041c7f941a9909e06a224ecfed058a3f9224cc77118c912367e786591fa9122e0838da886b30e241ac42a994ae1afc154448788f6233a241c7071b7909de13b8fc888ef13cc2be843514262602239cd971fe50a5e14b843b8cbe11ec05844379cf21ecc73644318e4a1b746498b84885b0b1477242c1954a0b04216442f9c7e1dc4722442d890219ea0c4c60b03110fde7fe83f72015109630389be81930fac11380c88847107c1138e631cee32cc6f9441f9a1233ec6598d1285b3005c283825111020b641c0440b9fbe16c47e34405919e1f5c53c440382ea30b460243f78c4a29721d0c22707410fbe03891e687bf0e144b143698432166a092c62502490aa64f58cd084f700cc7eb8cd91e3d065e26e836909b504961c58b1681e71f4402740f180524122073d17b0a55013e0148af701e63fcc07980e7024a013c078862b0776070c7e5905f0c560eec7f284490052365c6e190a7102622ac0e9855b05763fc41e98912824b3dcc079c87101e2013c31580292252289417280f3170e102a079c0f120be00a4078862b009e0eec07386c1024a28941729129070e03cc407803f04f630d410c82a90bd611d41ef81970d5e372c4a18ffe832f070c391855f069241c40cb89b91b890f7e7e689431b79049602780f10c560eec0d040f3809e03c4894880f0249039e0788c9b07be03c41fb83ef009e18ac1dd80e701e63fc47f98d4f044e250c8d88dc287ef0f7c02780f10c560eec7f243ef87be3dca079c62b005203ca1efc04f01e218ac1dd8387003e22e41f743dd8cbe195c80c40f181e2013c7ec8ff307ba3f9423c83df1b8646c47e58449125e245c7f88d4f20ca10121efc02915ee3fdc467886720a60e7c76343dd81e23fcc02783f71fb200a457b8ff70712198c2028ff108063f2c1f283dd0d4e0f7c7fa43fd94e20c821efc06f0826198c0148af72252418c13d83df124627543028b3f01da0ff2201c01f116d03c607885d487ff1abc411431f8826084e083831e81e303c40148af7042d03c602783ff01e2070c1098a71033503c60148af7009e085c20984030a1e1abc331840500de104c0148af72252041430190e901e2244c25a864319e103c6014827b1d92275455180f11a35106e1f2895e8427143c0cd86af0e9643143fe88d1005244a48bb89f706360b7c17282bb0dfa07443c482190d02182c109827b0817203c01f440580522bdc31283d3096a2892201c10701250ff616b81f70a9a1d6c22043df80de104c13d80291246084a1ebc0ab1edd01662ad80590a690ed623c88ce86cf486c40c87b70162108c26443578cbe04860908297899e13445e941198cae354a049c6571e4d02467fc8ff714b214645fd87bd095a0f9c7f882df139a353a027c029009e024c1ab905f01222a7c1318af71ff23f946e18ff714b2158c08c8ff503ee0c3c1fe411993c21ff43a4844b11a2225c7e5829702323fc2048c09106af013c049835704c600a457b8a1b1fb23f9452c83b486af024c45b8011003e00a45528ff915ee3f2c1ef8fd88127013c0cd80930123013c04840938126013c0cd40938126013c01488b700220d5c0838af71e3e3cac6958c810cba0d9a1abc1071e59096e43f8fe08127013c049819a842f04147674093809e22dc00f8c86809f00a457b840106ae085c027809309c611d41eb825b14b2370c1a48fe484b7096c1ebc02915ee0d5c2008217012611d402784e30c560f5c1bb81051b263b3c76290a70ef10f5e014806d01c60f5c0828afd1da90f5e014806d01c6368210bc21707ae2a947ec802915ee0d5c7fc83df9d8e353c4578ff687af085c12dc02900da096a10bc2170baa00a40828af707bd0d5e0368029127a18345c38a2519ba129a10bc02900da038c10b82050baa18940148af706ee04143588ecf1d9219741ab4217805201b41c4893d15ee101410b827b07ae17540828ecf1a364134766421780522bdc10b82df06ee175408284031d9d1016036802901c608121ebc1f707ae2ec2201c50f0959100603680290bb6005c0c5860d1606289466e82e5007e09ec4d5879687ff02ac59b43fd90fe3fda1fbc0ab1f01013e027809087df041c01b43df9d8a3b3c3d98ed087bb12240648dc3044e17421edc1071e550f664c2874887af0b9432243d592121d54354903287a7) (q (ReplayFast.packedGroup 6 0x35645b6900a8183146432f888b21d2030409590068183222c42a886921d2121c32d812b24363f546e681b1201500e601d8519000e038401c833901823fba01cc03b0a32001c04880390182401a01cc38d0a3200cc08683030afe0e0c32a84db16fa0f2c01c84df088a304443c86ad1ab1043628c810d0cd903860708fe90076001c09081270afe43f47e741278a32030426b41219362111c32740e18076001c070833906823fba070c03b0a32001c04880e1012215fc26d84fb021a3f52070c0e10075043635681be81c314640818f2d01831ab44224091806615f41398bc50cc610d422384e916fa150c2f285e9195d01062f485328077001c0488041007610840038103064600cc060888515ee0bbc629890b00020ae4040882102d22d243ec8ae0818300cc7f04041800e024401d8041000e030432f86e9084200cc081832301c21ab46048a351b7e155c034810c81c300cc7f140c18076001c02080e100663f8c7f08fc715ee24447ef86a901810386020803b000e038408bc0331f8d03860198fe30d5a030677490fc808300ec0038a3d012100ee0038091000e00cc7eb8041000e00cc01d857f00e23f84040c08109b501060608041000e00cc0708fd6821f15fc0388383021b137426d854303160c02070c03315761ba47f1803b0d5a15fc03884db16fa137c35d843c8183001c048810304f501060208007012300cc7614081910a2c8c08b8c048083001c0198fd7006600ec49b8fc6807700cc0818f1e800f020471d810d0076020400380c101c23f9454f809105de18a443983b71ba6314c0878ff900821aa409040e181c2020401d810304c61a647fb40e181c204360408ec681c30304040803b197243a40708a9f02563fe2070c081018200ec65c810304c643a418d8fe50cbe486c0fb8ff4818302047ec808101c202047ec8127021a020432f802d070e1ba40038a5908fe0302093c08100763f92086c0811d8e00ec04080071fca197c7ec8387005a11fc06086a707fa3fd2060c3491b86176c60d4081820a37a4040835700760682040c081020a3b0c0168af71d9d0206082803b000e1abc76288611d9500ee0408e3b00760204763403b8102001c01d810d01823fdc31482ef110a314c4398ff90576353c38982c10f3e1aa47f881218e4a3fd2086c0c1197243a43bc8ff880770204090803b1fb203860168af71fed00ee0868fd90d4e00b464e8aa51ff2180c33587cb04320d643c08d4f1b86038401d8127025212b2086c6e90266182c32a86071ff229647ec8ff50cd61e2c3fe888f005a086441390a1183628940e882eb05ca0aec086823920c104ce64e8fd900e21ba44548aa51ff229647fa84750f161d245b487e31fe205947f94121810203062098c9c8103249c18f8081000e03046298481020a3b4468d86b10cba0cd2060c00701020c7c08283890902041c52c80c100e2048428784c712ee2f8c1f38d568243211476840c19e5606bc796408181022bdc01685d4810317540828ecf0d5e00b43158007063e041451282df13763b44765878b0ef219ac25687230f6e086428590512142073c25081f5112a11d41f086890ce60e5200ac7791da1001e0038fcb040a001e0408007018238ec6298089004a00543508385076e04cc1438ec71fca11ec1db85310206098c478847304da292c0908a488267009400a89691835048628c8dec821f0bbc5ae850b026a04a40998b67170624fa020c9591ff2353c7fa8ff10d52010430140c1800e02040878121018106d6354892a8183030471d41219c763b1c0908699064104861ee8d4f1fee3fcc7f284810a3210144488dc31836155c5a9410f800e38ec0408007021e030676381210c520bbc442887305761c4c5528ff312b23fe47fa8d950d520302090cff71fe629641ce410f8826306a046c3eb044e0dfa003c0070102314c0448121011a005401286a1020e098c5178a8f04da043a090cc53011a0484357820c8243070c30190e9020a10b44a6820c821f0edc2988105036a37e46f986930a1e2952046c015004a25a410940078102043c493800702420bbc15c82b5076e1c6c17486150386085c04682ab04771ac4355900a842f1a640cd4121820e098c34c8216800f0a5c1778629076e340c003862f0c2a29742968e3f1c820a7c45f842f0475001e6f4851102420edc71e80071546391482986b10e910a5e09082ef076e0a5c31786150e360ba429682b505720a7c155c2bb0e96180c86290e903a208642ce8329054217741f08481077d0a7e35886ab07ed0a5e1db8007042f04147658ec91a363b441f586b11ba9001e1778629070a198c65685ff000e0ad417982b882430bbc1c283b70caa17141cd871b16f60ad415c89bb000e0bca087c081042e043c106898f024239a2106c2971fd9043e14f898f041a1abc087874b0c06066c86290e913ee0aec21181d0853f1abc287829f020a197c762429f96ba180c874849c842f085c4938081063e1abc4dd860321d20b12106c6af0c2a180c4358a8507c204145a684450a6a37ba087c10f0e1e34543d98d08821f10dc73140818102262a07dce4b020a37aa05ec6ab0d5e35ea049c5cd036d020612a802d15ee0204049820d017a3fdc05e802d1fca3fe43358cfd1836086486281cf145e11ca05ec0fb09c61abc44790a10f9e00b408280bd020e) (ReplayFast.packedGroup 6 0x2a947f884730fd2223a02bc02701820134094814700ae40046e682210e0e42841d6888e80af196451f81052142364c37f8706806b42843838cf6804f03040138035009a015c0948147070a01ac23080b300fe2a947fc8ff11b2a3fd43a487fd044208dc8299055104e0b7c5ce8d4f0aae24143a6827b1d8e1efc3c487210e7a1c347fb407f806a1184060804d0252051c03f8607100a155c082814f1d923b440d08ecc80ff2c6c0828a8d1d91015e09481471fc63f647ed8fdf0cb228fc1108771214222343838dbf031208dc16f8203058101360948147018200d40268aa51ff23fd402b8dc308e6202c0a98ba71a9d015e094814700ae0512026c129009a01fc0bf844506ee041476689971b2501fe1bb8659147e04148508d1b1916364a026c05702f626ec0839030806b0aac07e84e30252051c3a590df111e223445290a1071a01fc01380c1006a3f647f88fe5192236547fa89c5044206f416f870720aa0a6471d90c916ba0ad4262804c806b03f42718129028e1d2c86f888f2142009c060838503e600d4018814104421c1c0b28dc103f61c7c73e4165818203f42718129028e223c8508385004e00d4018814104421c1c3a4905302ca15740da8105219237a438f8289091506d67ef81a185c6224a0b2c3851fc6373438f8e4508f6167c76841419fb63f9c800855d214a4324084c4cd1c7900d62718129006a042482a8d4c821304a40b2888f21422fbc383838d00fe0e142ae8109020a43240d0893b1d9a30743878140834341546814165a0aa356201acbef111e42847f39001006a3ff2094c50716860b5c440830a81fb009c060801f141e059407e817f088a051c271812905120a2c0838ff31b2a11cc35a40fd828e138c0d080fd1fe60a447fc40fd89c6051c08280fd1d9506866a68fe9101637020b2ca0f09c6009c00f838502ca1c7c094c1470c2a180c094886b03420414762817f088a316c8478e4483433f8c62d8fd682cb283c0a380c109c603f4155414784763fe43548ff481fb03f40a2d04b1a9d03f60d0888f2142041468d8ecd01fa3b4201ac55d006904a67fc8fd91fca3fd40da8e3a8213223c8508fe31fbe352c07ec55d043e00d648d827a804f03f414f8035018207cc0948145004e2fbc0b2823b028e04242398be482cb26ec44790b32142059438381cf19121bec803416584f236120a2c0fd006a030409481f3053e0a042db801f00d611844d382fd044a093c5f7826104263fcc6ca8c7f13b1009e2db802707f231548f38165086614040a28111077a163a07ec035018204a407e82511fe63fe47f282919fea370c23985d884a304a411d84e3111e42846d682211a221c1c4384147a04e1aa481540fd818200d4094801f15de03f47fc8ff11fea38ec110835481fb00d4271838501fa007c5778927018204a411d8bef0521042673886a91ce903f601385db033500d630a83fb04a204242db83f3028e03f41be80350fa61a8a084c62302110b067618fdf1fb63f644bc8fe0855721c47f9429f803e2bd214bd09d089e36ca13dc7f711260b7c56040fd803e2efc28285b707e603f2138c6ab042909b6019840a8473197c7534227973611420c7c2330ebd01960c78064803700cc00d4217806613a2106c067146506c60898322835f00cc5b641658b6e25520a5c65b138104d60198b7c82670d6c1ea412b802e0e0200ac1c90029001e0e48006809f013c01d40c181821a12094c30b16860e1c16c85da824f005c034818b051a479c17f887a82430c6c34040fd81fa0df208fcb231809043e86f81a881c3146408f8bfa818300cc1eb4081a43614645f4403b8076020400380331edd020600380aa80771a14003c00700760bbc15c8af7000222144858c530182038404084d502d22b82086ce371a060dec71e403b802a37a40038033002a00ec07089b1021a043c0908e4311da00cc28c8e4502561ab487483a90f7a0e7c20f882511122732090c007002a0242087c8ed1c8e39247288e53025611e4874839f1bd50436019810e81c300540708de8807700ec00a8de880770054003810d0842197c09089b10076109c048860321d232cc7214121821a10845368006821b005471c8007126e038600a89e2812300cc71b4065a0421aa4812403b806615c40d887f916e615dc29985f7145211bc0a540398206258200ac007002a00e401d809118a6019476287c51a350246060850b110a242c3688ed1108a1aa44ac8ecc802b001c01d8039002a3b1476784ab0d4e068c76640659d8a09347604015807200ec00380150a16136426f8091090201944bb83e507ce3b3c7688ec91a36377c34d40658072001c2758015800e024401c803b176643a400a8ece8073001c01c888515ee0bbc629890b00020ae403280c11176040c191808102d2135408e40c185de299415c4065800e00e417782b9110a242c15d827100761b440328ba3063a2d241a6850b0b3a08640e8880d20a62eca032c885121615fc04040398076001c01c80e1018226c40868fed09c6120460086cf060e372c0328d56821b3fb47e984e3201a335c4a084aa81c300e401d800700660304038857f09ba136c5be850b09be10f4240844509f6027c7e940c18ed200e601d80070066146401c84211116214487490710672197c448855709b6137c0608993072e0f94095921b2002))))) (q (q (q (ReplayFast.packedGroup 6 0x99c0f84057804e00d43b984e30c2e181402b80c31b863f947f98ff108961b9c3018fd90f6e086c2958c9e8187138c09480fd0186371c6e4882d1b99030e0d3900b04e2401a02bcfcf1f923f2c6de81851fa900d60f987730c0e015c061803482172b5c43d4057806a00cc02b80e993621c0478f40358ee60b4c01a89f70c36072460d86ab02bd01664ae813b103d015e3b9803500ae0164074816502160b4c40789b10dae0ad416f810f05a6186c300801d02ce05ec62f829509be27220bdc1bb1aad059e89782d307ca00745ba8925007e317c2fc83271aa607a42248eed053a438c4b28d0282cb03a402c810b01fa24ba085c7730c2e015c4d8810a81d303a402b40598ee6186c0138fd10ee600d401386a702ca01640b386d702f63f3a0ccc4af092105ee40782d3003a009c7e98b7518be088c6a44059804e3f3c013877300ae05940b3880f0dae007416982b50c7600fc4d88b6b16760ad431d8dbd089e442412081e904ae01620b3c7730c2e009c7e64165804e3f2202bc0570ee6186c0e482d313ee057e50281071e51015e0b280350d56057c02b87730c2e1b1416989f71879015e16989f700ad059601a86ab1fc9057e3b9861b006a009c0af86ab1fa1057e0138fca82bb11e40af40b5889e016201ac1f3016a00d433180c38afa2f1421a80c30da1046e1e7896c818702bc294877305a62f5c4148cc3056a2ddc4b340959b0e303c72c4035816a0074013877305a644bc40789b10632057404a8277092e00cc01a82b505be185c0e480c31fce043c1328c5f16960592087c10f12b902560ae80b505a60ad416f87730c2e07240138749208e059c04a811b12ba00cc1c58d4b0e3e01fa08dc0331992240c8074095816a05743b98749208e059c03a82d3056a0b7c89783190c2e26c41c5801d0392009c0ff81fd180209d410c81e90bf22ddc492811b012a05ec4ae8189029e25941a1418987c638d20bdc38b13360ea4084416780663f5c16982b505be44bc18c87730c2e007403b802703fa08640f485f916963fac7f38fc902cb3b1442b8fec82bb070c05a8033004e180c3db886b02ca3f5c0ae8fc682cb02d43b986030f6e185c01384ab02c73fa47f38dc101be3f220aec0fd1841054627e8c5c829f38fc71e844903bd051623c8fc8823b12ac7e440b5816a0b4c15a82df0ee6181408e8145077623dc0a88e3a828b02d43b9811d0289052642b8ff6828b0b4c15a82df0c2e23dc3a490471fe63fc47ec895d1472353c5f38e3a816b1dcc30b82d313ee007408e81c9004e0ad416f80b507ba1d248238605215e3f2c71d802b15de0dbc2368ff3140a3fc47f28dc308921a4c6078c650d8e2aca05ac3dd1f9602d41f4413f8cbe2d62094cfe91fd608546e0411d85a627dc10940ff820e3c9447a8e8a81fb11242258dc681c7195c76540b59fca28b47f840b39b263b2406f8eca80ff3f5c71b8fdd10c23f1a039d0fd0aea14a427d84d9181a00cc00f83850e3e10340944065810601560898f70804f009c04187830181013604180c0806b3f7432d8fd6804f009c820802709f6007c1c284db09b2171c0598035009a1c7c105881115c1013601a8027137e02cc271861509f6136c00f804d078a3374570816902c60ae415b82df0576136c2b684d90a16171c2ab803303e601540eb806507c2052429080d904ea2f2c69e8f831b1a3e12032c3af027e111425d84af0856293406c405597de302a026c02709f6007c26d80b309b200d43e689bf192a0ebc1f0861509c6142c2ab85b1006607cc02681d700aa02ac07f8f8880ab1d2482983c1052e3e12026c02709f6007c26d80b309b2171c01a87cd0b16169c09182bb137e32541d783e10cfe16c430a8ad116ea1cdc01884e30a1618142ab8033071a0e14026814100aa09b43548fe280ab0f0442a885b10d2437c215807f099a113c7fd404d8e92013482983c11fad00d60598027137e185427d84d909b6171c019801f006a0194514841900aa10742f884bf0b1625bc5924055804e13ec26d84d9016600d402a80658b8e13ec00f83af199e16fc19d812b0b15015601a80c1004e26fc05984e309f61364285861509b6171c2ab85b10066007c1f08419081a15b42d3892d023a0aec1678055014e019412b826b06d60c7415c82df09c605040a2822103aa02d44068b2f14a101963a4905307823f6c7ee81b51fc500d6059802709f6136428589bf0c2a136c2ab85b1006607cc07180730182138c01a8065084e22444a08fe280e713ec26c851f00e500d6825888f17de00d46a940e38166009c27d84d90a1626fc30a84db0b8e155c2d88033003e038c2b6840d075e04fc22285f70a662dd439b80c109c6181401980fd09c605042158867208e01fc0a2ce3d11223f6a0a0cfef0d523faa07ec88f214242747f38dc114623fa2071c4fb09b2136c2e38ad10b1617c407e40b3804e006c013893718e613ec26c84db0b8e007c19980e31676329422f80b322160eba094c3af027e05744ff404d95ca0132071c37106660664182812280e713ec019801f005e079c071807302ce136a07ec4fb003e136487e851f0a4a1e8c09783af0ada169c039811d0096038a059c40908b60eba01cc039029d01364478703009901fe4e282df10e5015e6668eea809b404c8528dd0804f1e0c155804d0252051c060802700ae) (q (ReplayFast.packedGroup 6 0x38ac0e18e29181a093471641c3809a070c0268033084225cc032804d1c5e11240198e2b08522194838886720a623ac1e141c39c5a336446c419d80ca0672026c035009904661198aae81e704646fd40e383b63e6202bc0570fa200ea002c7d1000a00ea032c06501c6229a032c0651375015e029805680cb070c08980650062180407981f904fe014c060807700ae060c57b80f683f303cc0e184130226019401881f9217608048948169973604f400e8a1905a629fc08540f38386044c0fe8007839203cc0034119820a39d2089c0350225019632f8119006a01944dd408b888a022a08cc9bb03fa082c0e181190caa00ec119801307122e6c04786f719da01ac89490bb02d236740f782af041d082e0e181fd02321f440278013116d08060f48f9c83fb2a9c0f48f9d0cbe3e6c0fdccd91659035e03680d683bf18740ef41f9809e3d820cfc083033d07c60828d1883db1abc3558fc083d3041475941df907227d20edc0351ede020c7f141d5820e3c620c1c57d0066137413985430a66179450940f79a823e847cb86570751011e27e8613030610c2022c0f701ea011c022812f0d46235a0e7cc2f040213dc0978ca51645029661880a4837b3efc0828eb8816b097c05a41bb8d523de20dac3e1150506a657084df11e505f6033817c8343076c5ea419780d6062c2bf840282ff111405741238316005c66e8b0302460b2488a82b48247005c43d803f05761a543cb409787ce065a03ccbb100f2025c2e08011101101c63db90e900e215fc26e84db0a16137c1c740af8316005c0f280a301ea05fa03cc1f705ae01e427e80af0b66048a0cfc0350155064e2078696830b1884165417f84d608ac17c40c3820a349205cc0b9018505f61c584fd05ae232c04b893d0a7d046e1c5893c81972dd41c5904900de15fc08d8cdd031613744738b23007e05d428f80ed01960334329895682f7186427c843081c700cc47b810501c5015e30e80568143019c05041779b86112c7f24169845a0ae20b3c617048607b415383d0824345dc18d9123024105962088ff482c70b5415b90790c36153441a87850bde24c203fcfcb0d623f5202cc61d00b2008c03f415f82ee05460ba89710799053e47c8c0e82931aa436641299b9a1aa46e4411b85da0262061cd7d0d5a35ea05cc6a70d5235fa04cc317057101fe123807b15a6103c0bf8af90132318a02cc013048e01ec20784a9033e017a02bc17d08ee09ca029c0030da101262bf8196807345ec229403580b2015c89782d3056a0d2c16f87730c2e00d405c838b003a009c0f980390e3e043c496831d0526099c0c981e9078e0864024805309be2cf44d784e3088a11a42f4858b09ba142c03f8b1903f2411c07f874880ff0ad416f803300fe029c3fb407f96f2046c412403980ae00cc01380391f8e009c01a8057007202e407f8027006a015c3b98039091a016489782d3056a0d2c16f801d0fee08640f4832b063a1f341b081511f9100e602b8035017200cc01c807f014f3f8c3548fde80ff00e402b912f05a60ad41a582df006600d400e807f063a0cac0f4821915761fda03fc03900ae01643b98033004e1f341b0807e8073015c89782d3056a0d2c16f87730c2e00d405c801d0392029c18e832b03d208640fe881f21be1edc01c87f701861aa40d49000818728546e480df1411029e02b80590ee6185c01a80b9004e07243e6836109c6029c0a080c30d5240048038eed1c89030e50a8a091dda3902053c6030f6e058c600814e80b344bc16982b506961dcc30b803503e60164094814880b3015c019802700b23f1c02c803500ae1dcc89782d3056a0d2c0f9801d0c2e18ec061831d06c2138c01f832705be02e4019838b004e21ec8ab816902c200bc26e850b014e03fe7ea86a91fa1029e3a5874921be414c0ff88030785016601a80570ee644bc16982b5069607cc00e86170c76030c18e836109c60b7c05c803310f605a426d84df014e057c07f80591aca1aa46b440ff81fe1aa480b415f9fae180c07e83a2814f136c26f84dd0a160ab405391b881870dcc19589868173186c06180b882a3300471a413b80d611744ef40c3818602bc2cb84fd0eed02e600e82dd01720542085c10b16d5015e02b8035003a01dc0a3405780ae009c7e580570167009c10240578166007402b813b15ea00d45528749208e286416f90af1c750526087831c827702cc00e807702762c240af8fd91fea3b1c0a48ff082bf0074059813b16120b4c01a8a1916ea0b7c1768aa50e92180c82387b71fb23fc47f981fd01be08646e185f903d104ee059801d05a6353c5d78ff1143a016207fc1c914561dca059c035075a015c05980ff07de084a07fc01d15ea2ebc0828d1b1d922f1c56340e59bf60b8474240b380ae02cc2ea801d074e01bc01a83ad003a0b4c1e486070c0604140728d1a8167015c0598035075902ce07f8b090baa1d2482980b3020a3b3c43b8ec88167007430187b705a628645ba82df05da1fdc10c81e90bf2041405940ff8baa00740f9802f12d22ebc07f4129803a0dcc1b882db04ce261a053c3e71aa1015e00e8077006a007401381f300ae1dcc30b82d3056a0adc1a5810f063a0dcc1b8826703260a4c0f483c70a9e094c28480530b52029a087c2d3056a0adc1a5801d031633741468b7718be21ea061c01d05b6) (ReplayFast.packedGroup 6 0x194448420d80ca260a103c065062107e603287bc83df019435a41e380ca21e20efc0650e95077603287fc83b7019444741d980ca41420ccc06511a50646032868c82f70194215417980ca19da0b9c0650cf10586032867c829701943a8412180ca1d3a075c0650d15034e0328688812701941d4403780121c7a006c00f00120032005c179012605ca004c0370016002419640b7890211fc7da40b181563d9204ac0650fed00de1c4860d012a00dc1c586c2814301943bd40958716023c04a838b04010256050838707120254058847f09023f5a058c3870712272a04ac065014201341c583870712025471c8e371c76391435880b0812b028404a838707120a1c2cc40a1812a00241c3800b0712003c075909501a6175c0508095212a062c1c2800b0712003c0bc820d0b4612bc23440a182c2066410640958716023c04a80b7012a0e2c047800f024209f401f831303220d74050412181ea0a6c60b40f39f323e9466d8fa6812b0d4c04c408f8c1218341d5804e800300ec0798095011e048411d888502f6000430d861702963902000c23b0076076400081ef040e0ad20ecc03b024204f20bdc105011d059e312861702ce0f4415081dc82db0b3416a81db1666078c15c41698bee1ccc1d9414b9a1639b4739808180ca0202090c03b022b0b4c07dcb9b02320ad42498d9d05d617e2047c0f3012a00ec07d8013045a08cc04786f71c8237c46f98df9083637ac16985b881f703ec175817a81f705ec079809500760bbc6f88cfb1bf2143c35780fb05a601941778df505be00ec5cd88cd1b0200e46f585b9087208d42a686f481f7019430e8617029503ce01d802d01e6205c175823b027a2e6c0b685f9092503ce01d82d300ca00ec0798933043215941f0802d022a04840b48e41193603ec0ec8c29020a39ca0ecc03b0242326c0b48e41005a03cc08a856507c224cc10c80fb020a39b207dc0651bf230a46f940f380ca077c12b803b024205a472080f31736076417585f901f607e40828d8104e237d20fcce411cde26940a941d983be00ec016859103b208220efc71d007505a664d802d0c562e6c16a816903f2077c5c988390dbe18b42d583a483f30c944f281f481e70484079416985aa08d483d8283121a367a090c1210076181c3b941218076088c0fc90bb024205a2111c02d0c560e1c01d82d521ea0acc111822505de27c2112c2d50c360adc3ac90788447186c16a82b3119a08d483d82832176452a0fcc1db044d025604a8e5f00760b4c4fb8168812b019472a86b10076088c1128e470476090c72084e103f2090404a42438076252409e4241846a185c00c81ee84770b4c01d42258076008430e82d3079200ea111c0650d62396401d8013045a08cc62980771cae397472087fd0ee21c5444e86c910b2138415d85b91c8d087603b803a8417019430141ff80ca18d48aa41cb80ca45f20e1c56506d224ca0acc0650e91052e10e8a84821b062c440828d0a9e14242f2856f1809039636a8c390fe227dc3c240cf8c42184c0fb82d714ba231a048cced007500f601e80cf1c8100f671f810d103a019408680e503fe389c0e18e450d52223c45281c702b238042178091006a030471a803d189a01c40e5814b1c710566086881d021a03940ac81ff8076076e11a81da82b30194713820b006a0adc15a80c1061e0b7c0ac86a90ee200f444790510e921fdc45290f9208e072c3a7822503fd05660e1828e81cb0194111810d02b208b471381c3084e00cc3a49053208e08ec72f8e8501ca37ec0ff8519073e1a1c8ec423b82b204341168e27006638dc72181311bd108b62de803a844b1a0c33c422382b206bc0864159844605647134223821a00cc01d8b9b019e189411a8617041f0f440b883b3145212f420b90a906d905c656d894b0e65056603281c3006a030406784272096340a086c1591c4e009c086415980761e0c086c10d1c4e00ec50c80650446043471380cf1c820b7c17781711c9a37ac0ac8e5082e3043471381c305de0b7c11181711cf237cc66f8e7682e301941c5810d1c4e00cc06781c305de109c3a4905304460ea4107803b002623fc01282eb12da142c26e912f02e227ba111c065021a389c0678e41038600cc72f8e5702f60b7c17791d31cb905ee50c803a821b00cc1118e36819f070c019822b1c4e00d40608e37019e088c3c884f916e61864285810c819f070c1158e27006638dc01a80c1044a01940e1822b1c4e00d40608e450f2205ec68180cf1c8508ae01d89dd0c360b5423e82b721f620d437142259c6a06e40d78d02844700d40608e3519ce38f210ec3e707d6393210ac7f113ba0bbc0b1421385a6046206dc23501b5078e0f18351148a1672107ccfb1a26341c4318d0c84170aec0e18e45007b01940198e270d521dc40e381490e96414487484df21be43e426d84d90aae142c449874d061e0ae416f803d207a391a01ec0650292137c26c84db0aae224c3b886a920a243e43a6833f111e2234365853d0f4a142c85081c721d200cc01a80c109ca074c0e8825d04b2087401e8e3706ca0f0424f83c283fb019418782b705720aec16f88590e7e32ea0fcc0651a0e391c3f98e568387070c01d89b102d1076e5cd8af705de22142ce89490572078c1088b3282d342ec5cd9129003a1dcc169816918be36720e1c033009a))) (q (ReplayFast.packedGroup 6 0x5d40c68017059200fc0bd879701da1a940f080d8809722043d6828c80171e040c58069002e002c440828d0a9e012c0868509017e118c051404b8f02062c00b81f7015e05bc025913880171e0416482cf05ae002c09580b1182e079405f84630a12179c53d80a9013200fa054c7810162305c05f800b02560b5c0f2846301521422058c00b0256137c0bf82d71f460b3c15d8413021e095c135817b088a081c060400b82fe0b5c7d1810f059e0b2415d87810012062c034801716ca02c412b826b00960dac15182a7068a002c82f83a71706115c0eb81d3218a077c3558f9c8163062c0348017182e003405f8331221202a61b58a1680c7062c034855711ce05d41898317005e018c60b81e501521e0423180bf015e0b2416b803f01ea02c4095834f221102c62ab88e700d2062c0ba85090bce0f32057c881051a0ad42a7891e8153018c60b81e50976155c4738313005e0c5c034818b02ea11a42f285ef0b520682031c55711ce0c4c0178069031605d45a98009021e095c135817b088a018c0578fe91fde3f247f282bb05ae0a5c7f540638aae239c189810f04d605ec222837904ae00bc18b8069031605d45a9817f08c6012c0318881051a137c2a785090ca644245d881ad134e0b7c17883d700ff033c03f839915c641c480082531fe101fe7ea807f12d638d2031c557021e095c5a982bb05ae051c0cc80c080a3417c0cc83d680971e044738313021e09ac1bc8257062e01a40c5817516a605fc00b804b20be0e9c06681ad10f6110c058879b05760b5c157860b03a603448508a4703b5012e4738313021e09ac0bd844506f2095c017831700d2062c0ba8b5302fe012c15d82d71f463e747d38fa1052e3e5a025c17f00d22204146810d056a137c0d28631024e0bc45408f9d1f4e3e5c7cf8f990d62089a017c00902fe043c0c58069004e3e6c23080a880130024440802f02fe0a7408d8fa08013062c03482c9059e2c0c01f817b06d6111407c8063022210840c58069002e00242f785f70bce154c2aa8051036e417c3cb84692282181402540518bce17bc8b785ec809700bc087817f01f20b5c7d180b10096155c7ce86ab2425012e16b82bb11ce2d4c02582af10a604ca025c9ad03bd002603181110316005c0c4817f005e0b2416b8063022203e4210804b16a601a40c5817511ce0abc0288069031605d4473801703ce30140048143148501462228421031601a400b8a2f08ce11945b2812f03ce450446e81ad23ce0a147138a47016e0142025c42101f2018c08882d7005e05fc0348017024615ec2e68af3055e065c517829f23ce00dc0258af91c4e450414280f31f390a7e03181110316005c0f341a98d2a44e20cbc42100c603e409185e90b4611a2091c5a3025e1614232819722ed03e60318111059e0b2415d810f031601a400b84db1606155c01f8ae1024605ea031c2cf059201a40c5829d160600fc0bd8445002e04ac27b84fb1362137c0bf802f05ae3e8c15d8421021e11a407c84b72272095c1518063040e3dac7b18f670d5206a2103d19b1f5e3ecc3b88206815302a40bd826a853b00bc0bf8200805f10840c58069004e00bc66e8b0302a20b2416b803f02f60a7409585a90a1217dc234429d884200bc0a88111004e3374034818b16060b2401f817b032e45dc14f85e50bde168c14e429f80d2062c0138b0308d217a42fb8585053b05d40d0c017031206da0cbc1110316005c15788e715e6168c2e6846914f617dc0c4c03703cd05ee0c58069002e05ea0a8c06903162c0c66e8017056a0a3417f803f02a205ee05182a503c90546034818b004e02bc0ba89f7110216845218584815f0ad414682ff1102153c15b810f00d244240048037028602bc5218a7a805f009c0878075071600cc4d881a3005e3f1c7b680ff04da0a3c0c4402f821e01a4017812b1102136426d82bb1176155c0578123801a0304222825717b605ea017c10f031601a426f8123032e00bc0a888e6805f043c0348017220600cc0bf8557175a1114057802e832f13c45f980330716043c0c58069002e24f40cb84dd0aee04bc077913904ae3ddc6a981a11fb9065e1c58069127a137c019850b1aa6256c7ee415f819605fc087815f1f3505fe08784010075032e278818b00d200cc2bf819709ba032c180415f89fa137c4d88069006605047eb8f710372078c0bf8d4c8247137c06084490716062c034905d109e43140918bad180e155c0af412380d224f4091411b89f6137c03480331f323e5c08d8e27032e3e6c82e90730f690a6e35486b11f463e7427e85c117620b5c4658ab68533138435581e2852f24743b888c311360582021c667007500360348c170086003208dc0170236062c57084df021e00cc7cc8d411ec2264c40a8122852b00dc713406580ca0d7a149c06520d100e6032803881cf0194073421b80ca086a0a7c065029d0a46032868e81c30194070428f80ca3002145c06507b10a0e03287f284ff01941b3427d80ca2ff20cac065032908de032823684f701948ed427780ca3eaa139c065191d09c6032880a84db0194825426780ca1e32132c0651975055e032815684bb019447a425980ca1fba129c065147d09460328b26849f01941a4424d80ca254a123c0650d71090e032921a84830194614423b80ca2a12113c06511dd08960328a008447) (q (ReplayFast.packedGroup 6 0x3e841c580cb007a05a46e340cb82da18cc8748dc7200a090c4869002809301ec0658ffb015604941f28ce700921694793412587ca0124031878119c9032e055807b1b8e3fec7f48ce71f4200ec01b87c51aa501ee1c68005007201ec0b680cb1ff600e41c689c7125e3fa2065c07500660e0c793407b80723e8401c80350156339c7fd4039824a00e42c0857f0aae01ec22a80cb02a200d40a9814f021a3dc20a9c6b302820aa40d841519f363e9c35492128197049401c85810afe01ec3598455000a01d40b68a73041a053c086812d02a216f47b8403980f61acc22a800500ea032c785816d0c7e08347928039021a34ac5848ef8819700d40658ba102a63cb2092c07b08aa001409284db09be0e643db82431e5605b478580cb038e3cb2092c4db08aa137c1cc884910d20ed403d845509be0e643db89b1024a0d843b980ab137a097c35e8258824b071c7f7407b88aa00141c5807b09be0e64423884920a621a40928f29037613742858bb3007a025c29c8d54824b13f403dc45500f60e54423905311b501ee22a83e707ca060c3b781251ffa35540d6816104ae097c03d8f78824b060c3b783e507ce0f8422a84db036e058412b825f141205e421081251aa23dd401a85171f3d049609287570cc905e622a876f036e05e4348816104be095c26c84db000a04b412381bd024b0494055803500f635020dec005025a171c019860b183219220dbc4db0aae00141c588ab113621ac128812d0c2606dc2188757035506de0db84da83070f9400281831156226c43581ad09b6155c128812d157e06de0db81d8835b22ac43580050379060e00281ad10d6060c0decf2909b606ee2ab857f04a23faa0c1c3e507c21154002803309b613642ab85c704a2060c09641b7836e3cac79086ad0afa3cb20dbcbbb0afe065a0d6c005102606b40db82bb161a210c05541b799d21b920d6c4d90a16136c2ab8f290afe2f4c7f541838c26091c4c4412d9fce15fc79240558fa2014c10e8182800b01541ba8471000a037c42e8455000a05b422c812d020624bc764412d9fce0bd4762400581be001409684710206053c762412d88e205b406f84590d4e00140818ec51d9a092401e83d320c5037e06f89b680ab037c01a82b1025a01547be412d81be020c4db405d806a017206fc0df025a00d41ba412d88e211540d6874504be054c0818ecc81bf040c0d6816d0e72282c10587b71d963b3409680df021a137c7648245015503860708d46836746c401d41679f9a1e2c7e882650e2a0b7c16182b50a160aec0b384d8836306ec7be41ad80ea01e20d4c6ad1b9906860d08fd4834b42bc01e41a18d5a3f4a0cbcfef0d5a3fb20c6cd590d5a355a0c5cdcd0d5a372a0c4c03304b63f8a0c3c03b00c60e2c824417f859e00fa0bdc971068a085a0b6caf705de22140b6806282eb0dd413141739a920b447e7404184660064012838b11fe16f401983ab0232145c314808700be016c59d81112082105402084d882df0cf406e404b80962aa20b5cf9b0fa23e9a0b4c02920dd059e26f826682bf43e40ec415180663f5c7f48dc1007235320a1c0331f363f5c2478f7082770364099c971036504be6e0825f1fd1046e555811a82571dc40b9412795261cec54a412384420f940c38c3710a205ac450411b88f6216c436888b16de2462087c107138504360ed90a104be115409681d30d8e07ba07cc82106a229d426e40f585d6082203ec07d0066315a079c07d18ad012e0258617046a18941e88adf02d242a2025c6170096128c56f83b281db112c14c40e1806e36ea025c2310c4a012a00fc01f18e643f421284fb126e15cc1998b3b08be220c21f40d5846a059a03ec07d2211034602689d0800b198c00240cd801e04ea065c035036102fe2d8877e815b00d47cd4001807a0002047c38b011d00560568014816f00dc11640b183ee2ec41f8804f0716018c03c9049007502be35680e081531aac13f409980ee3e8a045c0090b9501fe6aa85b11a9101a60348f9680fb442c2a481f480d316c47d14063805200ea028c4fb21fa136428585570445012e251864a805f090c8748830802f09b46a4400d8ac20352005cbef03a10026087817f0012002c01989b1002e3e6c0d1802702823dc47e48fd702be06e4095888103be353415d90c50d2a003200bc00b0afe032c26d400b80163374017400b801205fc087818b00d2002c7cd8cdd16063dc47f48fc91fca020c0a88fef05760b2416b803f1fd605ec48e84e10115002e0bf810f031601a400b84130f02002c0258bb105ae2c0c05880af05be049c440828d0af244e405184df05fe0f5c0ba8257088a0bc40d6807e80970e24034801700a22204146804b021a153c2f285f108c60e9c66588b480a3104c0a3810f0f02062c00b82bb00c6026405f913904ae0142031c10f0182018c4738af30b9a29ec15c4063859e0b2415d84130016051c031818b002e0c3c18b803f02f6111403e826d03be355486280f5035101f605480b700fa224c7ea40b791263fe2054cfcf1fe601f627081e28017104c031817f031601a40058af302ea0c3c2bc80a9016204347d182bb037a3e747d38f9700fa426c48e40b18f02062c034801705ae220405785030ca6028a054c069031605d42b78413002e0e9c04c828d10f6012c17f8bb081332bcc18b80690316) (ReplayFast.packedGroup 6 0x11c5f38263000a287a02ac2eb05ca001c0b6801500760f4c0bf405382da0b940b88007002a00ec1e9806305d6189401986150112014a023c0b70175010e0b682e502e2001c00a803b07a6018c1758625008608fc0234053978227a4021824b00a6040402a813313aa013403788fb0269015649b89b10cc9014e00386150bd2101c10b8ac90c920ec45a784c101ae0cba006c06f090a003409c401f800e00cc351801f08ad0146824816e809b036406e806715a901262f885e9042e33742c58133090a2e32023c171007e001c021824b008e2b2c32484b30982337409d4047806628a420b84b1097e17a48dd4043857e0f4200ac0070c4a00cc30b85bd046a2774107400b8016001c0b6804305be0052021c62505720ad4020c043058e084200ac015006603a200ac00b000e0bac5d78014803f28a420b401580663f847f186ad1fba002c003803b117e0f4c25688270a1613742ab818915720c3c3b890591fbd002e0198fdd01c63e6439c80351ede002c7f086ad0e4642841368d4b002a0b7c256896b0a1638dc26e80370aae2cc45358188802b002c0198f99006a3dbc07187391fc21ab40ec90f91fba1c8c850878b05720ad418782bb031204842ab877109b63f7c26f85b1022e074c33a81e28017001c02380070c4200cc7cc80351ede038c39c8fdd1fbe029c45f877102b209b444e90471a96080c16f90af1c6e00dc6df810d103a3f1a003c033000e002c5978fdb002a009c7cc40158b6200cc7ef8fdd02da3f8435387150e4607fc44382190c720f8400a803b036636fc5988c71003e3f5a00ac36d10de20fa005c00700662cbc7ee8fdb1f8e010401e80150502038c7cc84950e7200d40058155018248ac415872f0db60a4c7f0881b08fe0aec12b8b31112a3f5c15b80cd01d630bc34f873b106a2a8200ac041000e00cc7e38fdb1fba00ec0b68fe100aa36fc22a801500a63f8c11586ad09323f7a020c00700663f1c597838b008236fc01b800b01e23e62005c0331fb6352c1f680350c7a06047b788a305be431415a82bb0015010600380331f8e3f6c7ee8b2f00ea11540208f99006a3dbc598822105ed010601980071fba3f1c22a8fdb02da3f8400a87d11fc61ab424480e71ede04546a540158066001c0b68fe11fba3f1c7eb814f0d4e02c47ef4013a05a3e8a003c0410156410402080ab006a0054003838b1f9e3e5c349804d1c6a12040b68fd3009205cc0ec8dd5037e0a2c01280130466024444a83e104ea1a84030858701a6017c18686ed010e0a9441d8b54809300d47cb804901623f42026c04d03463f42026c38b006a3e5c0b48dbd00523f3c024820b10d60ed47e4806f219d0126353816d1fa5010600a800707160724020803b02da012402680511f9e3f4c353816701923f541f187d1016a3f22028c007002a010402681c9007605b402481b300a21a9c5398dcb200a1f4405a8fec80a3001c00a8041009a082c87481c9017e06cc0b6803b005201443e891290f3a015c0648073016a132c6e5855700d101ce3e880731a9901a626e87650a16182c474815680af40147f48cb31d9501460ed888d00a24014803871503fa0b0c5b7887e80a3076444a81db114a1a4c00f80511b9a37046e5878b08f2034a028c693016a097c0958fee809b072401d816d0092400c7e881b31b9202d47f58057038a29cc064807e808301040348221004e3f3c7e88693049a00f4024c17d00f1010602080491f2e389c0268fa7181a01447cd404d8d5231bc42240498442012435486fb004e38d2024c04d1c8a034402e848110550106359838b00823f3c7cb8221010603fc0ed80c921421c1c1f14041809201ec0138fa1016a3e6c0b581c50d52010203dc0271b69012601b804903b61aa40138fa11a8202340b54049910e009c7d0823d1a8101060648d40802b001c1c58fcd0b623ff400a804101560124105886b00f601d48d884cd04da3e7a03dcffb1b8a0ed47f3801f80de007a024c6a90d4e40047ff808302da3e7a020c5b11ffa3fec01a80211f3e46c445b8dc51fce113c024813e802b001c7e685b11ffa38f400a80ab006a3e7c02080498d4e05b47ff40419ff631bc0df40159c7a00540138f9e800f01ec02480070082022c7cf80350156020c80080971fce01ac05682811c7a09e4240869b1ffe3b240818f25025a01c426d84dd023e22cc10584df0a1609840c88291013e19bc3a38a9c815b001c03d808b1f3e00d4055838b0372133204bc38b089211e412489170211022e0208187008201565cd82d301f60ad409e82eb14fd010603d8dc5000f01ec02480070081014e0b6805480830f940208db502da372c3628dc1011600f401d8dd50d4e1ab46e48dcd00a601da045c7d103520672020c035024602aa003c1a30092010400380351f460e2c0b48e4107ca0d1c0b6819d1fd62f14539400781560674045816d14e6001c3628fea8117339c7d140418092010405586c5030e339c0458f9a8083012409280ad008202e45e2819d012e1aa42bf86ea817300cc143838d006600c413483e5007a11f4049848116161adc470404180921b1402480ad024a0f940208d4d178a06740b680b8808308cc0208605007a20bc13a88bc815b049401a83e51c4e0d1c056808b978a032c0454125871605a401a86c502d6032e354819c809301ec02480351ff6)))) (q (q (ReplayFast.packedGroup 6 0xe60028115009d00ce002802d009e00745cd80b105a603ca00fc783000a009c00f401b8066005c000800914e2006c0ca8dcc8037006c01a80010012005c2ae803903b2077c43490c504a236cc0328dc48073006c0f98001002e00cc2ae803903ee0c5c5d88613061e057c0a5876f05f500e616b80e48067005c0008009040a2f640768d108037005c102801700360002018c005009e41e416a8a0d0429006e002801b003f013c0f4401b80120b4c4fb80fd003a01dc0d382992015005e0028fcb1fca000400280091b86112c11c8315049e072c7ec8e3b08ea0f841c3802b0a7240fc6a783ed1fe1000600280010016003c00a8fcb1fca3e7401a8f7303b2020c4348ff910be1f540a6847f1b863f6482f8e3a802b000400a400f801e000600280170036013c010838517360b4c07d85b913ea21ec1178337007e042c07a8169005a0004063810708763c7a00dc005009e00848278b9b1fea31641698ff701f603142dc89f510f63fc410c85371332090200bc0051836001402780b105a603ec0628bd9040a13840828d1b05063b2200ac1070015003e0058107001b00140138f9c80173c2c01a8262800f00147ec8f9d016200741698b9b005a03ec03e4005800e001415c82b500161894020400b800e2ebc006800b001e067c002917702e9003e00680050572002c003838b01f2199400b800f030a1ebc38d8cb50a1602ac00d80550726015c07f400f802e00343328005056a002c00785b105aa02ac00f801500aa015c6a4401f801e16c400b800d0099003e006800b001e29cc2554017800e20740068665000a0ae407c800b000e0e2c00b81850f5e32d4285801b001e2bc41c988550fba21a407f800b001e0ac40948037001200f413183f502b6026a007cfef1fd2003c7f5401b801600347cd8fa71f461aa41c94017801a005c7cd80510015005e01980050c862e1415c80f9001a002c01a80ab002e00f4140828704f21204549801b003e065c093824900b9007e0058481000a0ad415d828f03320a2c3388fe88037002c0d0811c802f00d40058031071600dc00b83e303423f3c0a2846b1f91005e0058017032e1b3c0c54017801602ac00282b50576066409789030562371a006c1a30019005601a85b1000e001415c8185001602ac0dc81a104d90036006801500ba002c08980271da23f5401c8dcd001219b200ac00b002a400c0138ecd1fa200e46e48009094900560058113006a02ac00786a904da082c6a990e9002a40140988eca802b001415c80f900161ebc285801117660e9c01e400f800a0ad415d82b9061e05246368892801b07ec7d38005057203e4003800d0036003c00a8eb3052a002c10590e9000a1204422850b073e1ebc7d2400f9f4e1aa43568fa3030a3e92006c00b000e207400f4005800e005c00280cf001a014c01d800f001602ac041801705be011401e8047025209b45f38042808f002c06f803900be401c801807123f501160058061025200e413c87c309021f9c76540439aa600e467b400d80a6012401d800f001602ac0418017001a0b7c7e78dbd04be470c10f8d49008603fc0508011074e2c62021c00500c6005a007c005002e001c005803b0156014c0418049001e010c06780fe8087003c03a803b0092014c00580ab001a0b7c050826d00cd003e005803b0156014c0dc800b007602ac002801705da014c04182df001e00dc02180a1041609d40388133039e03bc24280d88087018c021400f801600ec055801700d6014c041800505da003417380470f36001c31082df007a01840318043001e2e2c13c87c30902226428583e109b2137438485690e4e011432980a5133e028a031c0cf000d018613c80a0800b00ec0248053001602ac041800d05be001c03080a102b209b404a90470432001403a806704fa018c01b81a480c70f840ac87e303ba23446ac80631aad019e1c583e31631001601d804900a6002c055806104da0b7c0508017001a0e2c0028d49039a2c62002c0530076002c16f8061012a08640ac87e303ba2344055820b0106005c003807104fa017c1f080051b9a372c031c4ad0f160ee437c890701a5018601d804900a6002c0558083000e068453981b9035e063202fc00b1e4e00e46d44053802e0124005800d1f2e007c5e28fa71d66017c35680531f49017e10580711655014e00680170016012400f8bc505363e9a00bc049001a014c00b804d9f36002c7d08f9702ba350200bc0530092002c01d80ab001a001c041866500aa015c026801680af020c00580070716017c02b81b90356063202fc00b0126240c6a940578106002c0dc804280ab050c7e440538092002c01d80ab001a0b7c00381af00a6020c02a8fc91fd2050401c80a11b8200dc73e4055801600ec05580530106012400381af00aa03fc2554055801600ec05580530106001c0d782df02360ac401e80370252279c6e340538092002c0068f9b00a33e847cb801f04920a52026c38b01fe06ac0d04049903a001a023c57316ad010e3e48d5880772ebc003401f9f423e5c01c8db4802b03dc005400d8162001c0b68055056e05ec17582e5002a00ec1e9803f0fe2244c0318033071605c40298043001a08fc1258049009a1134248806f00a10036303800700760f4c031816d0716011c00f85f10bd2085c2c590490019011e003803b0016) (q (ReplayFast.packedGroup 5 0x3400281c9009e00f40418a59002d009e00281db20e2188c10d8fe50eea06d47f9401b800a3b1a004c011000a002460d4011800a0724027803d0106041400886b11da100460138029002200140e4804f007a041400d4029800a072402780b30079009e082810700123a2a00dc26d1a3500460ef90c503b6004400d81d3057604146c9808508aa3b2a00dc1051b26097c76540198032413c0b6804a80070b5415b8077000641e4486904f0c3605b40c789dd03d615341958bc302c6198c22040159b3a084a007c00504a9002e002800b002a013c0f4800e802b0054007800b0036009c0f8849b03da3e8c10587b7005200c414481d4806321347e9402989363e8c50e8276804f00fc005801b1f36003c6a1803700820a24508401b83920054007801b00722bac5cd8d67005218bc03b8d650e621c540028d670a62347c28981071202458c696401b802a003c01f801b007235bc35781c1005201b4690813704ba356a00dc029002a003c01c801b020e34dc018806d1a4a02f409b825d1abd006e83e800e802b005401c8015003600dc007800b004e0a2402c88c0804f00fc0058f9b0036005401b800f0082010c07080271f61010e24d8fa301522c247d640419b6e3ea4013c49b01da3e8a00dc0050016013c7cc8015007e003c00d8289021d006e002800b009e3e94002804f001600fc00781070452001400786af009e002c00a8037007e006c6d88005009e3d8c0ca8f9a8037003c01f800b1f36005401b86af00361ecc7d3401b93ee0aec4c88198802b003c0058015000a013c0f84015801e002c0f8800f007e00a40e480151ac62bac2dd40158186005406d8d6c802b346c3578a5e801f0014005803f001e35146b08d6b009e005406d8d72802b00146bb801b009e0054827892f1ab9006e002804f002a0014827890d1aba112c67c4015800a35d412190e91966348a007c00500723e72005c005007e00d40058fd91a9e3dcc01b808314b200547e58289001d00560028dc304723f92005c03f00821abc01a800b004e006c7eb8f710a1e020c0fc8fef1fce00540088cef0fb602bc762401b871a1abc00d4027806a352c69d8d4d01060d8c6ac400b8016009c6a4400b83e6041c00582890409010601a803f1aae0104036819a808325fc01a8fd31ef63fb400d8083150d00fe01f804117ce030a020c00500de0e2449e8d76807f010c020803f020a00140278be71a3100fe01f801d074e07c2020c00500de0e245f380411a89010e0378389008624f46a54043800a010c089806f071224f46bc81311a45010e5f38dae8083013c01490ce807f007445b403d800a080201dc00502ed) (ReplayFast.packedGroup 4 0x3dcc01a8f9d02da3fdc7e5904f1fea00446a781c3001e020476340118022001400680091ee600d47ce8fcb0c3a145c08c83df046600941c28021013a021c503811100b50046002800d00123dcc01a80151f39003600f82048017001402782350c2e008425485b906da2e6c0b6904f00320354137400980220014005801b1c760724027803d01063fe400481470df5002600281c9009e00f4004800b17620b7c23991c28017001400581c9009e00f404182211fe200340a38023019e009a006c0050392013c01e82211fe200240058dc3001a005c7e580cf1fea04347f9401b800a0724027800d0035008e002800b0392013c01e82190442087c7f881931a9d006e002800b0392013c01e80091f96006c7f2803b0046009c7f8851b001e00ac3138225103e20dc5d84027800a009c7f94023800a0724027803d0106008a013c00500123f947e5800b0392013c01e80831b2e0af4011c147002d006e00281c9009e00f40048dc301060e24037893d1a9e087c7f98d9704e2470c81c8146801700140e4804f007a006c0048dc3010629647fb82e1046e3fc40188e3b00523f2c1398d4f0046009c0054029800a00a40188e3b0392013c01e808314b2006c7fb82e1038a09cc6a74031800a0724027803d0106006c7fb86371ff100a600281c9009e))) (q (ReplayFast.packedGroup 3 0xd400181e9004a023c00a83cb118a0002008c011000a005c315800b071a00540194011802e00b41c38005118a001c59e80110001005e0028035007900460028035000e000c3558099000a0036003800302da01dc1ff4007803a001600480c0800700140048f73006a3e74005838d0006003c3158006800700147638005001600347f883e5076e00247b980351f3a05b47fb802f10623fd4428849b121a000c838803b17f1003600280091ee600d406d8f9c8017002c002800d00123dcc01a8f9d1f96413c0b6816480170014006800b00223fc2005c005001a00247b980351f3a002c7e54011800a076c443800d0012) (q (ReplayFast.packedGroup 1 0x3c001800b00120f9c6d74009800a00d4008800f0006002c0048fa302da08ec804400989c209ea000c00300121b0400180010d56003401a80128003) (ReplayFast.packedGroup 0 0xa001c03b8005006a000c00086ab001a3e8a000c0010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39797 : (runProg 6 (evenMask 217) (s39797,get4 s39797 0) p39797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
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
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39797 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R (R Z7677 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z967,Z5389,Z967,Z967⟩,⟨Z1851,(R Z6149 u118 118),Z1851,Z1851⟩,⟨(R u49 Z2499 49),(R (R Z7070 u21 21) u85 85),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3756,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5549,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u55 Z1996 55),(R (R Z6456 u21 21) u85 85),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2795 55),Z7170,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z405,Z4684,Z405,Z405⟩,⟨(R u96 Z1446 96),Z5757,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2177 74),Z6735,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3034,Z7405,Z3034,Z3034⟩⟩,⟨⟨(R Z692 u10 10),Z5161,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1657 96),Z5870,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2340,(R Z6885 u75 75),Z2340,Z2340⟩,⟨(R Z3206 u118 118),Z7532,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,Z7815,(R u65 Z71 65)⟩,⟨Z993,Z5422,Z993,Z993⟩,⟨Z1871,(R Z6260 u75 75),Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R Z7090 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z3799,Z294,Z294⟩,⟨(R u96 Z1236 96),Z5582,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7310 u75 75),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4846,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5788,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2223,(R Z6771 u75 75),Z2223,Z2223⟩,⟨Z3077,(R (R Z7426 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z739,Z5234,Z739,Z739⟩,⟨Z1752,(R (R Z5982 u21 21) u85 85),Z1752,Z1752⟩,⟨(R u112 Z2375 112),(R Z6929 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3619,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1027,Z5477,Z1027,Z1027⟩,⟨Z1922,Z6320,Z1922,Z1922⟩,⟨Z2662,(R (R Z7115 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨Z332,Z3842,Z332,Z332⟩,⟨(R Z1329 u25 25),Z5649,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2076 112),Z6580,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R (R (R Z7333 u21 21) u75 75) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z590,Z4928,Z590,Z590⟩,⟨(R u32 Z1577 32),Z5815,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3111,Z7458,Z3111,Z3111⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5307,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6052,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2409 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,Z7630,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z191,Z3658,Z191,Z191⟩,⟨Z1115,Z5504,Z1115,Z1115⟩,⟨Z1957,Z6398,Z1957,Z1957⟩,⟨(R u49 Z2698 49),Z7145,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,⟨Z1380,Z5702,Z1380,Z1380⟩,⟨Z2144,Z6652,Z2144,Z2144⟩,⟨(R Z2995 u121 121),(R (R Z7372 u75 75) u118 118),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z647,Z5055,Z647,Z647⟩,⟨(R u32 Z1633 32),Z5848,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2314,Z6849,Z2314,Z2314⟩,⟨Z3147,(R (R Z7489 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z925,Z5355,Z925,Z925⟩,⟨Z1818,Z6112,Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z7034,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3390,(R (R Z7658 u21 21) u85 85),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R (R Z7685 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z971,Z5399,Z971,Z971⟩,⟨Z1857,Z6158,Z1857,Z1857⟩,⟨(R u113 Z2509 113),Z7075,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3762,Z277,Z277⟩,⟨(R u32 Z1203 32),Z5556,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,(R (R Z6462 u21 21) u85 85),Z2014,Z2014⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7294 u75 75),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u74 Z496 74),Z4732,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1456 96),Z5764,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,Z6740,Z2183,Z2183⟩,⟨(R Z3046 u121 121),Z7410,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z697 u10 10),Z5186,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5914,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2344,Z6894,Z2344,Z2344⟩,⟨Z3211,Z7538,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3514,Z7821,(R u65 Z126 65)⟩,⟨Z1010,Z5430,Z1010,Z1010⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6272 u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2616 113),Z7097,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z3813,Z298,Z298⟩,⟨(R u96 Z1244 96),Z5586,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2898 49),(R Z7314 u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u9 Z516 9),Z4875,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1546 96),Z5798,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2232,Z6779,Z2232,Z2232⟩,⟨Z3087,(R (R Z7431 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨Z747,Z5257,Z747,Z747⟩,⟨Z1756,Z6000,Z1756,Z1756⟩,⟨(R u112 Z2385 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7588,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z175,Z3635,Z175,Z175⟩,⟨Z1034,Z5482,Z1034,Z1034⟩,⟨Z1930,Z6344,Z1930,Z1930⟩,⟨Z2675,Z7129,Z2675,Z2675⟩⟩,⟨⟨Z342,Z3849,Z342,Z342⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5671,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u9 Z2090 9),Z6600,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2967 u50 50),(R (R (R Z7337 u21 21) u75 75) u85 85),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R Z616 u75 75),Z4940,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1582 32),Z5824,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),(R (R Z6819 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3118,Z7468,Z3118,Z3118⟩⟩,⟨⟨Z883,Z5323,Z883,Z883⟩,⟨Z1798,Z6062,Z1798,Z1798⟩,⟨(R u112 Z2429 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3353,(R (R Z7644 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3665,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u85 85),Z5513,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1971 u118 118),(R (R Z6404 u21 21) u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2742,Z7150,Z2742,Z2742⟩⟩,⟨⟨Z379,Z3869,Z379,Z379⟩,⟨Z1395,Z5713,Z1395,Z1395⟩,⟨(R Z2159 u10 10),Z6672,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2999,(R Z7377 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z654,Z5062,Z654,Z654⟩,⟨(R u96 Z1644 96),Z5853,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2326,Z6855,Z2326,Z2326⟩,⟨(R Z3154 u121 121),Z7499,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z930 u81 81),Z5362,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1824,Z6118,Z1824,Z1824⟩,⟨(R u112 Z2474 112),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,(R (R (R Z7662 u21 21) u85 85) u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3493,Z7770,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z984 u81 81),Z5408,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1863,Z6168,Z1863,Z1863⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7080,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z284,Z3767,Z284,Z284⟩,⟨(R u32 Z1215 32),Z5563,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),(R (R Z6467 u21 21) u85 85),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2840,(R Z7300 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z501 74),Z4769,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1482,Z5775,Z1482,Z1482⟩,⟨Z2204,Z6745,Z2204,Z2204⟩,⟨(R Z3051 u121 121),Z7416,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z705,Z5196,Z705,Z705⟩,⟨(R (R Z1733 u33 33) u50 50),Z5942,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2349 48),(R Z6918 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,Z7554,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z7831,Z141⟩,⟨Z1017,Z5459,Z1017,Z1017⟩,⟨Z1900,(R Z6292 u75 75),Z1900,Z1900⟩,⟨Z2645,Z7104,Z2645,Z2645⟩⟩,⟨⟨Z309,Z3823,Z309,Z309⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5613,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),Z6544,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u49 Z2910 49),(R Z7319 u75 75),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u9 Z524 9),Z4904,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1556 96),Z5805,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2239 u75 75),Z6787,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3100,Z7446,Z3100,Z3100⟩⟩,⟨⟨(R Z772 u75 75),Z5267,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1761,Z6020,Z1761,Z1761⟩,⟨(R u112 Z2389 112),Z6946,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3320,Z7595,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z183,Z3642,Z183,Z183⟩,⟨Z1039,Z5490,Z1039,Z1039⟩,⟨Z1936,Z6362,Z1936,Z1936⟩,⟨Z2679,Z7135,Z2679,Z2679⟩⟩,⟨⟨Z346,Z3855,Z346,Z346⟩,⟨(R u89 Z1340 89),Z5683,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u9 Z2102 9),(R Z6612 u118 118),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2986,(R (R (R Z7342 u21 21) u75 75) u85 85),Z2986,Z2986⟩⟩,⟨⟨Z622,Z4978,Z622,Z622⟩,⟨(R u96 Z1602 96),Z5828,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),(R (R Z6823 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3130,Z7473,Z3130,Z3130⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5334,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1808,Z6074,Z1808,Z1808⟩,⟨(R u112 Z2433 112),Z7003,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3373,(R (R Z7649 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3703,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5531,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1975 u118 118),Z6424,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2749,Z7155,Z2749,Z2749⟩⟩,⟨⟨Z385,Z3876,Z385,Z385⟩,⟨(R Z1411 u75 75),Z5731,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2166 74),Z6704,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3009,(R Z7395 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z664,Z5071,Z664,Z664⟩,⟨(R u96 Z1648 96),Z5861,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2331,Z6862,Z2331,Z2331⟩,⟨Z3163,(R (R Z7504 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨(R Z934 u81 81),Z5373,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1839,(R (R Z6122 u21 21) u85 85),Z1839,Z1839⟩,⟨(R u112 Z2478 112),(R Z7061 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3432,(R (R Z7667 u21 21) u85 85),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3500,(R Z7798 u118 118),(R u65 Z67 65)⟩,⟨Z989,Z5414,Z989,Z989⟩,⟨Z1867,(R (R (R Z6245 u21 21) u75 75) u85 85),Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5574,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),(R (R (R Z6473 u21 21) u85 85) u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2852,(R Z7305 u75 75),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z505 74),Z4812,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 Z1505 89),Z5784,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2209,(R Z6766 u75 75),Z2209,Z2209⟩,⟨Z3066,Z7421,Z3066,Z3066⟩⟩,⟨⟨Z721,Z5221,Z721,Z721⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5960,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2360 48),(R Z6924 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3260,(R (R Z7569 u21 21) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨Z1022,Z5464,Z1022,Z1022⟩,⟨Z1911,(R (R Z6304 u21 21) u85 85),Z1911,Z1911⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7110 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3828,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5634,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6564,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2950,(R (R Z7327 u75 75) u118 118),Z2950,Z2950⟩⟩,⟨⟨(R Z537 u3 3),Z4920,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1560 96),Z5811,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),Z6792,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,Z7452,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5288,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z6042,Z1770,Z1770⟩,⟨(R u48 Z2404 48),Z6963,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3331,Z7609,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z187,Z3649,Z187,Z187⟩,⟨Z1108,Z5500,Z1108,Z1108⟩,⟨Z1950,Z6380,Z1950,Z1950⟩,⟨(R u49 Z2686 49),(R Z7140 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z350,Z3859,Z350,Z350⟩,⟨(R u74 Z1349 74),Z5694,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6632,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2991,(R Z7360 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u9 Z630 9),Z5028,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1606 96),Z5834,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2303,(R (R Z6828 u21 21) u85 85),Z2303,Z2303⟩,⟨Z3140,(R Z7482 u118 118),Z3140,Z3140⟩⟩,⟨⟨Z921,Z5338,Z921,Z921⟩,⟨Z1813,Z6092,Z1813,Z1813⟩,⟨(R u112 Z2437 112),Z7019,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3382,(R (R Z7653 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z262,Z3712,Z262,Z262⟩,⟨(R u55 Z1167 55),Z5541,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1989 55),Z6444,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2756 u50 50),Z7162,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z395,Z3885,Z395,Z395⟩,⟨(R u32 Z1432 32),Z5746,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,Z6724,Z2170,Z2170⟩,⟨(R Z3021 u51 51),(R (R Z7399 u21 21) u85 85),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z669 u73 73),Z5137,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1652 96),Z5865,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2336,Z6868,Z2336,Z2336⟩,⟨Z3181,(R (R Z7509 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5378,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1846,Z6132,Z1846,Z1846⟩,⟨(R u112 Z2482 112),(R Z7066 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,(R (R Z7672 u21 21) u85 85),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R (R Z7679 u21 21) u85 85) u118 118),(R u65 Z20 65)⟩,⟨Z968,Z5391,Z968,Z968⟩,⟨Z1852,(R Z6150 u118 118),Z1852,Z1852⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7072,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3759,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5550,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2004,(R (R Z6457 u21 21) u85 85),Z2004,Z2004⟩,⟨(R u55 Z2796 55),Z7171,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4716,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1450 96),Z5758,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2178 74),(R (R Z6736 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3035,(R Z7406 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R Z693 u10 10),Z5164,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1658 96),Z5871,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2341,Z6887,Z2341,Z2341⟩,⟨Z3207,Z7533,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3509,Z7816,(R u65 Z115 65)⟩,⟨Z999,Z5423,Z999,Z999⟩,⟨Z1873,(R Z6264 u75 75),Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z7092,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z295,Z3800,Z295,Z295⟩,⟨(R u96 Z1238 96),Z5583,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7311 u75 75),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4848,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1533 32),Z5792,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2226,(R Z6772 u75 75),Z2226,Z2226⟩,⟨Z3078,(R (R Z7427 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z741,Z5249,Z741,Z741⟩,⟨Z1753,(R (R Z5984 u21 21) u85 85),Z1753,Z1753⟩,⟨(R u112 Z2376 112),(R Z6930 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7575 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3620,Z172,Z172⟩,⟨Z1028,Z5478,Z1028,Z1028⟩,⟨Z1923,Z6328,Z1923,Z1923⟩,⟨Z2664,(R (R Z7116 u21 21) u85 85),Z2664,Z2664⟩⟩,⟨⟨Z333,Z3845,Z333,Z333⟩,⟨(R (R Z1330 u10 10) u25 25),Z5652,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2083,(R Z6584 u118 118),Z2083,Z2083⟩,⟨Z2959,(R (R (R Z7334 u21 21) u75 75) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R Z591 u10 10),Z4930,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1578 32),Z5816,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z6809,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3112,Z7459,Z3112,Z3112⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5308,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6053 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,Z7631,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z192,Z3660,Z192,Z192⟩,⟨Z1121,Z5505,Z1121,Z1121⟩,⟨Z1959,Z6400,Z1959,Z1959⟩,⟨(R u113 Z2724 113),Z7146,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z366,Z3864,Z366,Z366⟩,⟨(R Z1383 u25 25),Z5704,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2150,(R Z6656 u118 118),Z2150,Z2150⟩,⟨(R Z2996 u121 121),(R Z7374 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z648,Z5056,Z648,Z648⟩,⟨(R u32 Z1636 32),Z5849,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2315,Z6850,Z2315,Z2315⟩,⟨Z3151,Z7491,Z3151,Z3151⟩⟩,⟨⟨Z926,Z5357,Z926,Z926⟩,⟨Z1819,Z6114,Z1819,Z1819⟩,⟨(R u48 Z2471 48),(R Z7053 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3392,(R (R Z7659 u21 21) u85 85),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7686 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z972,Z5403,Z972,Z972⟩,⟨Z1858,Z6160,Z1858,Z1858⟩,⟨(R u113 Z2511 113),Z7076,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3763,Z281,Z281⟩,⟨(R u32 Z1206 32),Z5557,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,(R (R Z6464 u21 21) u85 85),Z2016,Z2016⟩,⟨(R u55 (R Z2809 u51 51) 55),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R u74 Z497 74),Z4742,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1457 96),Z5765,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6741,Z2189,Z2189⟩,⟨(R Z3047 u121 121),(R (R Z7411 u21 21) u85 85),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u74 Z702 74),Z5187,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5922,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2345,(R Z6896 u118 118),Z2345,Z2345⟩,⟨(R u55 Z3222 55),Z7544,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,Z7822,(R u65 Z127 65)⟩,⟨Z1014,Z5434,Z1014,Z1014⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6276 u75 75) u118 118),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2617 113),Z7098,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z299,Z3816,Z299,Z299⟩,⟨(R u96 Z1245 96),Z5597,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6536,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2901 49),(R (R Z7315 u75 75) u118 118),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z518,Z4900,Z518,Z518⟩,⟨(R u96 Z1547 96),Z5800,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2236,(R (R Z6781 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3092,(R (R Z7432 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z748,Z5263,Z748,Z748⟩,⟨Z1757,Z6004,Z1757,Z1757⟩,⟨(R u112 Z2386 112),Z6940,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7589,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z176,Z3637,Z176,Z176⟩,⟨Z1036,Z5484,Z1036,Z1036⟩,⟨Z1931,Z6348,Z1931,Z1931⟩,⟨Z2676,Z7130,Z2676,Z2676⟩⟩,⟨⟨Z343,Z3850,Z343,Z343⟩,⟨(R u89 Z1337 89),Z5678,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u9 Z2093 9),Z6604,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2968 u50 50),(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z618,Z4948,Z618,Z618⟩,⟨(R u96 Z1599 96),Z5825,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3121,(R Z7469 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z894,Z5326,Z894,Z894⟩,⟨Z1799,Z6064,Z1799,Z1799⟩,⟨(R u112 Z2430 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3357,(R (R Z7645 u21 21) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3668,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5524,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1972,Z6412,Z1972,Z1972⟩,⟨Z2743,Z7151,Z2743,Z2743⟩⟩,⟨⟨Z380,Z3870,Z380,Z380⟩,⟨(R u89 Z1397 89),Z5721,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2162 u10 10),(R Z6680 u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3000,(R (R Z7378 u75 75) u118 118),Z3000,Z3000⟩⟩,⟨⟨Z658,Z5064,Z658,Z658⟩,⟨(R u96 Z1645 96),Z5857,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2327,Z6856,Z2327,Z2327⟩,⟨(R Z3156 u121 121),Z7500,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z931 u81 81),Z5363,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1828,Z6119,Z1828,Z1828⟩,⟨(R u112 Z2475 112),(R Z7058 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3399,(R (R Z7664 u21 21) u85 85),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7782 u118 118),(R u65 Z64 65)⟩,⟨(R Z985 u81 81),Z5409,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1864,(R Z6236 u75 75),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z7081,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3769,Z286,Z286⟩,⟨(R u32 Z1216 32),Z5564,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R (R Z6468 u21 21) u85 85),Z2025,Z2025⟩,⟨(R u55 Z2841 55),(R Z7301 u75 75),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R u74 Z502 74),Z4775,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 Z1498 89),Z5776,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2205,Z6746,Z2205,Z2205⟩,⟨Z3052,Z7417,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z714 74),Z5202,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5946,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2350 48),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3249,Z7556,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z158,Z3572,Z7832,Z158⟩,⟨Z1018,Z5460,Z1018,Z1018⟩,⟨Z1901,Z6300,Z1901,Z1901⟩,⟨Z2646,Z7106,Z2646,Z2646⟩⟩,⟨⟨Z310,Z3824,Z310,Z310⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5621,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z6548,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R (R (R Z7320 u21 21) u75 75) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u9 Z525 9),Z4912,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1557 96),Z5807,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2240 u75 75),(R Z6788 u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3101,Z7447,Z3101,Z3101⟩⟩,⟨⟨(R Z773 u75 75),Z5274,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1762,Z6024,Z1762,Z1762⟩,⟨(R u112 Z2390 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3322,Z7596,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z184,Z3644,Z184,Z184⟩,⟨Z1040,Z5492,Z1040,Z1040⟩,⟨Z1941,Z6364,Z1941,Z1941⟩,⟨Z2680,Z7136,Z2680,Z2680⟩⟩,⟨⟨Z347,Z3856,Z347,Z347⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5684,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2104 u33 33),Z6620,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2988,(R Z7353 u75 75),Z2988,Z2988⟩⟩,⟨⟨(R u9 Z624 9),Z4993,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1603 96),Z5831,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3131,Z7477,Z3131,Z3131⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5335,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1809,Z6076,Z1809,Z1809⟩,⟨(R u112 Z2434 112),Z7006,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3375,(R (R Z7650 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3704,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1147 u118 118),Z5534,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1976 u118 118),Z6428,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2750,Z7156,Z2750,Z2750⟩⟩,⟨⟨Z389,Z3878,Z389,Z389⟩,⟨(R u32 Z1420 32),Z5734,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z6708,Z2167,Z2167⟩,⟨Z3015,(R Z7396 u75 75),Z3015,Z3015⟩⟩,⟨⟨(R Z665 u73 73),Z5072,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1649 96),Z5862,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2332,Z6863,Z2332,Z2332⟩,⟨Z3166,(R (R Z7505 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z936,Z5374,Z936,Z936⟩,⟨Z1843,(R (R Z6123 u21 21) u85 85),Z1843,Z1843⟩,⟨(R u112 Z2479 112),(R Z7062 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3433,(R (R (R Z7668 u21 21) u85 85) u118 118),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3501,Z7806,(R u65 Z68 65)⟩,⟨Z990,Z5415,Z990,Z990⟩,⟨Z1868,(R (R (R Z6246 u21 21) u75 75) u85 85),Z1868,Z1868⟩,⟨(R u113 Z2557 113),Z7087,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z291,Z3793,Z291,Z291⟩,⟨(R u96 Z1229 96),Z5576,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),(R (R (R Z6476 u21 21) u85 85) u118 118),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2866,(R Z7306 u75 75),Z2866,Z2866⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4822,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1511 89),Z5785,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2214,(R (R (R Z6767 u21 21) u75 75) u85 85),Z2214,Z2214⟩,⟨Z3067,Z7422,Z3067,Z3067⟩⟩,⟨⟨Z724,Z5227,Z724,Z724⟩,⟨Z1749,(R Z5968 u75 75),Z1749,Z1749⟩,⟨(R u48 Z2361 48),(R Z6925 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3261 u119 119),(R (R Z7570 u21 21) u85 85),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3616,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1023,Z5473,Z1023,Z1023⟩,⟨Z1918,Z6310,Z1918,Z1918⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7111 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z3829,Z329,Z329⟩,⟨Z1307,Z5643,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6568,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2952,(R Z7329 u75 75),Z2952,Z2952⟩⟩,⟨⟨Z565,Z4921,Z565,Z565⟩,⟨(R u96 Z1561 96),Z5812,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),(R (R Z6794 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3106,Z7454,Z3106,Z3106⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5291,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6044,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z6969,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3333,Z7610,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z188,Z3651,Z188,Z188⟩,⟨Z1112,Z5501,Z1112,Z1112⟩,⟨Z1951,(R Z6384 u118 118),Z1951,Z1951⟩,⟨(R u49 Z2687 49),Z7142,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z351,Z3860,Z351,Z351⟩,⟨(R u74 Z1350 74),Z5695,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6636 u118 118),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2992,(R Z7361 u75 75),Z2992,Z2992⟩⟩,⟨⟨(R u9 Z631 9),Z5051,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1607 96),Z5835,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2310,Z6840,Z2310,Z2310⟩,⟨Z3141,Z7486,Z3141,Z3141⟩⟩,⟨⟨Z922,Z5339,Z922,Z922⟩,⟨Z1814,Z6096,Z1814,Z1814⟩,⟨(R u48 Z2457 48),Z7020,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3384,(R (R Z7654 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1180,Z5543,Z1180,Z1180⟩,⟨Z1990,Z6448,Z1990,Z1990⟩,⟨(R Z2757 u50 50),(R Z7164 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z401,Z4392,Z401,Z401⟩,⟨(R u96 Z1440 96),Z5747,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2171 74),(R Z6732 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3023 u51 51),Z7401,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z670 u73 73),Z5143,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1654 96),Z5866,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2337,Z6881,Z2337,Z2337⟩,⟨Z3184,(R (R Z7510 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5381,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1847,Z6136,Z1847,Z1847⟩,⟨(R u112 Z2484 112),(R Z7067 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3451,(R (R (R Z7673 u21 21) u85 85) u118 118),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R (R Z7680 u21 21) u85 85) u118 118),(R u65 Z23 65)⟩,⟨Z969,Z5393,Z969,Z969⟩,⟨Z1854,(R Z6151 u118 118),Z1854,Z1854⟩,⟨(R u113 Z2506 113),Z7073,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3760,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1199 u119 119),Z5551,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2007,(R (R Z6460 u21 21) u85 85),Z2007,Z2007⟩,⟨(R u55 Z2797 55),Z7172,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4720,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1451 96),Z5759,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2180 74),Z6738,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3044,Z7408,Z3044,Z3044⟩⟩,⟨⟨(R Z694 u10 10),Z5179,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5872,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2342,(R (R Z6889 u21 21) u85 85),Z2342,Z2342⟩,⟨(R Z3208 u118 118),(R Z7534 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,Z7817,(R u65 Z117 65)⟩,⟨Z1002,Z5427,Z1002,Z1002⟩,⟨Z1874,(R Z6268 u75 75),Z1874,Z1874⟩,⟨(R u113 Z2605 113),Z7094,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z3810,Z296,Z296⟩,⟨(R u96 Z1241 96),Z5584,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),(R Z7312 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u9 Z513 9),Z4865,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1534 32),Z5793,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2227,(R Z6777 u75 75),Z2227,Z2227⟩,⟨Z3080,(R (R Z7428 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z742,Z5252,Z742,Z742⟩,⟨Z1754,Z5992,Z1754,Z1754⟩,⟨(R u112 Z2377 112),(R Z6931 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7576 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3632,Z173,Z173⟩,⟨Z1030,Z5479,Z1030,Z1030⟩,⟨Z1924,(R Z6332 u118 118),Z1924,Z1924⟩,⟨Z2668,(R (R Z7117 u21 21) u85 85),Z2668,Z2668⟩⟩,⟨⟨Z334,Z3847,Z334,Z334⟩,⟨(R Z1333 u10 10),Z5668,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z6592,Z2084,Z2084⟩,⟨Z2962,(R (R (R Z7335 u21 21) u75 75) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z605 74),Z4934,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1580 32),Z5819,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6811,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,Z7460,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5309,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,(R (R Z6054 u21 21) u85 85),Z1796,Z1796⟩,⟨(R u48 Z2411 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,Z7632,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z193,Z3661,Z193,Z193⟩,⟨Z1133,Z5506,Z1133,Z1133⟩,⟨Z1963,(R (R Z6401 u21 21) u85 85),Z1963,Z1963⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R Z7147 u118 118),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z377,Z3866,Z377,Z377⟩,⟨(R u89 Z1388 89),Z5706,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2153,Z6664,Z2153,Z2153⟩,⟨(R Z2997 u121 121),(R Z7375 u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z652,Z5058,Z652,Z652⟩,⟨(R u32 Z1642 32),Z5850,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2317,Z6853,Z2317,Z2317⟩,⟨(R Z3152 u121 121),Z7492,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z927,Z5359,Z927,Z927⟩,⟨Z1821,Z6116,Z1821,Z1821⟩,⟨(R u112 Z2472 112),(R Z7054 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,(R (R Z7660 u21 21) u85 85),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3489,(R (R Z7687 u21 21) u85 85),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z979,Z5404,Z979,Z979⟩,⟨Z1859,Z6164,Z1859,Z1859⟩,⟨(R u113 Z2513 113),(R Z7077 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,Z3764,Z282,Z282⟩,⟨(R u32 Z1209 32),Z5560,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,(R (R Z6465 u21 21) u85 85),Z2018,Z2018⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7297 u75 75),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u74 Z498 74),Z4751,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1458 96),Z5766,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2198,Z6742,Z2198,Z2198⟩,⟨(R Z3048 u121 121),Z7413,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 Z703 74),Z5189,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1712,Z5930,Z1712,Z1712⟩,⟨Z2346,Z6898,Z2346,Z2346⟩,⟨(R u55 Z3225 55),Z7545,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,(R Z7825 u118 118),(R u65 Z130 65)⟩,⟨Z1015,Z5453,Z1015,Z1015⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6284 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2626 u119 119),Z7099,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z300,Z3820,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5604,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z6540,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2904 49),(R Z7317 u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z519,Z4901,Z519,Z519⟩,⟨(R u96 Z1548 96),Z5801,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2237 u75 75),Z6784,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3093,(R (R Z7433 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨Z765,Z5264,Z765,Z765⟩,⟨Z1759,Z6008,Z1759,Z1759⟩,⟨(R u112 Z2387 112),(R Z6941 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7591,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3639,Z177,Z177⟩,⟨Z1037,Z5486,Z1037,Z1037⟩,⟨Z1932,(R (R Z6353 u21 21) u85 85),Z1932,Z1932⟩,⟨Z2677,Z7131,Z2677,Z2677⟩⟩,⟨⟨Z344,Z3852,Z344,Z344⟩,⟨(R u89 Z1338 89),Z5679,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2096 9),Z6608,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2970 u50 50),(R (R (R Z7340 u21 21) u75 75) u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u9 Z619 9),Z4957,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1600 96),Z5826,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3126,Z7471,Z3126,Z3126⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5330,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1800,Z6068,Z1800,Z1800⟩,⟨(R u112 Z2431 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3359,(R (R Z7646 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3670,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5526,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1973 u118 118),Z6416,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2744,Z7152,Z2744,Z2744⟩⟩,⟨⟨Z382,Z3874,Z382,Z382⟩,⟨(R u89 Z1399 89),Z5723,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2164,(R Z6684 u118 118),Z2164,Z2164⟩,⟨Z3005,(R Z7382 u75 75),Z3005,Z3005⟩⟩,⟨⟨Z659,Z5068,Z659,Z659⟩,⟨(R u96 Z1646 96),Z5858,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2328,Z6857,Z2328,Z2328⟩,⟨(R Z3157 u121 121),(R (R Z7502 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z932 u81 81),Z5369,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1834,Z6120,Z1834,Z1834⟩,⟨(R u112 Z2476 112),(R Z7059 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3422,(R (R Z7665 u21 21) u85 85),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3496,Z7784,(R u65 Z65 65)⟩,⟨(R Z986 u81 81),Z5412,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1865,(R Z6240 u75 75),Z1865,Z1865⟩,⟨(R u113 Z2551 113),(R (R Z7083 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,Z3771,Z287,Z287⟩,⟨(R u32 Z1218 32),Z5565,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2026 u119 119),(R (R Z6469 u21 21) u85 85),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 Z2843 55),(R (R Z7302 u75 75) u118 118),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u74 Z503 74),Z4793,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u89 Z1499 89),Z5778,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2207,Z6747,Z2207,Z2207⟩,⟨Z3054,(R Z7418 u118 118),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z715 74),Z5208,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5950,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2351 48),(R Z6922 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3258 u119 119),(R Z7560 u118 118),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z159,Z3613,(R Z7846 u118 118),Z159⟩,⟨Z1019,Z5462,Z1019,Z1019⟩,⟨Z1905,(R (R Z6301 u21 21) u85 85),Z1905,Z1905⟩,⟨Z2647,(R (R Z7108 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z320,Z3825,Z320,Z320⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5624,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),(R Z6552 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2947,(R Z7322 u75 75),Z2947,Z2947⟩⟩,⟨⟨(R u9 Z528 9),Z4916,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1558 96),Z5808,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2241 u75 75),Z6790,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3103,Z7450,Z3103,Z3103⟩⟩,⟨⟨Z774,Z5283,Z774,Z774⟩,⟨Z1763,Z6028,Z1763,Z1763⟩,⟨(R u48 Z2402 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3326,Z7597,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z185,Z3645,Z185,Z185⟩,⟨Z1041,Z5495,Z1041,Z1041⟩,⟨Z1943,Z6372,Z1943,Z1943⟩,⟨Z2681,Z7138,Z2681,Z2681⟩⟩,⟨⟨Z348,Z3857,Z348,Z348⟩,⟨(R u89 Z1342 89),Z5686,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2110,Z6624,Z2110,Z2110⟩,⟨Z2989,(R Z7354 u75 75),Z2989,Z2989⟩⟩,⟨⟨(R u9 Z625 9),Z5001,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1604 96),Z5832,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3135,Z7478,Z3135,Z3135⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5336,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1811,Z6080,Z1811,Z1811⟩,⟨(R u112 Z2435 112),Z7007,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3378,(R (R Z7651 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z1148,Z5538,Z1148,Z1148⟩,⟨Z1977,(R Z6432 u118 118),Z1977,Z1977⟩,⟨Z2754,Z7157,Z2754,Z2754⟩⟩,⟨⟨Z391,Z3880,Z391,Z391⟩,⟨(R u32 Z1426 32),Z5739,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,Z6712,Z2168,Z2168⟩,⟨Z3018,(R Z7397 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R Z666 u73 73),Z5093,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1650 96),Z5863,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2333,Z6866,Z2333,Z2333⟩,⟨Z3167,(R (R Z7506 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z941,Z5376,Z941,Z941⟩,⟨Z1844,(R (R Z6124 u21 21) u85 85),Z1844,Z1844⟩,⟨(R u112 Z2480 112),(R (R Z7063 u75 75) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3434,(R (R Z7670 u21 21) u85 85),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3503,Z7807,(R u74 (R u65 Z69 65) 74)⟩,⟨Z991,Z5416,Z991,Z991⟩,⟨Z1869,(R (R (R Z6247 u21 21) u75 75) u85 85),Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z7088,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨(R u96 Z1232 96),Z5579,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2885,(R Z7307 u75 75),Z2885,Z2885⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4829,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5786,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2217,(R Z6769 u75 75),Z2217,Z2217⟩,⟨Z3074,(R (R Z7424 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨Z735,Z5231,Z735,Z735⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨(R u48 Z2362 48),(R Z6926 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3262 u119 119),(R (R Z7571 u21 21) u85 85),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3617,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1024,Z5474,Z1024,Z1024⟩,⟨Z1919,Z6312,Z1919,Z1919⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7112 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z330,Z3830,Z330,Z330⟩,⟨Z1322,Z5647,Z1322,Z1322⟩,⟨(R u112 Z2073 112),Z6572,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2953,(R Z7330 u75 75),Z2953,Z2953⟩⟩,⟨⟨Z574,Z4924,Z574,Z574⟩,⟨(R u32 Z1575 32),Z5813,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2254 48),Z6797,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,Z7455,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5303,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6046,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2407 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,Z7611,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z189,Z3654,Z189,Z189⟩,⟨Z1113,Z5502,Z1113,Z1113⟩,⟨Z1954,Z6392,Z1954,Z1954⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7143,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z352,Z3861,Z352,Z352⟩,⟨(R u74 Z1353 74),Z5697,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6644,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2993 u121 121),(R Z7362 u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z634,Z5053,Z634,Z634⟩,⟨(R u96 Z1608 96),Z5836,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2312,Z6841,Z2312,Z2312⟩,⟨Z3145,Z7487,Z3145,Z3145⟩⟩,⟨⟨Z923,Z5351,Z923,Z923⟩,⟨Z1815,Z6100,Z1815,Z1815⟩,⟨(R u48 Z2461 48),Z7025,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3385,(R (R (R Z7655 u21 21) u85 85) u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z267,Z3733,Z267,Z267⟩,⟨(R Z1195 u85 85),Z5547,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u55 Z1991 55),(R (R Z6453 u21 21) u85 85),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2759 u50 50),(R Z7165 u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z403,Z4512,Z403,Z403⟩,⟨(R u96 Z1444 96),Z5748,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2172 74),Z6733,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3025 u51 51),Z7402,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z671,Z5146,Z671,Z671⟩,⟨(R u96 Z1655 96),Z5868,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2338,Z6882,Z2338,Z2338⟩,⟨Z3191,(R (R Z7511 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5386,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1848,Z6140,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z7068,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3452,(R (R Z7675 u21 21) u85 85),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R (R Z7681 u21 21) u85 85) u118 118),(R u65 Z24 65)⟩,⟨Z970,Z5394,Z970,Z970⟩,⟨Z1856,(R Z6152 u118 118),Z1856,Z1856⟩,⟨(R u113 Z2507 113),Z7074,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3761,Z276,Z276⟩,⟨(R (R Z1200 u85 85) u119 119),Z5555,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2010,(R (R Z6461 u21 21) u85 85),Z2010,Z2010⟩,⟨(R u55 Z2807 55),(R Z7293 u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4724,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1452 96),Z5760,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2182 74),Z6739,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3045,Z7409,Z3045,Z3045⟩⟩,⟨⟨Z695,Z5183,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5906 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2343,Z6892,Z2343,Z2343⟩,⟨(R Z3210 u118 118),Z7536,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,Z7820,(R u65 Z118 65)⟩,⟨Z1005,Z5429,Z1005,Z1005⟩,⟨(R Z1892 u33 33),(R Z6270 u75 75),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2615 113),(R (R Z7095 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z297,Z3811,Z297,Z297⟩,⟨(R u96 Z1242 96),Z5585,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2895 49),(R Z7313 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 Z515 9),Z4874,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1535 32),Z5794,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,(R Z6778 u75 75),Z2229,Z2229⟩,⟨Z3086,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z743,Z5255,Z743,Z743⟩,⟨Z1755,Z5996,Z1755,Z1755⟩,⟨(R u112 Z2378 112),Z6932,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7577 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z174,Z3633,Z174,Z174⟩,⟨Z1031,Z5480,Z1031,Z1031⟩,⟨Z1927,Z6340,Z1927,Z1927⟩,⟨Z2670,Z7128,Z2670,Z2670⟩⟩,⟨⟨Z336,Z3848,Z336,Z336⟩,⟨(R u89 Z1335 89),Z5669,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u9 Z2087 9),Z6596,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2965,(R (R (R Z7336 u21 21) u75 75) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z606 74),Z4935,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1581 32),Z5823,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),Z6816,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3117,Z7467,Z3117,Z3117⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5312,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1797,(R (R Z6056 u21 21) u85 85),Z1797,Z1797⟩,⟨(R u112 Z2428 112),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,(R (R Z7643 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3663,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z5508,Z1138,Z1138⟩,⟨Z1968,(R (R Z6402 u21 21) u85 85),Z1968,Z1968⟩,⟨Z2736,Z7149,Z2736,Z2736⟩⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,⟨(R u89 Z1390 89),Z5707,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2158 u10 10),Z6668,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2998,(R Z7376 u75 75),Z2998,Z2998⟩⟩,⟨⟨Z653,Z5060,Z653,Z653⟩,⟨(R u96 Z1643 96),Z5852,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2318,Z6854,Z2318,Z2318⟩,⟨(R Z3153 u121 121),(R Z7496 u118 118),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z928,Z5360,Z928,Z928⟩,⟨Z1822,Z6117,Z1822,Z1822⟩,⟨(R u112 Z2473 112),(R Z7055 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,(R (R Z7661 u21 21) u85 85),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3491,Z7735,(R u65 Z62 65)⟩,⟨(R Z983 u81 81),Z5405,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1860,Z6166,Z1860,Z1860⟩,⟨(R u113 Z2516 113),Z7079,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z283,Z3765,Z283,Z283⟩,⟨(R u32 Z1212 32),Z5562,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,(R (R Z6466 u21 21) u85 85),Z2021,Z2021⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7298 u75 75),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u74 Z500 74),Z4767,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1466,Z5767,Z1466,Z1466⟩,⟨Z2203,(R Z6743 u118 118),Z2203,Z2203⟩,⟨(R Z3049 u121 121),Z7414,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u74 Z704 74),Z5192,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1723,(R Z5934 u118 118),Z1723,Z1723⟩,⟨Z2347,Z6899,Z2347,Z2347⟩,⟨(R u55 Z3229 55),(R Z7552 u118 118),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3564,Z7830,(R Z139 u75 75)⟩,⟨Z1016,Z5455,Z1016,Z1016⟩,⟨Z1899,(R Z6288 u75 75),Z1899,Z1899⟩,⟨Z2628,(R Z7102 u118 118),Z2628,Z2628⟩⟩,⟨⟨Z308,Z3821,Z308,Z308⟩,⟨(R u89 Z1281 89),Z5608,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2058 112),Z6542,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2907 49),(R Z7318 u75 75),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z522,Z4903,Z522,Z522⟩,⟨(R u96 Z1549 96),Z5803,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2238 u75 75),Z6786,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3099,Z7444,Z3099,Z3099⟩⟩,⟨⟨(R Z771 u75 75),Z5266,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1760,(R Z6012 u118 118),Z1760,Z1760⟩,⟨(R u112 Z2388 112),Z6945,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3318,(R Z7592 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z180,Z3641,Z180,Z180⟩,⟨Z1038,Z5487,Z1038,Z1038⟩,⟨Z1934,(R (R Z6356 u21 21) u85 85),Z1934,Z1934⟩,⟨Z2678,Z7134,Z2678,Z2678⟩⟩,⟨⟨Z345,Z3854,Z345,Z345⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5681,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2099 9),(R Z6610 u118 118),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2971 u50 50),(R (R (R Z7341 u21 21) u75 75) u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z621,Z4973,Z621,Z621⟩,⟨(R u96 Z1601 96),Z5827,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3127,Z7472,Z3127,Z3127⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5332,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1801,Z6072,Z1801,Z1801⟩,⟨(R u112 Z2432 112),Z7002,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3372,(R (R (R Z7647 u21 21) u85 85) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3672,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5529,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z6420,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2748,(R Z7153 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z383,Z3875,Z383,Z383⟩,⟨(R u89 Z1401 89),Z5728,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2165,(R Z6688 u118 118),Z2165,Z2165⟩,⟨Z3006,(R (R Z7391 u75 75) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z660,Z5070,Z660,Z660⟩,⟨(R u96 Z1647 96),Z5859,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2330,Z6861,Z2330,Z2330⟩,⟨Z3158,(R (R Z7503 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z933 u81 81),Z5370,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1837,(R (R Z6121 u21 21) u85 85),Z1837,Z1837⟩,⟨(R u112 Z2477 112),(R Z7060 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3427,(R (R Z7666 u21 21) u85 85),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3498,Z7786,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z988 u81 81),Z5413,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1866,(R Z6244 u75 75),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z7085,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z288,Z3773,Z288,Z288⟩,⟨(R u32 Z1219 32),Z5573,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),(R (R Z6472 u21 21) u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2844 55),(R Z7304 u75 75),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨(R u74 Z504 74),Z4795,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 Z1504 89),Z5779,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2208,(R Z6765 u75 75),Z2208,Z2208⟩,⟨Z3056,Z7420,Z3056,Z3056⟩⟩,⟨⟨(R u74 Z716 74),Z5213,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5956,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2352 48),(R Z6923 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3259 u119 119),(R (R Z7568 u21 21) u85 85),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z160,Z3614,Z7852,Z160⟩,⟨Z1021,Z5463,Z1021,Z1021⟩,⟨Z1906,(R (R Z6302 u21 21) u85 85),Z1906,Z1906⟩,⟨Z2648,(R (R Z7109 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3827,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5628,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6560,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2949,(R Z7324 u75 75),Z2949,Z2949⟩⟩,⟨⟨Z531,Z4919,Z531,Z531⟩,⟨(R u96 Z1559 96),Z5809,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),Z6791,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3104,Z7451,Z3104,Z3104⟩⟩,⟨⟨(R Z775 u75 75),Z5284,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1765,(R Z6040 u75 75),Z1765,Z1765⟩,⟨(R u48 Z2403 48),Z6962,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3328,(R Z7607 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z186,Z3647,Z186,Z186⟩,⟨Z1095,Z5499,Z1095,Z1095⟩,⟨Z1948,Z6376,Z1948,Z1948⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7139,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z349,Z3858,Z349,Z349⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5692,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2130 u121 121),Z6628,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2990,(R Z7359 u75 75),Z2990,Z2990⟩⟩,⟨⟨Z628,Z5027,Z628,Z628⟩,⟨(R u96 Z1605 96),Z5833,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,(R (R Z6827 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3139,(R Z7481 u118 118),Z3139,Z3139⟩⟩,⟨⟨Z920,Z5337,Z920,Z920⟩,⟨Z1812,(R Z6084 u118 118),Z1812,Z1812⟩,⟨(R u112 Z2436 112),Z7016,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3380,(R (R Z7652 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z261,Z3710,Z261,Z261⟩,⟨(R u55 Z1166 55),Z5540,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u55 Z1980 55),Z6440,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R Z2755 u50 50),Z7161,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨(R u32 Z1431 32),Z5743,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2169 74),(R (R Z6719 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3020 u51 51),Z7398,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z667 u73 73),Z5101,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),Z5864,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2334,Z6867,Z2334,Z2334⟩,⟨Z3176,(R (R (R Z7507 u21 21) u85 85) u118 118),Z3176,Z3176⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5377,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1845,Z6130,Z1845,Z1845⟩,⟨(R u112 Z2481 112),(R Z7065 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,(R (R Z7671 u21 21) u85 85),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3505,(R Z7811 u118 118),(R u74 (R u65 Z70 65) 74)⟩,⟨Z992,Z5417,Z992,Z992⟩,⟨Z1870,(R (R (R Z6248 u21 21) u75 75) u85 85),Z1870,Z1870⟩,⟨(R Z2574 u118 118),Z7089,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z293,Z3797,Z293,Z293⟩,⟨(R u96 Z1235 96),Z5581,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R (R Z7308 u21 21) u75 75) u85 85),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4843,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5787,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2218,(R Z6770 u75 75),Z2218,Z2218⟩,⟨Z3075,(R (R Z7425 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z738,Z5233,Z738,Z738⟩,⟨Z1751,(R (R Z5981 u21 21) u85 85),Z1751,Z1751⟩,⟨(R u48 Z2364 48),(R (R Z6927 u75 75) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R (R Z7572 u21 21) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3618,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1025,Z5476,Z1025,Z1025⟩,⟨Z1920,Z6316,Z1920,Z1920⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7113 u21 21) u85 85) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z331,Z3831,Z331,Z331⟩,⟨Z1325,Z5648,Z1325,Z1325⟩,⟨(R u112 Z2074 112),Z6576,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2956,(R Z7331 u75 75),Z2956,Z2956⟩⟩,⟨⟨(R Z588 u10 10),Z4925,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1576 32),Z5814,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z6800,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R Z7456 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5306,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6048,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2408 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z7613 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z190,Z3656,Z190,Z190⟩,⟨Z1114,Z5503,Z1114,Z1114⟩,⟨Z1955,Z6396,Z1955,Z1955⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7144,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z353,Z3862,Z353,Z353⟩,⟨Z1360,Z5698,Z1360,Z1360⟩,⟨Z2136,Z6648,Z2136,Z2136⟩,⟨(R Z2994 u121 121),(R Z7371 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z5054,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1627 32),Z5837,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2313,Z6846,Z2313,Z2313⟩,⟨Z3146,Z7488,Z3146,Z3146⟩⟩,⟨⟨Z924,Z5353,Z924,Z924⟩,⟨Z1817,(R Z6108 u75 75),Z1817,Z1817⟩,⟨(R u48 Z2462 48),Z7026,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3388,(R (R Z7657 u21 21) u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3741,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5548,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u55 Z1993 55),(R (R Z6454 u21 21) u85 85),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2789 55),(R Z7166 u118 118),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z404,Z4620,Z404,Z404⟩,⟨(R u96 Z1445 96),Z5749,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2176,Z6734,Z2176,Z2176⟩,⟨Z3031,Z7404,Z3031,Z3031⟩⟩,⟨⟨Z680,Z5147,Z680,Z680⟩,⟨(R u96 Z1656 96),Z5869,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2339,Z6883,Z2339,Z2339⟩,⟨(R Z3205 u118 118),Z7525,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5388,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1850,Z6148,Z1850,Z1850⟩,⟨(R u112 Z2487 112),Z7069,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3454,(R (R Z7676 u21 21) u85 85),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39797 ok39797)
