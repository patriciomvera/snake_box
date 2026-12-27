import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s12781 : Store4 := (node (node (node (node (node (lf 1122313) (lf 9445588753034933305504) (lf 3277139) (lf 1098968476817113124)) (node (lf 103914386186381) (lf 16577716439) (lf 91264968343585) (lf 1126035154961088582)) (node (lf 97318390292645) (lf 2031816) (lf 78069889138702) (lf 97318390292645)) (node (lf 3825655861) (lf 2089087) (lf 137447141326868) (lf 3825655861))) (node (node (lf 112161729937549) (lf 1486246156383649867) (lf 3260771) (lf 91264163282982)) (node (lf 1319065) (lf 1794139) (lf 6125012661583527231496) (lf 1319065)) (node (lf 25841409253391) (lf 202318730371152) (lf 78070829056014) (lf 25841409253391)) (node (lf 1531963) (lf 3350935) (lf 747682206042079258) (lf 1531963))) (node (node (lf 114908697043081) (lf 122059751022734) (lf 3375485) (lf 93463454973994)) (node (lf 100617059377319) (lf 14832853197) (lf 1125974681821265928) (lf 100617059377319)) (node (lf 11879702701) (lf 138555110105268) (lf 1107970178647539732) (lf 11879702701)) (node (lf 16845856923) (lf 3227941) (lf 1125984577425817626) (lf 16845856923))) (node (node (lf 14362787992) (lf 1744981) (lf 116561923440716) (lf 5503500356)) (node (lf 11342749833) (lf 17114587343) (lf 747674508655378444) (lf 11342749833)) (node (lf 16443220149) (lf 16712130777) (lf 1098969576328445972) (lf 16443220149)) (node (lf 12819325111) (lf 3522871) (lf 765702101170208804) (lf 12819325111)))) (node (node (node (lf 110512261243017) (lf 178126521466949) (lf 3490133) (lf 1107975676206137380)) (node (lf 990895282853224588) (lf 5973401625) (lf 93463991631905) (lf 1126034055449444426)) (node (lf 11611234469) (lf 16644636840) (lf 1098956382188765198) (lf 11611234469)) (node (lf 3825639449) (lf 17114783967) (lf 135247849734164) (lf 3825639449))) (node (node (lf 1216014783430770703) (lf 44535388921925) (lf 3457393) (lf 1107976775717650470)) (node (lf 160532187643941) (lf 67626072694811) (lf 9224065665972369047560) (lf 160532187643941)) (node (lf 11879702671) (lf 8255348851) (lf 1125977980356083726) (lf 11879702671)) (node (lf 16845873339) (lf 3178761) (lf 765696603746287642) (lf 16845873339))) (node (node (lf 679957) (lf 14027448521) (lf 116557896908816) (lf 93463991861290)) (node (lf 1384489) (lf 14832803997) (lf 76970511728652) (lf 1384489)) (node (lf 11879686289) (lf 65428660084791) (lf 90164517175316) (lf 11879686289)) (node (lf 12685107381) (lf 3211559) (lf 1125984577425915930) (lf 12685107381))) (node (node (lf 84628054252200188107194376) (lf 48933972254741) (lf 136353669906516) (lf 137447141359684)) (node (lf 1400875) (lf 1827037) (lf 76970512121868) (lf 1400875)) (node (lf 1499191) (lf 2056315) (lf 93463186325524) (lf 1499191)) (node (lf 12819292335) (lf 3227973) (lf 9076563786369625047076) (lf 12819292335)))) (node (node (node (lf 109962438312073) (lf 179226167328839) (lf 3539287) (lf 9224480012531250675748)) (node (lf 122606218076303) (lf 14564384969) (lf 639585919380340744) (lf 9224480056511715786868)) (node (lf 11879686309) (lf 2064588) (lf 693632413443768334) (lf 11879686309)) (node (lf 12416639145) (lf 1056889) (lf 6125057707475405668378) (lf 12416639145))) (node (node (lf 113261375783055) (lf 14832738445) (lf 3211639) (lf 91264968638502)) (node (lf 11544101029) (lf 122060556427418) (lf 9076545756577952743432) (lf 11544101029)) (node (lf 11745452175) (lf 8255332435) (lf 738675003700232212) (lf 11745452175)) (node (lf 12819325099) (lf 3293455) (lf 9076563780872066908186) (lf 12819325099))) (node (node (lf 3557007381) (lf 14027399313) (lf 116558433779736) (lf 1107978974740955178)) (node (lf 97318121824421) (lf 6376087639) (lf 1125976880844013580) (lf 97318121824421)) (node (lf 1523892) (lf 136905775308983) (lf 1098968476816801812) (lf 1523892)) (node (lf 12685058221) (lf 3457321) (lf 6272640672762163413028) (lf 12685058221))) (node (node (lf 972878685320454280) (lf 134155184308437) (lf 136354072559706) (lf 1126034055449444420)) (node (lf 1342130966965370923) (lf 1810641) (lf 76971317444620) (lf 1342130966965370923)) (node (lf 16577405111) (lf 138555311210682) (lf 1107978974740693012) (lf 16577405111)) (node (lf 17114325167) (lf 3211591) (lf 1098968476817063972) (lf 17114325167)))) (node (node (node (lf 95118293082253) (lf 14564270217) (lf 3514795) (lf 765703201621360678)) (node (lf 270361) (lf 14564368537) (lf 74771488473096) (lf 270361)) (node (lf 11611185293) (lf 2080974) (lf 765690006944956430) (lf 11611185293)) (node (lf 16711622837) (lf 2105593) (lf 6272640667264605274138) (lf 16711622837))) (node (node (lf 97316511015053) (lf 52232104534087) (lf 3449251) (lf 1098969576328806438)) (node (lf 30239724216359) (lf 6241869853) (lf 74772294189064) (lf 30239724216359)) (node (lf 1450033) (lf 139104933028021) (lf 84667093172244) (lf 1450033)) (node (lf 138001528610987) (lf 3522841) (lf 1098962979258925082) (lf 138001528610987))) (node (node (lf 46732801187861) (lf 63228026216531) (lf 116559507521576) (lf 1125993373518938154)) (node (lf 97318121808009) (lf 17114587355) (lf 738667310205927436) (lf 97318121808009)) (node (lf 11363716799950966136852) (lf 139654554370230) (lf 91264028819476) (lf 11363716799950966136852)) (node (lf 16980091053) (lf 3309867) (lf 747687703600218148) (lf 16980091053))) (node (node (lf 102265185861787) (lf 1761367) (lf 93461307203604) (lf 134148203888710)) (node (lf 12483657899) (lf 2105553) (lf 1107962482066604044) (lf 12483657899)) (node (lf 1499303) (lf 139105067245789) (lf 5503483924) (lf 1499303)) (node (lf 1564861) (lf 3162443) (lf 1098968476817080356) (lf 1564861))))) (node (node (node (node (lf 1188989886728962057) (lf 46734412161093) (lf 3293523) (lf 1107975676206071844)) (node (lf 121506572230797) (lf 135254830153943) (lf 91268122820646) (lf 134148203888714)) (node (lf 97318390292621) (lf 2031784) (lf 78070023356430) (lf 97318390292621)) (node (lf 3825655849) (lf 17114816759) (lf 5503533076) (lf 3825655849))) (node (node (lf 112161730035853) (lf 1486246157188956235) (lf 3309923) (lf 91264431718438)) (node (lf 1319057) (lf 67626341195851) (lf 6272586614173472079880) (lf 1319057)) (node (lf 97318524510351) (lf 202318730371120) (lf 78070292201486) (lf 97318524510351)) (node (lf 67623924883483) (lf 3482023) (lf 9002758790178584969242) (lf 67623924883483))) (node (node (lf 7674638256168252850312) (lf 5436465169) (lf 3416479) (lf 93463991844906)) (node (lf 11678318759) (lf 14832853149) (lf 693631310173995020) (lf 11678318759)) (node (lf 11879702697) (lf 136355885252788) (lf 1125984577425457172) (lf 11879702697)) (node (lf 9224227824150619963546) (lf 3309861) (lf 84667898871834) (lf 9224227824150619963546))) (node (node (lf 14362787998) (lf 64327135158341) (lf 119860592590926) (lf 135247849635908)) (node (lf 11879653513) (lf 14966972575) (lf 747674509460684812) (lf 11879653513)) (node (lf 16443154597) (lf 16712130745) (lf 1107976775717404692) (lf 16443154597)) (node (lf 12819325103) (lf 3440961) (lf 765702101572861988) (lf 12819325103)))) (node (node (node (lf 92369178460297) (lf 47834058006599) (lf 3539285) (lf 1125990074984054820)) (node (lf 10671579279) (lf 5973385289) (lf 93467146076202) (lf 1108019656671526994)) (node (lf 12684992683) (lf 8255266891) (lf 1125977980355641358) (lf 12684992683)) (node (lf 3825541145) (lf 17114783935) (lf 137447141425172) (lf 3825541145))) (node (node (lf 113810124972175) (lf 51132458688581) (lf 3482023) (lf 91264431734822)) (node (lf 160532187676709) (lf 67626072629275) (lf 738665110645800968) (lf 160532187676709)) (node (lf 11745452199) (lf 7852679251) (lf 1098956382189273102) (lf 11745452199)) (node (lf 103916399583387) (lf 3211529) (lf 765696604014723098) (lf 103916399583387))) (node (node (lf 679963) (lf 14027448465) (lf 117657408552976) (lf 1125993373518839850)) (node (lf 22542605918217) (lf 16980353229) (lf 76970780164108) (lf 22542605918217)) (node (lf 11879653521) (lf 13798732086666477846614) (lf 90164651393044) (lf 11879653521)) (node (lf 12685107373) (lf 3309863) (lf 9076897047244492931098) (lf 12685107373))) (node (node (lf 12416393353) (lf 51132995510293) (lf 119861129461846) (lf 134148203888708)) (node (lf 32438747504683) (lf 1827033) (lf 76971317428236) (lf 32438747504683)) (node (lf 1396149973103861798) (lf 67627683373115) (lf 93463454760980) (lf 1396149973103861798)) (node (lf 12819292319) (lf 3293509) (lf 9224137738959569895460) (lf 12819292319)))) (node (node (node (lf 1155085) (lf 1646665) (lf 3318163) (lf 765703200681836582)) (node (lf 12819095695) (lf 16711885015) (lf 738665108095533064) (lf 12819095695)) (node (lf 11879686285) (lf 2064556) (lf 738668409717555214) (lf 11879686285)) (node (lf 16711622839) (lf 1056881) (lf 738675006250450970) (lf 16711622839))) (node (node (lf 113261375897743) (lf 120960239378572) (lf 3252619) (lf 1098969576328740902)) (node (lf 12080971941) (lf 137453719216282) (lf 765686708946944008) (lf 12080971941)) (node (lf 12819226791) (lf 2007157) (lf 747682203089190932) (lf 12819226791)) (node (lf 12819325083) (lf 3490065) (lf 9224137733462011756570) (lf 12819325083))) (node (node (lf 5704491029) (lf 5839167571) (lf 119856968712216) (lf 1125993373518872618)) (node (lf 101716168335525) (lf 6376054863) (lf 6125012663782550487052) (lf 101716168335525)) (node (lf 1523894) (lf 139654621749462) (lf 1107975676205760532) (lf 1523894)) (node (lf 12685058205) (lf 3162411) (lf 747687702660694052) (lf 12685058205))) (node (node (lf 6107160603) (lf 14765719765) (lf 16912449648) (lf 1126035154961088580)) (node (lf 102266259734699) (lf 1777873) (lf 1125976880844423180) (lf 102266259734699)) (node (lf 12416639143) (lf 139654822838458) (lf 1125993373518610452) (lf 12416639143)) (node (lf 17114325151) (lf 3260743) (lf 1107975676206022692) (lf 17114325151)))) (node (node (node (lf 112711552868493) (lf 118761216090248) (lf 3162467) (lf 9002776811174164250662)) (node (lf 270353) (lf 16711885001) (lf 74771756908552) (lf 270353)) (node (lf 12684992653) (lf 2080942) (lf 765690007481827342) (lf 12684992653)) (node (lf 12416524441) (lf 3187075) (lf 747682205102555162) (lf 12416524441))) (node (node (lf 97316511015049) (lf 43435743043599) (lf 3473785) (lf 1107976775717765158)) (node (lf 161631296618535) (lf 6241820749) (lf 74772294221832) (lf 161631296618535)) (node (lf 3288719401) (lf 136905641074869) (lf 84667361607700) (lf 3288719401)) (node (lf 138001528610971) (lf 3391773) (lf 1107970178647883802) (lf 138001528610971))) (node (node (lf 12282224793) (lf 6107619411) (lf 11275206696) (lf 9224471008630530801706)) (node (lf 11879653541) (lf 14967038159) (lf 9002749775282748817420) (lf 11879653541)) (node (lf 12416622757) (lf 2039929) (lf 91264163037204) (lf 12416622757)) (node (lf 16980091037) (lf 3326251) (lf 9002758795676143108132) (lf 16980091037))) (node (node (lf 119857371906203) (lf 65426781003847) (lf 1157516374705487908) (lf 135247849734214)) (node (lf 12483674283) (lf 9445732885817342951584) (lf 1125976880844521484) (lf 12483674283)) (node (lf 2023607) (lf 16980599005) (lf 137447141310484) (lf 2023607)) (node (lf 1564857) (lf 3195211) (lf 1107975676206039076) (lf 1564857))))) (node (node (node (node (lf 92919001391241) (lf 178125984563269) (lf 3342675) (lf 1125990074983989284)) (node (lf 121508719730843) (lf 5973401685) (lf 1107976775717404705) (lf 135247849734218)) (node (lf 11879686315) (lf 1638568) (lf 78070291791886) (lf 11879686315)) (node (lf 3825655833) (lf 17114816735) (lf 137447141359636) (lf 3825655833))) (node (node (lf 1171471) (lf 1486246157188972619) (lf 3342691) (lf 91264968589350)) (node (lf 1351717) (lf 67626072694859) (lf 693629114103578632) (lf 1351717)) (node (lf 11879702699) (lf 1657395039200477232) (lf 78070829072398) (lf 11879702699)) (node (lf 12685107371) (lf 3514795) (lf 9224119719063502241818) (lf 12685107371))) (node (node (lf 7674638256168252833928) (lf 7583965201) (lf 3473789) (lf 1125993373518823466)) (node (lf 12215189671) (lf 14832804045) (lf 747674506507747340) (lf 12215189671)) (node (lf 11879702673) (lf 138554908508340) (lf 747687700647411732) (lf 11879702673)) (node (lf 4094124085) (lf 3326245) (lf 1098962979259039770) (lf 4094124085))) (node (node (lf 1253401) (lf 46734814781461) (lf 119860995244116) (lf 137447141326916)) (node (lf 12416524425) (lf 17114587295) (lf 9076545758776975998988) (lf 12416524425)) (node (lf 134702591025317) (lf 16712114393) (lf 1125991174495322132) (lf 134702591025317)) (node (lf 12819325087) (lf 3178821) (lf 765702102109732900) (lf 12819325087)))) (node (node (node (lf 109961364504713) (lf 179225630408775) (lf 3424599) (lf 9076897052742051069988)) (node (lf 12819095707) (lf 5973385241) (lf 17247551556) (lf 1126034055449444434)) (node (lf 11611234445) (lf 8255266859) (lf 6125012664882062114830) (lf 11611234445)) (node (lf 8120639513) (lf 9445881521099733975230) (lf 1126034055449444372) (lf 8120639513))) (node (node (lf 95668115996815) (lf 42336231399437) (lf 3506545) (lf 91264968605734)) (node (lf 99517413531813) (lf 138003676356763) (lf 738665111182671880) (lf 99517413531813)) (node (lf 105015105904783) (lf 8255365235) (lf 1107963581578231822) (lf 105015105904783)) (node (lf 138001394393259) (lf 3293449) (lf 765696604551594010) (lf 138001394393259))) (node (node (lf 1946361877) (lf 14027432137) (lf 119856431841296) (lf 93463991894058)) (node (lf 89462576903014139050622984) (lf 14832738461) (lf 76971317035020) (lf 89462576903014139050622984)) (node (lf 12483739828) (lf 13798732086666477846582) (lf 90164919828500) (lf 12483739828)) (node (lf 12685107357) (lf 3326247) (lf 9224470999834437779482) (lf 12685107357))) (node (node (lf 14563877001) (lf 64327135043605) (lf 14362214486) (lf 135247849734212)) (node (lf 1342130966160048171) (lf 1826977) (lf 1125976880844406796) (lf 1342130966160048171)) (node (lf 1396180759832100919) (lf 139654890217690) (lf 93463991631892) (lf 1396180759832100919)) (node (lf 17114325175) (lf 3342661) (lf 90164920090660) (lf 17114325175)))) (node (node (node (lf 1207006484530069517) (lf 40136939708425) (lf 3408225) (lf 765703200816054310)) (node (lf 14966841503) (lf 14564384921) (lf 747672307484491784) (lf 14966841503)) (node (lf 103915460010125) (lf 1671340) (lf 747675608972312590) (lf 103915460010125)) (node (lf 12416622761) (lf 2105599) (lf 738675006787321882) (lf 12416622761))) (node (node (lf 82209907429036952849072136) (lf 1695823) (lf 3277175) (lf 1107976775717699622)) (node (lf 12081004709) (lf 137453853434010) (lf 74772294172680) (lf 12081004709)) (node (lf 12819226767) (lf 64329148440629) (lf 765696601867108372) (lf 12819226767)) (node (lf 16845889723) (lf 3408153) (lf 84667093516314) (lf 16845889723))) (node (node (lf 5704687637) (lf 6107603027) (lf 116558702215196) (lf 1098971775352061994)) (node (lf 11342766245) (lf 14967070935) (lf 693631313126834188) (lf 11342766245)) (node (lf 1482805) (lf 139654621749430) (lf 1125990074983677972) (lf 1482805)) (node (lf 16980091061) (lf 3195179) (lf 747687702794911780) (lf 16980091061))) (node (node (lf 102815008792731) (lf 16376332501) (lf 76971317141516) (lf 5503533126)) (node (lf 102266259734699) (lf 2105561) (lf 76971317477388) (lf 102266259734699)) (node (lf 1564855) (lf 14020102025499227619420) (lf 4698177556) (lf 1564855)) (node (lf 499761) (lf 3293511) (lf 90164920107044) (lf 499761)))) (node (node (node (lf 94568470151309) (lf 50033081294923) (lf 3195235) (lf 9076563787469136674854)) (node (lf 1319071) (lf 14564270233) (lf 74772293779464) (lf 1319071)) (node (lf 6936768500368374268044) (lf 1687726) (lf 9076563774274997141518) (lf 6936768500368374268044)) (node (lf 16711622825) (lf 3252619) (lf 747682205236772890) (lf 16711622825))) (node (node (lf 114908697059465) (lf 14027448463) (lf 3187075) (lf 1125991174495682598)) (node (lf 161631833489447) (lf 6241755165) (lf 1098953083654389768) (lf 161631833489447)) (node (lf 7583703085) (lf 139104664330421) (lf 84667898478612) (lf 7583703085)) (node (lf 12550758555) (lf 3178789) (lf 84667898839066) (lf 12550758555))) (node (node (lf 12215107736) (lf 7718232147) (lf 11677859886) (lf 9224480015829785559082)) (node (lf 101716168319113) (lf 17114587351) (lf 9076536751577721241612) (lf 101716168319113)) (node (lf 16443187381) (lf 113643749955258445950812216) (lf 91264431472660) (lf 16443187381)) (node (lf 4228341807) (lf 3506485) (lf 9076545771971115532324) (lf 4228341807))) (node (node (lf 119859250970779) (lf 12618104422856315822162) (lf 141298250596388) (lf 137447141425222)) (node (lf 1417261) (lf 942187) (lf 738668406630416398) (lf 1417261)) (node (lf 12819292327) (lf 16980598973) (lf 4966629396) (lf 12819292327)) (node (lf 1548465) (lf 3244363) (lf 1125990074983956516) (lf 1548465))))) (node (node (node (node (lf 110512261177481) (lf 178126521434181) (lf 3391829) (lf 1098968476817178660)) (node (lf 990895282853224602) (lf 5973401673) (lf 1107976776456257574) (lf 137447141425226)) (node (lf 95119232770189) (lf 16644636840) (lf 78070828662798) (lf 95119232770189)) (node (lf 3825639465) (lf 140204578693311) (lf 134148203888660) (lf 3825639465))) (node (node (lf 43432789811215) (lf 1679437) (lf 3285391) (lf 1098969576328691750)) (node (lf 160531650773029) (lf 50033349713947) (lf 693629114908885000) (lf 160531650773029)) (node (lf 11879702695) (lf 7986913395) (lf 78070829105166) (lf 11879702695)) (node (lf 12685107355) (lf 3547567) (lf 765696603612069914) (lf 12685107355))) (node (node (lf 221205) (lf 14027448525) (lf 3383707) (lf 93463454990378)) (node (lf 12215238823) (lf 16980353237) (lf 765688905285664780) (lf 12215238823)) (node (lf 11879686313) (lf 2023543) (lf 765702099425329172) (lf 11879686313)) (node (lf 4094074925) (lf 3162407) (lf 1107970178647998490) (lf 4094074925))) (node (node (lf 10330573028833030774804) (lf 64327135158293) (lf 14227996756) (lf 5503533124)) (node (lf 6789194545579406164104) (lf 106390194915959185433296928) (lf 765688907970199564) (lf 6789194545579406164104)) (node (lf 1098981675520925860) (lf 9445854497302812229816) (lf 93463052107796) (lf 1098981675520925860)) (node (lf 17114325179) (lf 3195205) (lf 9002776810074652622884) (lf 17114325179)))) (node (node (node (lf 109962438246537) (lf 179226167279687) (lf 3490135) (lf 9224471005331995918372)) (node (lf 14966579355) (lf 8120901657) (lf 630578720125583368) (lf 1126035154961088594)) (node (lf 97318390243469) (lf 7181262891) (lf 693632412638461966) (lf 97318390243469)) (node (lf 12416639157) (lf 1056893) (lf 1126035154961088532) (lf 12416639157))) (node (node (lf 113260302041231) (lf 14027432077) (lf 3178869) (lf 1107976775717666854)) (node (lf 98967590600869) (lf 137453853442267) (lf 747672310437429256) (lf 98967590600869)) (node (lf 12819226795) (lf 7986896979) (lf 1125977980356149262) (lf 12819226795)) (node (lf 138001394393243) (lf 3293453) (lf 9002776804577094483994) (lf 138001394393243))) (node (node (lf 5704458261) (lf 14027432081) (lf 138548129792016) (lf 1098971775351996458)) (node (lf 10920724719606218145800) (lf 16980353181) (lf 1098955282677137420) (lf 10920724719606218145800)) (node (lf 1491124) (lf 13798705064518622036022) (lf 90165456699412) (lf 1491124)) (node (lf 16980091067) (lf 3424553) (lf 9224480007033692536858) (lf 16980091067))) (node (node (lf 119309428007049) (lf 102762974726248130400632852) (lf 14630649946) (lf 137447141425220)) (node (lf 1342130966965354539) (lf 1810649) (lf 76970780573708) (lf 1342130966965354539)) (node (lf 1515703) (lf 139654890217658) (lf 1098971775351734292) (lf 1515703)) (node (lf 12819226783) (lf 3162439) (lf 90165456961572) (lf 12819226783)))) (node (node (node (lf 1207006484530167821) (lf 14027399305) (lf 3440993) (lf 765703201084489766)) (node (lf 8191210140627843104910) (lf 14564368585) (lf 765686706262409224) (lf 8191210140627843104910)) (node (lf 12684992677) (lf 16913105068) (lf 765690006676520974) (lf 12684992677)) (node (lf 12416622745) (lf 2105597) (lf 9224110711864247484442) (lf 12416622745))) (node (node (lf 79724190736521) (lf 44535523139655) (lf 3342711) (lf 1125991174495617062)) (node (lf 1368103) (lf 1810525) (lf 74771757318152) (lf 1368103)) (node (lf 7010555477762724118670) (lf 13724918087124272185396) (lf 84666958954516) (lf 7010555477762724118670)) (node (lf 105015911211163) (lf 3473689) (lf 84667898822682) (lf 105015911211163))) (node (node (lf 46732801155093) (lf 7718215763) (lf 119857371365406) (lf 1107978974741020714)) (node (lf 11342766217) (lf 14967070927) (lf 693631313932140556) (lf 11342766217)) (node (lf 64324987297813) (lf 136356019486902) (lf 765703198936973332) (lf 64324987297813)) (node (lf 12684992669) (lf 3244331) (lf 747687703063347236) (lf 12684992669))) (node (node (lf 120409073885339) (lf 16376365269) (lf 76974471659532) (lf 137447141359686)) (node (lf 11678351531) (lf 1777825) (lf 1098955282677645324) (lf 11678351531)) (node (lf 16577454263) (lf 16980599029) (lf 4966613012) (lf 16577454263)) (node (lf 96718788214909369626001440) (lf 3342663) (lf 90165456977956) (lf 96718788214909369626001440)))) (node (node (node (lf 112160656195725) (lf 58829979623499) (lf 3228003) (lf 9224137740059081523238)) (node (lf 1319069) (lf 16711884953) (lf 1125974681820758024) (lf 1319069)) (node (lf 1433647) (lf 17047339182) (lf 9224137726864941989902) (lf 1433647)) (node (lf 16711622809) (lf 3318163) (lf 747682205505208346) (lf 16711622809))) (node (node (lf 97316510998665) (lf 14966972559) (lf 3219847) (lf 93463186538538)) (node (lf 161631833538599) (lf 14832853205) (lf 1107960283043348488) (lf 161631833538599)) (node (lf 7583703057) (lf 138555110105300) (lf 1098962979258581012) (lf 7583703057)) (node (lf 16845856939) (lf 3195173) (lf 1098962979258941466) (lf 16845856939))) (node (node (lf 14362591384) (lf 12470512453668972429395) (lf 12214730806) (lf 4966629444)) (node (lf 12416524453) (lf 14967038111) (lf 6272640659568023879692) (lf 12416524453)) (node (lf 12685058213) (lf 16712130805) (lf 91264968343572) (lf 12685058213)) (node (lf 4228309039) (lf 3359031) (lf 9224119724561060380708) (lf 4228309039))) (node (node (lf 85837127663781805736230924) (lf 16577667287) (lf 141298384797734) (lf 1126034055449444422)) (node (lf 24741897609229) (lf 23757471850) (lf 747675606019375118) (lf 24741897609229)) (node (lf 16577454263) (lf 9445872513900345000124) (lf 5503500308) (lf 16577454263)) (node (lf 1515697) (lf 3293515) (lf 90165457010724) (lf 1515697))))))
set_option maxRecDepth 524288 in
private def p12781 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x37c1b1830887c30b840f6837e85ab0b541f0475d845a0812397c2df0e5d0e5e08383970eba1d9c05a4769823e03da3b3c1c9028608023b2c2cd01111d8e05a819501611d8606e80b08ebf0374059475d820e0e5c0ca80b48eb70b7c04b4759816207440594757842a08121f0c29107c101de0e68077010d1d560c887508ea703ec07b8751828e072c100474f84da081a3a6c313062a07543a5c2cb03ed075e00f81d7010d0516022814501ed0d461a883c08e930a7c0cf80708e8f0a4414e80608e8b03dc0f180f88e870c740f883188dcb08c418a40d781ae1b9204fc0d7013d06be06b81ae87c3035c1f0435d81ae0d72367c0d70d9d1b4606b86d085f7035c17d420181ae080235bc06d0d6d1b6e08280f6873b0e7405546d381fa1bba34bc697040d1b1611a820c8d6f00dc006448d854a0e7a23fc30b05560ca41cf447d87fe0f0a23dc6bb01510f8e116842887bf08ec3614399846a1b0a1cbc10701610be61f1841a85eb1b1411040d781ae084c1cc830081af1b4c08f8399072e0be417a83030602032406b821b01c20f7c36d8313046a089c07e847f077611ec35b847c88ff035c24686b708fd1d0619382fe878f0f1c05d473f82d205540a7473d819203f4053473b844e081239cc32b04c6097a39bc10d01ed10be21780ee8e6b1b9c1034733861e10a2376c6ed014d1b0e36182208e631bc4106472f83de025a004c009033601c2396c21306090d3e1ad834e8e5709ec108469982421a62372c1d10282080234cc6e5016203f434c472980921322393c2630ac11c960af81ba8e4708ec11047218092140238fc27b041d030e06a80c28e3b058c0a7455b8092156a0b2c16501650f060c98366873b0e741e046b382421acc1ed471b8d761c42357c69d05fe0ff41f586ae8e3309541044717810201e238ac0490a91027e03d809f01060bea389c0490ab11c4606580a68d67068435944358d3a1a7c21a80f08daf110c10746d58d3a048434f80ec8d9b032c1e44531809214c221ac43508591abe10482550445151611d86af044110fe045802c837706a40a841af835e06ec100443d824e03440614439842a083a217c3d3014d0de61bc8370884705e436f44198096105e0248532882b01242a24413800e007a1e8c1c102a10d2e1c0834a872303bc0d08390872706840aa8150872305440aa80aa871f08ec108435d83a20f42191c39106b90c861c9832281330e4c1904069813201a2033c09900cd0dd61c78374881f106420743af88260eba1d6c4130759103621c840c875710fc1d543e3887a10ba17fc42305fd0b9e20b82e6813710541734035813600d219ec39706790c961c98324879f0a5c36a4395832a1b5a051c24d0d99011605180448087028c0214087813e021a1c6c30f044501c6050807086cf0e641b34097813a025a1bfc395071907de1cb837e819f033c0fb83e308720f3a387c08b005d1ac601b80208d470c2c13d82a50d61035e06b86a28e1b0fc41df470b837a1c1a20dc41b05fd1c260de80fa876f10f41db46f38de60832383c08b00f91c1613182068763104c1d8443582d21be2213c42708691b9606483c8877b02ac17f86e507791c0e0de86fa8e031b9c10446ff845a082237ec08b00c51bee0bd81528843108417f46bd8d7a02f237cc1a102a51bae0458032888f08d4112442d8d7a02fa212c42505fd107620e82fe885709e4108440985ba0a0a1f2c17502a6079402e43e1849a0b0417d433d867a0b1c1bf4339872e066419c83668113027c04443d18402056c08e43b3885a10641d941a3834603ba1dbc3e50411033606683b708560f4203fc09900fd0f7e1ca8318874b0e9420443a7874e0f821dac44707bd01fe03483b500fd10c621f84308d470e6417c82f504360c0234bc6eb0151035e1cc80d70605110e35182fe87af0bfc0d083d688530bfc34b82208777081437580a6876b0eec22183b487470e8c21446f781c202c237ac20f0de7081c378c6a707dd0c9609f824506491bbe34d80ee87370e6c1de80aa8ddb0f1c05e46eb87860fae20983ea87730e9c1dc46e9840a1b9e17f83e50dcb10f420d46e3837a054a370c1bd02991b7e0e081528dbb070403c46bf811601ea1d4c43d07510f361e686bf041d055e0ab80aa8db70e5c18846d9872a0b8417d46d7828e02b407346d5849a086a369c39506351b3e04f82c30d9d1b4604f81cd03c20802367c2d705f51b3616282328d330bfc34c80ec880f110c20342eb85d60902365c60b054e1812364c14703a202b408e46b58d6a03ba1e4c2ff079202ea20fc1bf01f50fd620983f487af107c1cec39d07ad1b1e08f80f087b7048407843c78d760f1a1d0c3a107b51b1635a80f08d871ab410646c187420f3235fc3a107ed1ade1cc83010606084c064820d01760fd420983ca88671adc17f43fd88660ff21e2c3a107890f4e35d83d28807104c2014401884e100235ec2ff07930f2421f841c8d7710f41de439f873e088a34bc69707f91ae601b80308d6f108c1ff82248d6b0f641ffc41307fd0e7e1ff82ff073e108a359c6a502a51ac611286af84221ab61f883fa8d57088c354c20907f21a9e21e83e48d4b05a405f46a3883a0fc621f83f087af0f5c07746a185fe1a64078469f88660f5a34ec41f05fd1a6e17f869987ae1a5e219841e8d2b0f54349c43f0791) (ReplayFast.packedGroup 6 0x5c2149c3ed078a0f9c34980bd0e7e02a210dc3050606093414d821a83130ddc189406780ae06241378067081500ae0158240818f05e4063429185220a4c18047c78662106a063c0c7029d122613186f4857f0afc244479d86161f1a3b8c1d303751d96185823b0f8d1d8e37e805d04fe01c209dc6eb02761bf238bc0db01611a2e348868d065a1a2a348c331065e1a42338c7170ce20cc4335471786520cac33742eb808e15b20d7c2f305d500e60458039040206bc38b4039825200e401642c785360d9a0fec35f06860b1c1a041f983f207f409b407b80fa01ec0e687648ea303fc050471d86161e7219bc0f901ee02d43b181430f950be617c8336883f05443be80d687731b7c158827687670e0c18d432583e20dfa0ecc31103b20c5214fc1e10ea1073e0e78200806b0c941d98034848b107c38e419f860a0c040a1819d833a0802033c3b900cd049e14f819f06cd00d61228034818f031c093877102a61f2e0e481e304011236198848c8f8f0cc43e347c9865e110c38f46b9817e1a54050454f81160172249c493009212b216fc2df00b915262a485ef0c0e09b42a7413f809614d201ac13f0069017e045805e859f03fc05541db831a0c72043c2cf03b6021a2e7c5cf06621ae23e3c2a508650fce195838f07de0fcc1f886a708021074104821f0e711f160e48200825f01242a3409d813a04ba20fc09d083d049604e81248563027415840c3813a030a117c09d045d041e04e81068237027408d42b5813a0ad2087c09d021d044604e81108eff02743bf42d5813a0b523a9c09d0ea51d4604e875081af027406b41af813a06ba1aec09d06b91b6604e86d885f7027417d4201813a0802355c2630d551f0e0bd806284470a9411142f5861e0bd21cdc39b07f11e9e08480b0837f06fc0a947a1819602a21e6c3cd017d1a6e07f839c85ef0e8435941a38d36068a176c0cb0175028618780ec813b0bdc176809d0142017402f817b05051d5609080ba8da3032418246cb83ce070a2cfc22d0d550d1614d83c0815b02b41a2459783d2078c0a941d583aa07da165c23305960c4a23cc1490239107e0b18754857f012423c42b1831e1e9c3d0841e82fb0ddc1b8836f05b20afc1584133826605f22c9c14f02a20644368412f8eaa053a092c12f02490aa615485970b2a0a942c942a98d960aac15485fe854f0a9c31e85a1055618c2153c2a705520a942cf42a7854e1692057c163015d189e0bd835884cf1c9c312862704ce1562393c7c30e4e157a3e1c26d04ca18e23e0c16f032e0172079c1bd01e51d563aa81508ee70ea4065877300051efe11682228327063c0c9834083470c340d1473d806e003a358c73d0d610496092820086db0ddc1b647bd823e1e2a3ddc601061e179a3dcc0e101651ade10c86b68e5b0fc4349820d0e5a02ea3dbc0fd07351ed61af833e8f6703843c647b18f6219dc187864a8f630c34185864683570ddc188414b821606ac07c40438296010a396c0c90e591ebe18786308f5b0ddc1a247ab8bfe0c2c305473b8d0a193418586588d0b0c3418786868cbb127c185849a85930b2413942a7854e18da118c23106620cbc32e45cf8b9e0cbc35c434386be0d0a207c40f07b90d4e1af8352872f0aac11140d58d0e0cb434240c381860354059839701611b16109873a8d73171c19685c88c131824196860a8463195c1968658845f08bc118401f806e007a215c6c50d7104ee11a842a819f04ec0674731842a1cc23abc03700391cc639887568f530854106474f842a1d3a3d3c1bf01f11a9608f86a48f4b007401082cd010d08c611882fa8f2f06c40a981e901f514a63cb8529061a1462127c1d303a2093c0fe81d303a2010c00e47a382f61b7a3d0c1e901ad1e7e11780410041093e011824f00391e76155839e8237046c089820083af075c0104795842a081a27ec04909f91e4e3ca87930a551456187822489ff13fc28a479584c61e52378c2070de21c7a3cdc2150de91e660df81508ed3032c38880bb01fa1da227fc04909fd09de0de815084eb09dc17782748f2f0c2c187851e8d2f085406586968f2b09b4283479384c60994284417182e2053a0a2c30f0d3101160228144822b0a3c08a4791861e0882172c1f305c90d46149835080130a7400442b5834a1dfa159c2b505d20aca093c127018d1e3e0bd814e8f1b046405840c1828607a4060813681eb042407a478b846a0c721b9c38306e51e2619883bc8be30d7c180440d86be0c0a173c2e7081a09f202cc05904111546023804b0a9d0de616083788a9315242a882650be1152613182670a911e1e0d381508f0b03fc0534045829201123c1c13101f50e7617e839c83b307640a0811c86e30ddc1b8478182be0542172c2e506fd1dfe096812304011df60a8818f02a51d560f080b50eaa02ca3bdc38306311de610980c9060d0f1e06583c70e211ad61c6830f0d691dde1af83068eeb03f405547738d4e1aec103805701511dc60ca818f01891dbe08c80b48edb022c383807901130b0c044476b829e07240a940318296050c018476782860c0a3a2c2db04820bcc141432385220a0a0c6c249048104560c683228223045c0888200821f043c08a8200867b075419e417d82fa031a1cbc0c503d2063c06b409783e60b9404b430984960112083c10701ee03e43a2839681bf)) (q (ReplayFast.packedGroup 6 0x49c04c81150662072c3e341158b821734195837081330d1c199835f06020c0c2378471042603240048453022a10ec1d18321013204f411483ba86e30bfc1f584030e0a10cc1058738869b0d7c181878f0df605840ae81b1024a1d4a043c0870b6d02e605c80a881cb08543b940878466004429d80870b2a16f41a685c90616039419185f1081a084c064835b85260812072c71701ca129c3c1819d0569021e00882330b2a14ec09380870646106c0e5c6bb0d4e0d2c0a7815102d205dc35e81c30192072c071434b82aa1dd43a640878022165429d835f06020c0c10980c90526081c1028261044e08b43da8343062a135c043841307290c8e2e483290b8908ce00882330a760c8c3cc85a68647080c2da4233802208cc29887990a760c8c18786da864714ec19186db06960cac10185be86971c5c34e841d0d3e1a4c3598203084a0f1417f83eb0b7e129428782630e0a1c041098227045a13541a0c6b10e790c8e1af837702fa0d040da833a8467004429d85bd04061e642d64203861e0e0c18c831b046a047c39683d507f603c41198224814705a41a54011802211142db801180220fcc05180110b9e14ec101829885bf012429c4203809214e4185842108020a9413d87c904be080c0f342b1863a0f8418d42998092150a008c5c700221682071c3050d8a0c52008c0a30a7600440b485cf0b920c2c158401181c6028c29d85950b9e17241858375078a1b042de801101cb0bfc1ff851104761c8c1f18227053100463b484a702a60ad403580e50022018416f8322869f08b4380434d844e08b414cc4d7021a0c52071c53b0146038c2d08169024e173c20e869305310ac61ba841d0d820a6621881bf817e02f408f80c906360c0c1c0835b069905ae0e481c303f6059a093c30b061e16ca071c76b02a6070c36585970635028e071812702d6166c2dd81690a76028c2dc81bf061e0ac42d341bf865e107421885b504f60d3c386416b87e614ec05182b1082e0cbc0b486db061e1074218816b065e16fc1318701044e08b40ba816f09aa064e08d831482d709ec1a7834a824f171c2d080e30a76028c09382b10b59049e2e2832702d20c3c35e80c90689028e02d837702fa07840c98189062205ac08d80a30609038e29d80e30b76171c0df814f02a616c40da830f02aa0cec2e5832b0d21038e29d80e30b36049c2ce421f882e1682093c5a1065e16440df814f02a616640aa81b5061e107421283f1078a170c1da80a901560cec250850d019203fc2d184d30f8a0dc2071c0e30a6214ec09385b504f60cbc0df814f02a6169c0da830f067616e43a087c9083a0fd41098431042208d414b4127865e14ec0df814f02a605540d081b5067616a413d8299024e0c3c3cb82fe824f09ec2d784a306e2087c10983c5015203241838127002116a62d485bf061e1a4613186910e6a1b261ad821306010cee02d815d06760624181811b0d91038e2db853b01c616523e2c2130e791eb6113877881c716f40df814f02a616b40d081b5061e038c2e283270e821e5e350878187fe1bbc08f80fd053d038e0aa805b0816098419d86970606038c25346f98df21a82397c05d0e5e01823bcc0fd0629170e13d8438868b0c141a283028a7714ec2e1436987120c6a091c12301f50ad615a81b106d11d3e0b1878e8a77012429d473f842a0dc238bc0cb083a106c34986bb017a1cfc3d046e78dce1d3a1a5c3f106951c361938741083a0fd41a5c693041e1de405e429988721c343d0429786020c641ad834a801b0a6414b800c86c30d8410c83008de3024401746db809214d2348c26305f116ae2d580470ad5092612486d883b30c5418e8743026204440ec408981161c1c03c814d03a6022217bc6c105ed163e198858e8cd30bac2d64637808e162a246c0470b1111ce2bc845f808e16da22ec4a7008e127222dc32f064e161a227c04b088b012429b44418c8610160248566827f012409f43f3809215021b1c717040106761b180e50605034606880d30401051e0a3819c876b09ec1c74391864e1a2a096c661009215d2091c123025a035c3e580f8870f1d6c03043798332059a1bac32d061610921b8c2630de10da60d283658db6080219fc329061a106a179c23b0d45087e1f684050e720cac38c821f08490bbe07f839085c71e5c3e641cf83c6073a16ec1950f950016002805c856f06440ca814e853f0c7418a8235044e1e42128c30d061e19a2119c1a105420dca10dc26307e505f60be805a80cf0a3403341e786161232015c2e3005506e61958690830706943c0416b83220a7a021c35705ba0d52003c251000e010a09cc30f0c6d047616d82dd06310416017823f047a0bea056c2ef05e608ca02dc3770f5a0cfc0cc8189020a0c4402d80ad02221e34182824d04660b041bc81e706d904160e88105040206e41b7838701f5016e1bb833f06ca06243d6819906ee0c440e8811d08f21b2402d821a823b046c089822f0e860b5c1b8405b80020ddc0e8833306d20474364813902820c14005831b063a09241c2818d0db2009401682b7089e016c1ba8441088a0ed41d1832108be116c22e81830172077c0b5444f88e600d4227438783e2035a1b8c36d06e20e1c3e247cf87061b2a3ccc1bf05630ac43cc47cd837a1c2420f80f8881705740b08200853708b4355417182ba) (q (ReplayFast.packedGroup 6 0x193210cc13506d902b60568218876f0cfc13683b6858f15b425986e70ca9094607082c6836f0fec128864081ef14ec18584a8808b049407b4033806600b4125804481ef03ec0db80f6882704643a6876e8793047c14f433782120cdc3d342c7860a0b1c18143c78c9a1a6429340b1821e02c21dcc135012600b21d8c11f026a04a41e4820101921d621c8c11f0d710d8e0888362870719f41948678855b0ab4198832b0d110dde171835285c30c74170831a86e31c240de811f01f203f41e3433d86620cac33f430d8b1e1964194865485fb047c09d42ad8d0e0ca434142a98a560ca4297425986520cc430341b7820206dc1004115861604520dcc1b90721086e06385d880230044289801109f904f616c846a822b0cc408a4011827a00442fb413d87aa004606380110bb217fc21d82e30b35004622d813d00220ee4024855300e60c3c2a340118022116c09e819f87060ab209ec0490eca1552008c0c7002204f42ec85ff06761e642f2413d8022031c09e85d30bb6175c0cf804b0f4616420cfc19f0bb904f600880c7027a0aa410d841304b20c3c3dd819f0bd109661b8830c843708ec10d82fd0656179c2ce833d07ee09641c7421b87060ddc2cc83b104350dde2f0830f04650c362bb833b0bd104f600886010bda0cac1dc85e306ee180c13d813d09121b0410986d10ea90aa61dc8011818e004418682a88b3b176c17b85e6861b0fcc18645998bce0cec300430d8942109436083a1061a175c35985e2861b10941d086c104761e742ef86b30bd50aa62ec86070c161794194830d0b31004606382a905c6012c00842a98c0e182c19482a88b370cec2f242a98bfe1eac11d843305c60aa22ccc2330bc9165e0d0869a8b2b047c37c450f8662143a21bc30d061e16121cbc3970ad504f61fb8437027915de17f85770841163e198832b0cb5160639085208af701242bd42df80960b7a079c11f01fa03ca209c5e1061e01cc2f943f387e6104c18686048687193c1a186508aef0fd4213813c8ae308ec12d413d84f61cac09e871e8a97122c17344bd897a085433545318cea1456024857c879f03fc2654371865e0f3a10ec74106e20fac12d821d0e31144602385c4888f0ffc223450f865e19ca1d1c30d07451436024858489f300dc00544d5809216021b3c3670b79130619783310d0112fe260832d097d0e461c8868b06521a3a269c32f0b1d129e27c832d09f512960de81510dc61df40bb816108161dfc08180f285af0b5c15744a386620cbc308444388861ea2250c32b0662183a238c12f0bc90d96092836488df116c2ff43db87b61a543aa4465809614ea22dc0490a99114e3c7817b01161f043b1443b8aa2165220ac4150bb110c639b84d885970b2c18a4417845a1aba161c0490ab90b0611681e681df03fc077401f85820b0c00f4139861a04e2192c31d064a0c62209c3f30bc5036606c80b0880308b438e43fb861e0c2c32243f3861e0c2c2f54397861615ca0fbc30f0616187a08bc3150622045c0fb4323845a0e5a043c08706450e461a38390872f0c2c1cb42dd82860b72015c24b005501de161807682fb02940be43b987720d4a1eac0490a950f3e195860c8777102c0a743b5808e049a1d9c039024d0ec613c862687471a7420d869f0d760bba1bbc7a306a50dce0a5876c84e7012424c425b883a10cc1f8825b042108661628272840701242bb417d805205f401cc6df07a2063c0ba803903820f44045876d03a61b720dfc6df07a2063c0ba803883531a4c35d876882fb1e6410c83a306a6049c1f082eb061e011c101817d03521c5c22d8588835312f425f8327084a10741e286c1086206fc05cc16902a6053c0d0815501721a820bec17d00b60ddc0c481b503520c441e781468433049c014835307460f84023856d061e080c10c85870b120c9c212841d078a1b041d08431037e0bbc0b484cd02a600dc0d086d306e508660be805b06ee06240da81a90622051c162821904e50e8e1b3812686e700743b887a486db04a410040a1844e0c74050831486a7012c09341cf86ee073a19dc23b02420c3c39683d507f603b43d6879085ab1aa43c842ad86ee0d4c1b685f105aa0c420cfc27b043501ce1da832f088500a6014812703821b7c1e883b9016e0cec039817706e60ecc3bd82ad03f206340cf4345809215a2060c0490ae101ce060807286770cec1bb81ed06dd03060608344870b01242b5437d8df61942078c30f01e10cf619e83ba8053012c1d1836700960f843cc8028839f0df40b3402984760bac090830f005101ce18d831d070a06bc0c681cf060100a61ca83b107fe00a40398224812f1f0c04b862687c3011c2c143bb861e0e521d1c0470a0d051e182814706010d9e0258366872b0f2c1ec86b28703000c1d583bf0f410d9e023857e869b04c407b433d87fe145206bc0d701f5048e091815d82ba0c860b7814e82470ad40918150853308543d4877307dd08ce17b8424839f0d9c1e08199029d072e0e78312814303f408f80a0827b08d41098296824f031c008c011043d02663e08166810f0cc419585cc8023021c2228233010e02640084115854a0dc204cc53101320acc29d811505320cc4152830b0f1e049c02483710a7d049e2df82630d561194113822d067a0c5c08684d4822b0d3404cc53b0566026415282988133) (ReplayFast.packedGroup 6 0x27a027c0cb042a0a4c103804f00aa0e02048c05102fa017c02381270122046427d409182fa0cb4048807b0196085414c80e50526081411c823707de1d74103822b087211dc23a8110812305f40748091023303fc08a808b04da022403141158f1e1bec0aa85968123129c1af808b02f60464002830280f7114c25f405182fa01ec0288091013215c428581150a11026619d85068123012420d86bb084a0bdc3c9852b0e021eb40ab405180f61a7434f805101220f8c3de8750812305f404880990096096c11a841d0d26017c09381350d4a1baa04cc41b0d7605f438b849d016e05a41a5814e8123133c266811509a1014603d841b0d760bfc1d780490132024407f822d002e0144055409980f6011c20e869305fe0ffc02f8127026a05a40b78175017e046c1e4409182fa13dc27d81570f5a0eda03dc17d00f60264024833b055101ee03d80908133017c074817d013206e2050c0a102c5060e18e831b03fa09242f840a18306028402f8011083a1a4c2a88127034704d40b4817b017e047c158413585fe0fd42ca813a81cf05ec37d84530ed6039a050c05f01d204d4050416380be11bc0188163030603a402f81c3034615241a781c88347017c2a481cb034600420e5c735042a124a0e4c4db09ba087426c41c380be0264008416380be058c0c1c05f002215441d9413580be154409387a3002205c43c7817b0df6114c08c8161036600ec10040a189461822018c0310142080c33340a180be00442c0833b0cc20cec0be8665066204d2038c6d50eca0f3a018c2230062198432f80710cc605f433282a506620dd4050843281d71dac0a980630dfa024c0e14071806219840be865f01d201c40be8665054a03a427480ff0f1e05ec37d876b0342060c35a80ef032e089c1ec844703b10226148811d050500c60188203006202240e480ea834700dc0d181198232054a0e4c17d0a1e04d6212879d0143079c1d08235014103ae0be857a803f0acc00f8117055d0226018817d01d20224038c78f02f61bec0e48183032e039c038408982fa017c3c7817b0df605540d0808900961074350812707e20bf2044c3310d3613b2018c667011205f433780310cda0cb4075813502a6068e0b480b6826b00dc0748135023205bc11f811b039a1d5a08cc76b03c903ae0be866d034603ac0ae815102a605840ba836d056103ae25a817d0cde0cb433581190d9a0cfc075871a834719b40be80e9034204640ae81a302ea0ac408d81290395068e3b5843b030504660be866f065a12d433586cd0f021d02018c17d01d21e3c0bd86fb039200c4073c03703c900c637d81a1006102de20e86bd07e21a4c06480bf0e7a047c109842a806312d438b84b5019605f402f80b70ce210bc0b880fd062a10342f8822701ce0464018408982fa19bc33382510cda0cb427580ff04b209b404481a30b6d09b60b4839105610966275825102fa19bc336832d01fe0f5a128c4eb01fe05f4337878f0df605540d0839d0745079609a818300d608fa09ac13503ca00b211fc1c3040204a421f407180e21d2413f83568447017c2f7805f0e29060e1f2854f038505ae02f835281331e3c37d809902d50596093805f0aa102663c786fb0116072404c416384b21284305410585f600f4082415b8616088a0a2c31d06360e2421f82408233084c1cc4117806e08fc378411184d20b9a019c08b0065040606e8164815f139c116864c80bf017c39281b502b60d8a043c1b501b1017e0438163015e017a06fc3e10a75021e02f8109013a041c06f8087009614ec02485430a7e130c18582a50535021e043853b09ae14f42e480db0b89037e06f804b01be017c084809d0889037e02f8109013a11ca051c44f08e502760de80f8810f011c2c18587099a162c116847e80f70cac198858c80bf017c1fd824500f6017c043809d0ade15cc08a8568813b0124043c05f061a01ec39d86590caa021c27381190c921bdc1634087830615b203dc44100bf0914209805f00f60ab40438437009614ec34c80a30a09021e024805e80f70c3c03d8049010e133c2c68331082d021e1958087082e1342043c263054a167c08a84c880f701242ba804b0a6e028c19d850080bf104c342805f055a160c023853b01460f1a02fc68500be162c33e866f0d1a13ec136822d05aa0824380804704760f9c1f481b9010e1bec0bd852f07e21a7c0d086c70275017e342805f0afe13342bc8587012208b417f847f0e661c041f5853d046a08ec3c9820500f60c7410980df0761017e02f86f702b6040404e851082030ca43dc81550d0a040413687350d920be2080c45f02b61bdc04ec11103661bec128405f8d0a056c02f866b0cf213dc25e822d0d8608d43a1836302be027202fc685022e040402f845e82030ca424486e7056d017e194805f0cc1028e0ad81010eda06cc1b1405f883a0514290843b0116017c02e827906a2028a15bc22d09e1045e25a8183091d02462c583290b0d01ee192831905d2024416c807b022d056e0ad8320830708b4244410182be1e1a06dc22d06161222057c151030606c40578201056e11aa057c10101b602ba244c26d06521c02235c109015d078e0f180d880ef069c03b8201007e00720bbc17708b506d60da846a81b3080408780d888d705d40a9445b8366054a21dc7490602002418143fb870a)))) (q (q (ReplayFast.packedGroup 6 0x8400e8213053a089c12682cd05921d9c17d8313011e04a408e80630f8605a41e08339066606240a881a100fe024427f862d07be18c2048c00d000e190c11886e880ff003403f8007046202441e6827b0a3a0f7c1a14091801a18fc2b482650e0101fe27f82c300fe0bd4078823b07b2038c310407f8c2a1874179861e80d707a422d4069831601fc03481f50199011600682fe807b00343744033801a1072014c05f00510036063800d008a024404c8045007a03a4006804b009200ca022c0c700d602740258044813b00340b5406b818e0034084805f00d6049c185863680d701ac00680de80d70034232403d801a00f429d8047018e027421b806b01f5027601e800d0b5500f6187800d027e0c3c0068668806714cc29a8127006606b401e4091801a017c093804700d705f402f854d061e1e642a34045801a14ec18585a4807b04ac07a403980960242019c43d026608040b9813301a20312006c04500d6004401c803307e6003400081c1036a06fc20f803c80d700cc035817d0142027429440a1806601ac0be800d019600e407e8711077e1a4c05d812101a90276035800d019600e407e8711077e1a4c05d811f07e21bb40b4803302fa04ec3d8403d816e052421f403380d600f40228033002101ae02280c700d600442eb830f00661742035c0c7007203f403582e30142185c1e881c1036a1df40aa8619023602ac26f83c30c260fac08c86fe806700e4086800d000204c4019406b861e03a4006803901fa02841e887a302aa03dc31a80ab077e188c1f885c30c5500e604e804500d6004401c83f280d7034c0be806a81a7027400680c70142032c3d88315044e06dc10a835a80d7027400684230f4603dc0c4806b061e188c31a86330e7e18aa035c00d0c26187430d873f0c290116022806b026610f41008179034e057c0a6404580d6034c0a5804481a7017c0a240b3832e066c059406b80be01ac069819503221b841e880a0821318f41858630814307dc09c861680d7017c03580a1028903ee2ae830f0aad03de3d78618816f1bac184843e814305cc062406b8212027201ec371001900960fd806a801b00340128337007a0b8c050406b82de01ac030875b00b9028605b80a100d605bc02e81b1070d02de07d80b700d605bc39740b781f203ec0858124804b009400682e301ee011c088409f8096012404f407780ee18f201ec03d016e0446012865c816f00343c181b10262009415a819d01cd00f60068783006b06f41da40258f3200360ab805f02b605f4006830f08e100360ab805f02b605f400880250bc612ac05b85ed0bfe06d401e800d0f76067c301827b022100361998263006a003413882c5022500d62338035089100f601e803b006e0b2c23c835d0375038e1f580e282b7035439d8049086d055e0638145822a0c3c09ac2c30c61045608a861882330984131805b0c350456024855682270dec1884111811211b401a844a81d70c4c3a5831481cf0b841bf831a81ab1cec0248396817f056c3918648817301242b040b780be0c3c2fa40a1834a06c41b2409f85c614ca04cc5a10123011c2af408580be1564024862480f7156c316407780921592027c049092900c6024849e800f00c403b804f000e01ec0be86770cea1c5c11983a3096e148c277808504ca15f2042c425078a1c0439a822704260d0203dc031000e013c03b808500f61c5c119804b009210d408f85390932140c045c037087d0216003804f00ee0214045404386be0c04181878f0df605ec07382dd0086076a042c08502fa0bfc1ff8717046612e42928037086a047c016829f0636044c17281f308160d840c1408b8062001c027807b00ed0216298817d084a0f1417f83ff086a047c14f834b01fa0f5c0a8407b82fa10d408f808500f613ba042c08509e213cc3c5879c810b105c1d1867c80f70e8c33b4077800e017c2fb805580be0f52027c0070062013c0be805509aa19f202ac17d00a203a419683310cf61e3c37d836702aa06841ce869b01fa13c402a8525072a0f6c1f580718192038a02ac6fb036605ec0ae80eb08a6022c140827f00ee1e7c04f4051867a0e0a027c05f0bee0cc4197832b0bfa17ec0cf85f880130f641e182ee800f001c050800900a21c5c1198055009e012428280b70935015634e869f02fa01242c284cb00e203fc07780ed009614140d0811f0a76022c3b680790e0e1bac04282d680a305f4198850c8013001c01880a10012106c0be86870b060e8c27a80e5097608cc293804f016d002600380a100a205f406a800902f61e3c37d815503420e7407e835f062a0c040218747045d01460be80d5022a13d2004c17d0559001e0508007083a1a4c02780bf023e0024028878b04b5014638b817d0b16026424e83a3016e1332004c41d0d26013c05f811f017a032402f8047024e002418e82e1031a0c12004c17d0011013e20d86bb0171002620e86930345001e01880a100a205f4003800909a60d7c12b825d0602084c37a400982fa162c196858906be0c0c18081710192084c0048293040a1d7411384cd062a0f9408d400780620284024805100aa05f402f8047009e049c003833b0a5d001e196807b067614b42f8840d0f1e1bec10b800705ba051203dc33b09210156024817d00be02440238127009e01ec01b808b0d6e1c3c00f8117047a) (ReplayFast.packedGroup 6 0x130402884a5024d00d6040805f0f3217f2014c331010200a426a402f803a00041398081010e015200ec12d00261ca416f808100be00740528010803b0b7c00e806b0a290076040817d0e061302009c2e306cd0036063801d026a004c01a8001005e00dc021807f001a18a2021c245008500de2708621001b0914006800e802700d4000802f003a020406380130c5e185427085d5065e03fc0204013803a031c09a8081005e00dc30e85dd090e121403f8629045a02540094037818e0074017804b006e087a021c00f00de1c4a01bc0c7005e007409a827b00b601dc15286a3046a0c94044813d063100d6017801d018e013a017c01d013a000404080c70c7604d430c84e30c4a08b4017821b01fe00241d783eb002e0824029855e805f1894122800f064e099c01b401d80be001c04f801d0cae192425985e5000205f41188643004b139c32680af0086009401e8235084e02a200ec09f003a12d402f80010af200bc07c810b008e1db4093402f80be00d200ec0a10f32017c00e867b097219f4000832d09e208b4200802f024e0a84385401d814200743cc8123037100763cc805f0116127400080a5024e13340128427008a0fac00e83fd00860c8c3ae82350d1e02a6109820b052d028625d800101be06f41b9409f813e02840b580a5837a1e0a050c00701420e14003832f0092024a050c0070809027e04f804b00920b8c2a0409f800e030204ec0c7095d01060028393008101ce03980c70c5901ce063855a80db01cc167401387b20f0c3c282cf00da004c0c381c503ba033a04ac3eb07fe082412a804c8127024c02f856d0a8e05f402e8573003a125c15283fd009a00042634093818e155a048c0c709fd023e0ac826f074a0f7203fc07f0961023619483a2802703fc009401f8dc605540b480ab01e6007a045c2e30769021e0408023035200ca041c50b0662141a040c0c7013e00e417185a0801b08b400640198032084203fc00109c901f602f813480df0cac037407b88f6008a03cc41900b70f4436f818f00f2073c03d831303a2059c0d580ad00b501ee36f81c107a2063c03c81cf06de07b400083d10dbe063c08d81bf0312093c0b340798e4a0f4436f818f036a0d8a00cc6ad003101ce1e9806c801b098c1958036800f00340034009801a0022037c00d043901b600680ee80d7003420b4069801a1cd2031c00d0dcd01760068716809b00343df4043801a0f8a020c00d0ddd00fe00686c2806f0034380402f801a0e7a016c00d07bd00ae0068544804f00342124025801a1082011c00d08350076006869c803700341104019801a0892009c00d01d9003e05c8638801700342214005801a0ef2000c0130002031c00780a500be001406e80b30ec204043af800b0032006c13a826703321154228846108b211a415e828f009a01a2002c00f005a001400e8023011a02540f781f300560c7a011c005005e008c002801d02ea054c01f831e8047001400e874502ea018a00ec037012600740318025052a0172002c005006e0ee4007810f01b2008c05a4005801e0014013802d81c202c2013c38b06350016020800f00be031c27f810703f200fc06c81f103de05fc1ac8281008601f401682a708c6115c013844d000a1e32021c2b3055e020c03c4041801e1c94043403f801e041c06381f903c500be0f6802f00c601b4204402f83e607b402e402d850200ae12082f10496091c0eb4025805e018c16d82828043003436b401f801a10b2007c00f003e00940b7802b029d007e00f815302a205d401080d701f10086007812700960084007803f024d007e010800f024e00b400f803f801a001c175402d83620694100803f02061e92015c197032a13e2010c00f0042049a011c1d30ead00860638038803f003c1a9401d83d207ac016400f803e003c0638134801f031c00f807b001a007c063801d09fe0084039800f00920b8c063856306d205ec3d1831d031a1dac22d8043028e03aa010c0c7001e007400f84ff002200840aa80230c7600ac05580fd0f3e0c7418d86e5035e1b62015c00d04760f0c35d83c507fe106c1ba8221064e18f411381ab0c71008e171817b0f461dac0ce804302cd0086007814f07a21e3c158401f803a003c014801f02a2053c0f0878f01cd007e007878b001a0b8c003801d0052007c28c85170a36147c198825a803f003400e82e3000e05540148011003e1934323865306621f1c20e86bb07e202a4106872b0192084c328837d060e1ddc0d38378803f003400382e300ea003c18e800d003a0b8c0038029003e089c12385450852090413c82310712189a00fc01d035e007c01480210046010401f802b01061b3c03e81b30816075418b401f801a05541718007057e0074014801101fa01ac037801f00ea1104006823b015608a411583bf07861aec1f883ff08360e3c106822504620a1c12e82d1068e152a03ac3450c91007e0068029000e03f4035806f003e08ec32580ab08fa02fa00fc00d000e03f4014801f00d501be00680290a361e2428f406b801a19343c48652803f003407e839b04410076045800f85c6031c035800f03fe1df409b81c1003e1afc03580c705c607fc09b81170efa020c03a810500de13e416e8592801f01ac17180c7001e04dc10081a70102107c3ab400f801a047c17180c7028600fc0a0800b001e)) (q (ReplayFast.packedGroup 5 0x5e040805f002e0d4c02283ff002e02043cc805f024e011c000800a8037006c3cc801d066200c200ec01b0f3212fc381845c8037020402f8011095a005c008845c802f008c35d8081003e09da008c08100be0dda001c0030009002e2c1858b06461332001c0130102017c001801102621e2c040805f000600441a680170bfe085408684d9045a00fa001c01b002e085404080cb003a0a643d4800b0e620fbc1fb82bb07521aec36080030f42029c05e828d030a0cd40e3808e803b020400d8017004a08540108205057600cc1df87a1066a032c0338003075a0ea41e583ef05da02f410781df03020d2414282d30039009610a808101960fc41d58693041e000c05e827900ca05a40304021819608541f383ed07d60fc41d58693078a01141078003017a1e840538335050a0b4c02b81850692071c13e840f02b1006e00b82150102006c3cd80cb00d21e5437983e705a60eac349800305da02f4144818503be0d2400ec27d02da0e9c208401b802e020402f8011026210c4040805f002204c400b85ff042a08b43c5803e802f085400b8069002e085412e86f4802f095c10a82530041001600b8005025e030c02f8114802f00142f2805f01861862002c0170026190c00e851b0036009c00280250cad001600e851b004e008c35386430f1e0554002807b01fa01c2013c0c7001205f4186823102ba0d7c3c7817b0df60d540b0821907161f3c21f83bb0076114a00ec643003a004c32b80c7001205f4118801b00490076321878f02f6004c00d80c7001205f400e830d004e0f141a5401d86be0d5c057864d04f200aa00dc0170c86006c1a3878f002605542b6864d09160afc00e80c70012039414c8697042a0fbc11b823904d609a4173820e8037031c004817d0462005c00d801d800212ca00dc0c700ba002200bc0c7001201240be8573066215ac04985668013002420c8009002a002400b80490ab204d400482c10989005e0098009066200cc1f881350eca0244024801d0ab1005603c8076801304d43128029005e01dc00d832d0c76020430c802f00ee00242718017001e0054113817102ee064a00dc015044e020430c87790081005e0408619005e01dc00484e30652004c2af8063000212ba00ac0130102186401780770012138c00084af042a00b401e820501220cb41f4863b07fa0e3422982a68013120424180ff045a00241d783eb07fe005c00a82090eba013400d82b904860a2c151809b080e0ae400483eb011a0e8c137836b00b201b2017c05b005300e410f401d800212542e184530ac5004e0098073000e01d2009c013005e0cc400e808100be00a401a817d0096) (q (ReplayFast.packedGroup 3 0x240638005010a000a002c003000a001c02f8014800f017c03b805b01310016001807d00be001400382450e4d001e1528331008a100c1f5879d04be081c1058012800b017c122800f0abe001406d84e30026018c3d984ae800b017c194832d001e1d3c31d4003818e1054000c007000a0b8c051800500060004040805f05c60592000c013003602043cc805f0022000400687030f1e055400b8127008e002c1a687b707f1005e381816b01010046040879900be004417181270c6e020400b801100be0b8c0938019065a123200cc01105c6037c00b808100be0b8c093801d04760aac00c8279012d00763cc80470105) (ReplayFast.packedGroup 0 0x1018e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12781 : (runProg 5 (evenMask 217) (s12781,get4 s12781 0) p12781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117) u121 121)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s12781 := ⟨⟨⟨⟨⟨Z141,(R u96 Z1658 96),Z3703,(R Z7543 u101 101)⟩,⟨Z705,(R u75 Z2234 75),(R Z6421 u105 105),(R Z7796 u99 99)⟩,⟨Z1122,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),(R (R Z7043 u74 74) u98 98),Z1122⟩,⟨(R u32 Z1414 32),Z3211,(R (R Z7264 u74 74) u99 99),(R u32 Z1414 32)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1894 u5 5) u33 33),Z3771,(R (R Z7588 u98 98) u99 99)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2295,Z6780,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1160,(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R Z7130 u98 98) u105 105),Z1160⟩,⟨Z1466,Z3328,(R Z7416 u105 105),Z1466⟩⟩,⟨⟨Z392,(R (R Z2025 u99 99) u101 101),Z3873,(R (R Z7644 u98 98) u101 101)⟩,⟨Z967,(R u112 Z2376 112),(R Z6868 u105 105),Z967⟩,⟨(R u96 Z1229 96),(R (R Z2994 u114 114) u121 121),(R Z7200 u74 74),(R u96 Z1229 96)⟩,⟨(R u89 Z1511 89),Z3491,(R Z7460 u99 99),(R u89 Z1511 89)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z2136,(R u97 Z4596 97),(R (R (R Z7734 u98 98) u99 99) u105 105)⟩,⟨(R u116 Z1031 116),(R u112 Z2435 112),(R Z6962 u99 99),(R u116 Z1031 116)⟩,⟨(R u89 Z1340 89),(R u116 Z3086 116),(R Z7224 u74 74),(R u89 Z1340 89)⟩,⟨(R u96 Z1599 96),Z3579,(R Z7502 u98 98),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨Z187,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3713,(R Z7550 u105 105)⟩,⟨(R Z723 u74 74),(R u48 Z2249 48),(R Z6465 u105 105),(R Z7816 u101 101)⟩,⟨(R u118 Z1128 118),(R (R u116 (R Z2680 u114 114) 116) u120 120),(R Z7050 u74 74),(R u118 Z1128 118)⟩,⟨(R u32 Z1425 32),(R u119 Z3254 119),(R (R Z7276 u74 74) u105 105),(R u32 Z1425 32)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1925,Z3829,(R Z7595 u98 98)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2314,Z6792,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z1184 119),(R u49 Z2898 49),(R Z7151 u101 101),(R u119 Z1184 119)⟩,⟨(R u89 Z1499 89),Z3351,(R Z7425 u99 99),(R u89 Z1499 89)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R u112 Z2061 112),(R u97 Z4024 97),(R (R Z7653 u99 99) u105 105)⟩,⟨Z989,(R u112 Z2387 112),(R (R Z6908 u74 74) u99 99),Z989⟩,⟨(R u96 Z1241 96),Z3015,(R (R Z7205 u74 74) u98 98),(R u96 Z1241 96)⟩,⟨(R u96 Z1546 96),Z3500,(R Z7473 u105 105),(R u96 Z1546 96)⟩⟩,⟨⟨Z591,Z2151,(R u97 Z4664 97),(R (R Z7747 u98 98) u101 101)⟩,⟨Z1042,(R u112 Z2472 112),(R (R Z6992 u98 98) u99 99),Z1042⟩,⟨Z1360,Z3105,(R (R Z7229 u74 74) u99 99),Z1360⟩,⟨(R u96 Z1603 96),Z3635,Z7510,(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3724,Z7566⟩,⟨Z765,(R u112 Z2273 112),(R Z6741 u105 105),Z7852⟩,⟨(R u118 Z1134 118),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R Z7075 u105 105),(R u118 Z1134 118)⟩,⟨(R u96 Z1444 96),(R u48 (R u32 Z3283 32) 48),Z7398,(R u96 Z1444 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u118 Z1970 118),Z3852,(R (R Z7605 u101 101) u105 105)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z2343 u101 101) u105 105),Z6816,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u119 Z1190 119),(R u49 Z2910 49),(R Z7188 u74 74),(R u119 Z1190 119)⟩,⟨(R u89 Z1503 89),Z3388,Z7432,(R u89 Z1503 89)⟩⟩,⟨⟨(R u9 Z465 9),(R u112 Z2074 112),(R u97 Z4096 97),(R Z7665 u101 101)⟩,⟨Z1016,(R u48 Z2402 48),(R Z6916 u74 74),Z1016⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z3035,(R Z7212 u74 74),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1556 96),Z3512,Z7489,(R u96 Z1556 96)⟩⟩,⟨⟨(R Z617 u74 74),(R (R Z2183 u98 98) u105 105),(R u97 Z4700 97),(R Z7767 u98 98)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 Z2478 112),(R (R Z7002 u99 99) u105 105),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u89 Z1390 89),(R (R Z3156 u117 117) u121 121),(R Z7236 u74 74),(R u89 Z1390 89)⟩,⟨(R u96 Z1607 96),Z3644,(R Z7528 u98 98),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨Z287,(R u116 Z1864 116),Z3763,(R Z7571 u105 105)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2281 112),(R (R Z6755 u74 74) u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1140 118),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),(R Z7110 u101 101),(R u118 Z1140 118)⟩,⟨(R u96 Z1452 96),(R u112 (R u96 Z3309 96) 112),Z7411,(R u96 Z1452 96)⟩⟩,⟨⟨Z382,Z1988,Z3861,(R Z7615 u105 105)⟩,⟨Z941,(R u48 Z2352 48),(R (R Z6849 u99 99) u105 105),Z941⟩,⟨Z1201,Z2985,(R (R Z7193 u74 74) u99 99),Z1201⟩,⟨Z1507,Z3439,(R Z7450 u98 98),Z1507⟩⟩,⟨⟨Z478,Z2095,(R u97 Z4288 97),(R Z7672 u105 105)⟩,⟨Z1027,(R u112 Z2430 112),(R Z6952 u105 105),Z1027⟩,⟨(R Z1330 u25 25),(R (R Z3051 u115 115) u121 121),(R (R Z7217 u74 74) u98 98),(R Z1330 u25 25)⟩,⟨(R u96 Z1560 96),Z3524,(R Z7494 u105 105),(R u96 Z1560 96)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2189,(R Z6185 u74 74),(R (R Z7779 u99 99) u105 105)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u112 Z2484 112),(R Z7020 u105 105),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z3190,(R (R (R Z7250 u74 74) u98 98) u105 105),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u96 Z1643 96),Z3661,(R Z7536 u99 99),(R u96 Z1643 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1723,Z3704,(R Z7544 u101 101)⟩,⟨Z706,(R (R Z2236 u99 99) u105 105),(R Z6423 u105 105),(R (R Z7800 u101 101) u105 105)⟩,⟨Z1124,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),(R (R Z7044 u74 74) u99 99),Z1124⟩,⟨(R u32 Z1418 32),(R u119 Z3248 119),(R (R (R Z7265 u74 74) u101 101) u105 105),(R u32 Z1418 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1896 u5 5) u33 33),Z3773,(R (R Z7589 u98 98) u101 101)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2309,Z6781,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1177,(R (R (R Z2862 u52 52) u54 54) u55 55),(R (R Z7137 u99 99) u101 101),Z1177⟩,⟨Z1486,Z3335,Z7420,Z1486⟩⟩,⟨⟨Z404,(R u48 Z2039 48),Z3875,(R (R Z7645 u98 98) u105 105)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2378 112),(R Z6902 u74 74),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1232 96),(R (R Z2996 u114 114) u121 121),(R Z7201 u74 74),(R u96 Z1232 96)⟩,⟨Z1516,Z3495,(R (R Z7461 u101 101) u105 105),Z1516⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z2144,(R u97 Z4632 97),(R (R Z7739 u98 98) u99 99)⟩,⟨(R u116 Z1034 116),(R u112 Z2436 112),(R Z6964 u105 105),(R u116 Z1034 116)⟩,⟨(R u89 Z1342 89),(R u116 Z3087 116),(R Z7225 u74 74),(R u89 Z1342 89)⟩,⟨(R u96 Z1600 96),Z3616,(R Z7504 u101 101),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1770,Z3715,(R Z7551 u105 105)⟩,⟨(R u75 Z761 75),(R u48 Z2253 48),(R Z6467 u105 105),(R Z7830 u105 105)⟩,⟨(R u118 Z1130 118),(R u49 Z2698 49),(R Z7052 u74 74),(R u118 Z1130 118)⟩,⟨(R u32 Z1430 32),(R u119 Z3255 119),(R (R Z7277 u74 74) u105 105),(R u32 Z1430 32)⟩⟩,⟨⟨Z335,Z1929,Z3830,(R (R Z7597 u99 99) u101 101)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2315,(R Z6798 u101 101),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z1187 119),(R u49 Z2901 49),(R Z7155 u105 105),(R u119 Z1187 119)⟩,⟨Z1500,Z3352,(R Z7426 u101 101),Z1500⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R u112 Z2065 112),(R u97 Z4028 97),(R Z7659 u99 99)⟩,⟨Z992,(R u112 Z2388 112),(R (R Z6909 u74 74) u101 101),Z992⟩,⟨(R u96 Z1244 96),(R Z3020 u51 51),(R (R Z7206 u74 74) u99 99),(R u96 Z1244 96)⟩,⟨(R u96 Z1547 96),Z3505,Z7486,(R u96 Z1547 96)⟩⟩,⟨⟨(R u75 Z599 75),Z2154,(R u97 Z4676 97),(R (R Z7751 u98 98) u105 105)⟩,⟨Z1044,(R u112 Z2473 112),(R (R Z6994 u98 98) u105 105),Z1044⟩,⟨(R (R Z1381 u11 11) u25 25),Z3124,(R (R Z7230 u74 74) u101 101),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u96 Z1604 96),Z3639,Z7511,(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨Z247,Z1818,Z3756,(R Z7568 u98 98)⟩,⟨(R u75 Z767 75),(R u112 Z2274 112),(R Z6750 u74 74),(R u75 Z767 75)⟩,⟨(R u118 Z1137 118),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),(R Z7088 u105 105),(R u118 Z1137 118)⟩,⟨(R u96 Z1446 96),(R u48 (R u32 Z3284 32) 48),(R Z7403 u101 101),(R u96 Z1446 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1972 u98 98) u101 101),Z3854,(R Z7609 u101 101)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z2346 u101 101) u105 105),(R Z6822 u105 105),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u119 Z1192 119),Z2946,(R Z7189 u74 74),(R u119 Z1192 119)⟩,⟨(R u89 Z1504 89),Z3397,Z7433,(R u89 Z1504 89)⟩⟩,⟨⟨(R u9 Z466 9),(R u9 Z2087 9),(R u97 Z4104 97),(R Z7666 u101 101)⟩,⟨Z1017,(R u48 Z2406 48),Z6933,Z1017⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z3046 u115 115) u121 121),(R Z7213 u74 74),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1557 96),Z3517,(R Z7491 u98 98),(R u96 Z1557 96)⟩⟩,⟨⟨(R u9 Z631 9),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R u97 Z4716 97) u120 120),(R Z7768 u98 98)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u112 Z2481 112),(R Z7008 u99 99),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u75 Z1394 75),(R (R Z3157 u117 117) u121 121),(R Z7237 u74 74),(R u75 Z1394 75)⟩,⟨(R u96 Z1608 96),Z3647,(R Z7529 u98 98),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨Z289,(R (R Z1866 u98 98) u99 99),Z3765,Z7575⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2285 112),(R (R Z6756 u74 74) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 Z1141 118),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),(R Z7111 u105 105),(R u118 Z1141 118)⟩,⟨(R u96 Z1456 96),Z3318,(R Z7413 u98 98),(R u96 Z1456 96)⟩⟩,⟨⟨Z385,Z1990,Z3862,(R Z7616 u105 105)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2359 48),(R (R Z6856 u101 101) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1206 32),Z2988,(R (R Z7194 u74 74) u101 101),(R u32 Z1206 32)⟩,⟨Z1508,Z3452,(R Z7451 u98 98),Z1508⟩⟩,⟨⟨(R u75 Z544 75),(R u9 Z2096 9),(R (R u97 Z4300 97) u120 120),Z7686⟩,⟨(R u116 Z1028 116),(R u112 Z2432 112),Z6956,(R u116 Z1028 116)⟩,⟨(R u89 Z1335 89),Z3052,(R (R Z7218 u74 74) u99 99),(R u89 Z1335 89)⟩,⟨(R u96 Z1561 96),Z3525,Z7498,(R u96 Z1561 96)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2203,Z6352,(R (R Z7780 u99 99) u105 105)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u112 Z2487 112),(R Z7021 u105 105),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u89 (R u75 Z1402 75) 89),(R u118 Z3192 118),(R (R Z7256 u74 74) u98 98),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u96 Z1644 96),Z3663,(R Z7537 u99 99),(R u96 Z1644 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3706,(R Z7545 u101 101)⟩,⟨Z707,(R u48 Z2243 48),Z6441,(R (R Z7801 u101 101) u105 105)⟩,⟨(R u118 Z1125 118),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),(R (R Z7045 u74 74) u101 101),(R u118 Z1125 118)⟩,⟨(R u32 Z1419 32),(R u119 Z3251 119),(R (R Z7271 u74 74) u101 101),(R u32 Z1419 32)⟩⟩,⟨⟨Z300,(R (R Z1897 u5 5) u33 33),Z3774,(R (R Z7590 u98 98) u105 105)⟩,⟨Z883,Z2312,(R Z6784 u99 99),Z883⟩,⟨(R u119 Z1178 119),(R (R Z2866 u52 52) u54 54),(R (R Z7138 u99 99) u105 105),(R u119 Z1178 119)⟩,⟨(R u89 Z1497 89),Z3337,Z7422,(R u89 Z1497 89)⟩⟩,⟨⟨Z405,(R u48 Z2050 48),Z3877,(R Z7651 u98 98)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2385 112),(R Z6904 u74 74),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1235 96),(R (R Z2997 u114 114) u121 121),(R Z7202 u74 74),(R u96 Z1235 96)⟩,⟨(R u32 Z1520 32),Z3496,(R Z7471 u105 105),(R u32 Z1520 32)⟩⟩,⟨⟨Z565,Z2145,(R u97 Z4656 97),(R (R Z7740 u98 98) u99 99)⟩,⟨(R u116 Z1035 116),(R u112 Z2437 112),Z6969,(R u116 Z1035 116)⟩,⟨Z1348,(R u116 Z3092 116),(R Z7226 u74 74),Z1348⟩,⟨(R u96 Z1601 96),Z3632,(R Z7505 u105 105),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3719,Z7564⟩,⟨(R u75 Z762 75),(R u48 Z2255 48),(R (R Z6536 u98 98) u99 99),(R Z7831 u105 105)⟩,⟨(R u118 Z1131 118),(R u49 Z2699 49),Z7069,(R u118 Z1131 118)⟩,⟨(R u32 Z1432 32),Z3260,(R Z7291 u74 74),(R u32 Z1432 32)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1931,Z3831,(R (R Z7598 u99 99) u105 105)⟩,⟨Z920,Z2337,(R Z6799 u105 105),Z920⟩,⟨Z1188,(R u49 Z2904 49),(R Z7156 u105 105),Z1188⟩,⟨Z1501,Z3357,(R Z7427 u105 105),Z1501⟩⟩,⟨⟨(R u9 Z460 9),(R u112 Z2067 112),(R u97 Z4032 97),(R (R Z7660 u101 101) u105 105)⟩,⟨Z1010,(R u112 Z2389 112),(R (R Z6910 u74 74) u105 105),Z1010⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z3021 u51 51),(R (R Z7207 u74 74) u101 101),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u96 Z1548 96),Z3506,Z7487,(R u96 Z1548 96)⟩⟩,⟨⟨(R u75 Z600 75),Z2156,(R (R u97 Z4680 97) u120 120),(R (R Z7752 u98 98) u105 105)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2476 112),(R Z7000 u98 98),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1383 u11 11) u25 25),(R (R Z3152 u117 117) u121 121),(R (R Z7231 u74 74) u105 105),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u96 Z1605 96),Z3641,(R (R Z7523 u98 98) u101 101),(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z1822,Z3759,(R Z7569 u99 99)⟩,⟨(R u75 Z769 75),(R u112 Z2275 112),(R Z6751 u74 74),(R u75 Z769 75)⟩,⟨Z1138,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),(R Z7100 u105 105),Z1138⟩,⟨(R u96 Z1450 96),(R u112 (R u96 Z3300 96) 112),(R Z7404 u105 105),(R u96 Z1450 96)⟩⟩,⟨⟨Z378,Z1977,Z3855,(R Z7610 u101 101)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z2347 u101 101) u105 105),(R (R Z6841 u98 98) u105 105),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u119 Z1194 119),Z2956,(R Z7190 u74 74),(R u119 Z1194 119)⟩,⟨(R u89 Z1505 89),Z3433,(R (R Z7444 u98 98) u99 99),(R u89 Z1505 89)⟩⟩,⟨⟨(R u9 Z469 9),(R u9 Z2090 9),(R u97 Z4164 97),(R Z7670 u105 105)⟩,⟨(R u116 Z1019 116),(R u112 Z2428 112),(R Z6937 u99 99),(R u116 Z1019 116)⟩,⟨Z1307,(R (R Z3047 u115 115) u121 121),(R Z7214 u74 74),Z1307⟩,⟨(R u96 Z1558 96),Z3519,(R Z7492 u99 99),(R u96 Z1558 96)⟩⟩,⟨⟨Z647,(R (R (R Z2186 u74 74) u98 98) u105 105),(R Z6073 u105 105),(R (R (R Z7769 u99 99) u101 101) u105 105)⟩,⟨(R (R Z1090 u81 81) u117 117),(R u112 Z2482 112),(R (R Z7009 u101 101) u105 105),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u89 (R u75 Z1398 75) 89),(R Z3179 u54 54),(R (R (R Z7248 u74 74) u98 98) u99 99),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u32 Z1633 32),Z3649,(R (R Z7531 u99 99) u101 101),(R u32 Z1633 32)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z1873,Z3767,Z7576⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2286 112),(R (R Z6757 u74 74) u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1142,(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z7116,Z1142⟩,⟨(R u96 Z1457 96),Z3322,(R Z7414 u99 99),(R u96 Z1457 96)⟩⟩,⟨⟨Z386,(R u119 Z2013 119),Z3866,(R Z7617 u105 105)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2363 48),(R Z6866 u105 105),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1216 32),Z2991,(R (R Z7195 u74 74) u105 105),(R u32 Z1216 32)⟩,⟨(R u89 Z1509 89),Z3488,(R (R Z7454 u99 99) u105 105),(R u89 Z1509 89)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u9 Z2099 9),(R (R u97 Z4408 97) u120 120),Z7687⟩,⟨Z1029,(R u112 Z2433 112),Z6957,Z1029⟩,⟨(R u89 Z1337 89),Z3075,(R (R Z7219 u74 74) u101 101),(R u89 Z1337 89)⟩,⟨(R u32 Z1574 32),Z3569,Z7499,(R u32 Z1574 32)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z2212 u11 11),(R Z6368 u99 99),(R (R Z7781 u99 99) u105 105)⟩,⟨Z1095,(R u49 Z2499 49),(R Z7039 u74 74),Z1095⟩,⟨(R u75 Z1403 75),(R u118 Z3193 118),(R (R (R Z7257 u74 74) u99 99) u101 101),(R u75 Z1403 75)⟩,⟨(R u96 Z1649 96),Z3665,(R Z7538 u99 99),(R u96 Z1649 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3708,(R Z7549 u105 105)⟩,⟨(R Z720 u74 74),(R u48 Z2247 48),Z6443,(R (R Z7802 u101 101) u105 105)⟩,⟨Z1127,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7046 u74 74) u105 105),Z1127⟩,⟨(R u32 Z1424 32),Z3253,(R (R Z7275 u74 74) u105 105),(R u32 Z1424 32)⟩⟩,⟨⟨Z309,Z1924,Z3823,(R Z7594 u98 98)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2313,(R Z6786 u105 105),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u119 Z1181 119),(R u49 Z2895 49),(R (R Z7145 u101 101) u105 105),(R u119 Z1181 119)⟩,⟨(R u89 Z1498 89),Z3339,(R Z7424 u98 98),(R u89 Z1498 89)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R u112 Z2058 112),Z3881,(R (R Z7652 u99 99) u101 101)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2386 112),(R Z6905 u74 74),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1238 96),Z2999,(R Z7203 u74 74),(R u96 Z1238 96)⟩,⟨(R u32 Z1530 32),Z3498,(R Z7472 u105 105),(R u32 Z1530 32)⟩⟩,⟨⟨(R Z588 u11 11),Z2146,(R (R u97 Z4660 97) u120 120),(R (R (R Z7741 u98 98) u101 101) u105 105)⟩,⟨Z1036,(R u48 Z2471 48),(R Z6975 u105 105),Z1036⟩,⟨(R Z1359 u74 74),Z3101,(R (R Z7228 u74 74) u98 98),(R Z1359 u74 74)⟩,⟨(R u96 Z1602 96),Z3633,Z7509,(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3722,Z7565⟩,⟨(R u75 Z763 75),(R u48 Z2261 48),(R Z6724 u105 105),(R Z7832 u105 105)⟩,⟨Z1133,(R u49 Z2700 49),(R Z7073 u99 99),Z1133⟩,⟨(R u96 Z1440 96),(R u48 (R u32 Z3280 32) 48),(R Z7292 u74 74),(R u96 Z1440 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u118 Z1966 118),Z3842,(R Z7603 u99 99)⟩,⟨(R (R Z931 u81 81) u114 114),(R (R Z2342 u101 101) u105 105),(R Z6811 u105 105),(R (R Z931 u81 81) u114 114)⟩,⟨(R u119 Z1189 119),(R u49 Z2907 49),(R Z7157 u105 105),(R u119 Z1189 119)⟩,⟨Z1502,Z3378,Z7431,Z1502⟩⟩,⟨⟨(R u9 Z463 9),(R u112 Z2071 112),(R u97 Z4044 97),(R Z7664 u101 101)⟩,⟨(R Z1014 u52 52),(R u112 Z2390 112),(R Z6914 u74 74),(R Z1014 u52 52)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z3023 u51 51),(R (R Z7208 u74 74) u105 105),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1549 96),Z3510,Z7488,(R u96 Z1549 96)⟩⟩,⟨⟨Z611,Z2159,(R (R u97 Z4696 97) u120 120),(R (R Z7753 u98 98) u105 105)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u112 Z2477 112),(R (R Z7001 u99 99) u101 101),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u89 (R u75 Z1389 75) 89),(R (R Z3153 u117 117) u121 121),(R Z7235 u74 74),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u96 Z1606 96),Z3642,(R (R Z7524 u98 98) u105 105),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R u116 Z1863 116),Z3760,(R Z7570 u101 101)⟩,⟨Z774,(R u112 Z2279 112),(R Z6752 u74 74),Z774⟩,⟨(R u118 Z1139 118),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7109 u99 99),(R u118 Z1139 118)⟩,⟨(R u96 Z1451 96),(R u112 (R u96 Z3306 96) 112),Z7410,(R u96 Z1451 96)⟩⟩,⟨⟨Z380,Z1978,Z3857,(R Z7611 u101 101)⟩,⟨Z936,Z2348,(R (R Z6848 u99 99) u101 101),Z936⟩,⟨Z1195,(R Z2970 u50 50),(R (R Z7192 u74 74) u98 98),Z1195⟩,⟨Z1506,Z3436,(R (R Z7446 u98 98) u105 105),Z1506⟩⟩,⟨⟨Z475,(R u9 Z2093 9),(R u97 Z4236 97),(R Z7671 u105 105)⟩,⟨(R u116 Z1025 116),(R u112 Z2429 112),(R Z6939 u105 105),(R u116 Z1025 116)⟩,⟨Z1327,(R (R Z3049 u115 115) u121 121),(R Z7215 u74 74),Z1327⟩,⟨(R u96 Z1559 96),Z3521,(R Z7493 u101 101),(R u96 Z1559 96)⟩⟩,⟨⟨Z654,(R (R (R Z2187 u74 74) u98 98) u105 105),(R Z6075 u105 105),(R (R Z7775 u99 99) u101 101)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u112 Z2483 112),(R Z7019 u105 105),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u89 Z1399 89),(R u118 Z3189 118),(R (R (R Z7249 u74 74) u98 98) u101 101),(R u89 Z1399 89)⟩,⟨(R u32 Z1642 32),Z3651,(R (R Z7532 u99 99) u105 105),(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z1879,Z3769,Z7577⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2287 112),(R Z6763 u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1148,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7117,Z1148⟩,⟨(R u96 Z1458 96),Z3326,(R Z7415 u101 101),(R u96 Z1458 96)⟩⟩,⟨⟨Z391,(R u119 Z2023 119),Z3868,(R (R Z7643 u98 98) u99 99)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2375 112),(R Z6867 u105 105),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1221 32),(R (R Z2993 u114 114) u121 121),(R Z7199 u74 74),(R u32 Z1221 32)⟩,⟨(R u89 Z1510 89),Z3489,(R Z7458 u99 99),(R u89 Z1510 89)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z2104 u33 33),(R (R u97 Z4500 97) u120 120),(R (R (R Z7733 u98 98) u99 99) u101 101)⟩,⟨(R u116 Z1030 116),(R u112 Z2434 112),Z6959,(R u116 Z1030 116)⟩,⟨(R u89 Z1338 89),(R u116 Z3080 116),(R (R Z7220 u74 74) u105 105),(R u89 Z1338 89)⟩,⟨(R u32 Z1577 32),Z3572,Z7500,(R u32 Z1577 32)⟩⟩,⟨⟨Z697,(R u75 Z2225 75),(R Z6412 u98 98),(R Z7795 u99 99)⟩,⟨Z1101,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7040 u74 74),Z1101⟩,⟨(R u75 Z1405 75),Z3207,(R (R (R Z7258 u74 74) u99 99) u105 105),(R u75 Z1405 75)⟩,⟨(R u96 Z1652 96),Z3668,(R (R Z7539 u101 101) u105 105),(R u96 Z1652 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12781 ok12781)
