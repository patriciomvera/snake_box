import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s27623 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 8043537100045640073232) (lf 9002920928561263624234) (lf 22541666230281)) (node (lf 93089501971846011145191444) (lf 9371756729744811786280) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 49483795300435) (lf 108862456250404) (lf 49483795300435) (lf 49483795300435)) (node (lf 2007157) (lf 8707664921597154050062) (lf 2007157) (lf 2007157))) (node (node (lf 117659959230615) (lf 7895918115857467949080) (lf 135253487173706) (lf 117659959230615)) (node (lf 67624059232283) (lf 9371846803936382615596) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 1098989370558283850) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140411) (lf 13556596756) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1318945) (lf 7379454319987958022172) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 9298122883533751631926) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 129749620129800) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 747682203089272858) (lf 3522841) (lf 3522841))) (node (node (lf 129754989961386) (lf 8855419025868775440412) (lf 129754989961386) (lf 129754989961386)) (node (lf 119860593524939) (lf 141301337702412) (lf 119860593524939) (lf 119860593524939)) (node (lf 1941739) (lf 294924) (lf 1941739) (lf 1941739)) (node (lf 3506553) (lf 945853783786012708) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1171471) (lf 7379481334988652527632) (lf 9224480015829785559082) (lf 1171471)) (node (lf 65424633258007) (lf 9298059825442386935848) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544200349672429731860) (lf 765703206922960934) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1117027414004367540) (lf 9003074035555431710734) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 50031738724379) (lf 7822194189957278826520) (lf 137454792163436) (lf 50031738724379)) (node (lf 138001394393243) (lf 9371927868729675431980) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278171) (lf 17248977012) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732019261) (lf 693636808403271702) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 29689901285415) (lf 9297933718055750565916) (lf 29689901285415) (lf 29689901285415)) (node (lf 1548473) (lf 9371927876426256826426) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 909824986230177800) (lf 8523603999) (lf 8523603999)) (node (lf 3506485) (lf 7305712378589747757082) (lf 3506485) (lf 3506485))) (node (node (lf 96218744414351) (lf 7896017198347805163550) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906513101) (lf 10805690382) (lf 15906513101) (lf 15906513101)) (node (lf 139104396091597) (lf 945853783786012684) (lf 139104396091597) (lf 139104396091597)) (node (lf 5756068777307456864272) (lf 1098989367538040868) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 927837191354318991) (lf 8043618164838932889616) (lf 129754318340146) (lf 927837191354318991)) (node (lf 135801968418967) (lf 9371900844932887904296) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 11408850977) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 111055640756244) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069845) (lf 7379535382582227583000) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124077) (lf 7527091336166825705524) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 137447140851720) (lf 138003542139091) (lf 138003542139091)) (node (lf 2089087) (lf 7453250300183650320406) (lf 2089087) (lf 2089087))) (node (node (lf 101166882300070) (lf 7527091322972686172188) (lf 101166882300070) (lf 101166882300070)) (node (lf 47834058006599) (lf 10805583892) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 1098993765584617480) (lf 729169) (lf 729169)) (node (lf 3457357) (lf 9076743924857162055706) (lf 3457357) (lf 3457357))) (node (node (lf 11879702701) (lf 7600977379558972555294) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 270356) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114685647) (lf 1098993765584617484) (lf 17114685647) (lf 17114685647)) (node (lf 6346382602065745772560) (lf 1126034055449444388) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 46181367611413) (lf 6198808653873847435288) (lf 9002956972751445442630) (lf 46181367611413)) (node (lf 8120639529) (lf 7600869300864496861228) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 1125997774183022642) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315284696) (lf 1107978974740693012) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 34636696838159) (lf 6420178592157042720796) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091053) (lf 9371873829932193398836) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 10066509832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105593) (lf 8707773012386257649686) (lf 2105593) (lf 2105593))) (node (node (lf 128655344124075) (lf 8855337961075482624028) (lf 128655344124075) (lf 128655344124075)) (node (lf 12101460473106039095304) (lf 115459526115336) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1712289) (lf 2416082956) (lf 1712289) (lf 1712289)) (node (lf 3440993) (lf 11140382756) (lf 3440993) (lf 3440993))) (node (node (lf 3892756531) (lf 7822194198753371848744) (lf 3892756531) (lf 3892756531)) (node (lf 5436448841) (lf 801729254693158938) (lf 5436448841) (lf 5436448841)) (node (lf 16175177937) (lf 1107963581577723918) (lf 16175177937) (lf 16175177937)) (node (lf 6346391609265000529936) (lf 137450094542886) (lf 6346391609265000529936) (lf 6346391609265000529936))))) (node (node (node (node (lf 21991843299337) (lf 6641602564839673528336) (lf 8707809052178392956970) (lf 21991843299337)) (node (lf 134702591025331) (lf 7822239234749645635624) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953392339) (lf 1318948) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566549) (lf 9224263827654508593166) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759301653) (lf 6641584554839210524696) (lf 9224471026222716846154) (lf 31337759301653)) (node (lf 32439015923739) (lf 8043699245025388494892) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384981) (lf 14094180434) (lf 14564384981) (lf 14564384981)) (node (lf 140204578791611) (lf 1126010965704917012) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270353) (lf 7895963154052764991516) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 9372080996614564446262) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 801731996492808200) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 909811792090529818) (lf 3473693) (lf 3473693))) (node (node (lf 26941189349391) (lf 6715371534432717832222) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 135250735710220) (lf 1679437) (lf 1679437)) (node (lf 2056427) (lf 137447141048332) (lf 2056427) (lf 2056427)) (node (lf 3416479) (lf 1107983372787269668) (lf 3416479) (lf 3416479)))) (node (node (node (lf 43433863667727) (lf 7527082309176361648144) (lf 9224263847445717893170) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 7896125290236420390952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771155) (lf 909818394999078950) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 747680004065902612) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 49481915793435) (lf 7379481339386699038744) (lf 9076897092324469669996) (lf 49481915793435)) (node (lf 138001528610987) (lf 7896026214343152943150) (lf 138001528610987) (lf 138001528610987)) (node (lf 52232909905995) (lf 16778535034) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672121417788) (lf 765694402843934742) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100617059377319) (lf 7600842270470639566876) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 8043735291414593568844) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 1107983372787269640) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 9224173762259030786074) (lf 3391803) (lf 3391803))) (node (node (lf 105015105872015) (lf 8043600158137004769310) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 1125988427059118094) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063399416012) (lf 13288128524) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 6420151563962208682000) (lf 1062964968028782628) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 44533509398537) (lf 7896125277042280857616) (lf 9003074055346641010738) (lf 44533509398537)) (node (lf 135801968320663) (lf 9298239969427482083368) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1098971778372239402) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805189939383) (lf 134148203511828) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280084) (lf 7896107267041817853976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 7600896326860307644468) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 84664140333064) (lf 138003676356819) (lf 138003676356819)) (node (lf 17114816759) (lf 9224137731262988501014) (lf 17114816759) (lf 17114816759))) (node (node (lf 12349472937) (lf 7527109337371195686940) (lf 12349472937) (lf 12349472937)) (node (lf 5772001351) (lf 88520215609352) (lf 5772001351) (lf 5772001351)) (node (lf 1827033) (lf 16375513096) (lf 1827033) (lf 1827033)) (node (lf 3424597) (lf 137449289236506) (lf 3424597) (lf 3424597))) (node (node (lf 11879686313) (lf 8043744273325080887326) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 135250735710228) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114652847) (lf 16509747212) (lf 17114652847) (lf 17114652847)) (node (lf 6862891436130552741904) (lf 7453286337776762372134) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 30238650343447) (lf 6862891440528599253016) (lf 135253218738246) (lf 30238650343447)) (node (lf 12416639129) (lf 9371756731943835041836) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 13288874054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410180837560) (lf 945853783786012692) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 86441664369572614550765582) (lf 7526983236581629083676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 9371909858729212428340) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 945840589646282760) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 8707809041183276679190) (lf 3482023) (lf 3482023))) (node (node (lf 59926403964965) (lf 7896125283639350624284) (lf 59926403964965) (lf 59926403964965)) (node (lf 118761216090310) (lf 129753177489416) (lf 118761216090310) (lf 118761216090310)) (node (lf 1990891) (lf 801723200399654924) (lf 1990891) (lf 1990891)) (node (lf 3539297) (lf 1125991174495322148) (lf 3539297) (lf 3539297))) (node (node (lf 1089973376620331187) (lf 6641611585233067819048) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448525) (lf 10805788698) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597390000) (lf 801718802353258510) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 7822131135164449013776) (lf 7748434245155675324458) (lf 7822131135164449013776) (lf 7822131135164449013776))))) (node (node (node (node (lf 24740957921293) (lf 7527046280379342618640) (lf 129753781469226) (lf 24740957921293)) (node (lf 134153036562613) (lf 7822257249148155150376) (lf 134153036562613) (lf 134153036562613)) (node (lf 119861130461395) (lf 134148203511841) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664576213) (lf 115458251046926) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210772) (lf 7600815246673852039192) (lf 137453047332946) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665770) (lf 8043708252224643252268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 1108000964973576225) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134010) (lf 15838576660) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319057) (lf 6641602571436743295004) (lf 1319057) (lf 1319057)) (node (lf 1056831) (lf 8043699252721969889338) (lf 1056831) (lf 1056831)) (node (lf 6376087631) (lf 909820588183601160) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 1107970178647621658) (lf 3490079) (lf 3490079))) (node (node (lf 34637770711055) (lf 6420241643651337650206) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285802504266) (lf 725164211931660302) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250155) (lf 801734195516096524) (lf 16846250155) (lf 16846250155)) (node (lf 3539325) (lf 13288128548) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42884040736783) (lf 8043591143241168617488) (lf 9002920932959310135346) (lf 42884040736783)) (node (lf 101717107859607) (lf 7896134297435675148328) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443449557) (lf 17248337958) (lf 16443449557) (lf 16443449557)) (node (lf 69277286588502) (lf 10334978068) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 102265185861787) (lf 7379508360984463310872) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001260044443) (lf 8855337970971087274030) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626341195803) (lf 1108019659557224564) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067180221) (lf 945838390623109142) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 126456052383911) (lf 7379508363183486566428) (lf 126456052383911) (lf 126456052383911)) (node (lf 2105521) (lf 9371927886321861476428) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 1098987168514752520) (lf 17114587343) (lf 17114587343)) (node (lf 3473729) (lf 8707755000186771390490) (lf 3473729) (lf 3473729))) (node (node (lf 1450033) (lf 7822257243650597011486) (lf 1450033) (lf 1450033)) (node (lf 52232104534031) (lf 91270269943828) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734827) (lf 1126008766681628684) (lf 17114734827) (lf 17114734827)) (node (lf 7600743184681767469072) (lf 15838576676) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 114910844559503) (lf 7822347307946563190800) (lf 9224480020227832070194) (lf 114910844559503)) (node (lf 9076653869361651826838) (lf 7527055302971760164908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 909824992068845618) (lf 119311441748119) (lf 119311441748119)) (node (lf 9150697582724241866934) (lf 891803990382395412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 120958896832669) (lf 7896134288639582126104) (lf 120958896832669) (lf 120958896832669)) (node (lf 12685107381) (lf 7600977391653600460852) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 108856348934152) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 8707664925995200561174) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3892674603) (lf 8043618171436002656284) (lf 3892674603) (lf 3892674603)) (node (lf 117661570236615) (lf 88521021014024) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810649) (lf 1108015258624950280) (lf 1810649) (lf 1810649)) (node (lf 3424599) (lf 9076897047244492931098) (lf 3424599) (lf 3424599))) (node (node (lf 16174686377) (lf 9371927861033094037534) (lf 16174686377) (lf 16174686377)) (node (lf 14966972615) (lf 765700457405693974) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262452797614) (lf 1126034055449444364) (lf 1144046262452797614) (lf 1144046262452797614)) (node (lf 7822122127965194256400) (lf 9076689888258703278118) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 29688827412503) (lf 8043483061248158040088) (lf 9224471024023693590598) (lf 29688827412503)) (node (lf 16711622837) (lf 7896026213243641315372) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 1107994370789785670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727731871803) (lf 909835981346619412) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122606218076303) (lf 8043492070646436053020) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 9371846809433940754486) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 1125984577425457160) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 129752439291926) (lf 3457297) (lf 3457297))) (node (node (lf 90673421238059478307651596) (lf 8855364982673246896156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 49483258363979) (lf 10804690956) (lf 49483258363979) (lf 49483258363979)) (node (lf 958501) (lf 1125982378402168844) (lf 958501) (lf 958501)) (node (lf 3457393) (lf 945849385739436068) (lf 3457393) (lf 3457393))) (node (node (lf 1482805) (lf 8043564134837543878696) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1125988427864424474) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 91268994875406) (lf 16443662515) (lf 16443662515)) (node (lf 6420223621556246741008) (lf 9076599818465178959914) (lf 6420223621556246741008) (lf 6420223621556246741008))))) (node (node (node (node (lf 24191134990349) (lf 8043555114444149587984) (lf 9003074050948594499626) (lf 24191134990349)) (node (lf 65424767508503) (lf 7600959370658021179432) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 135250735710244) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 129751902421006) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118759605141657) (lf 9371702677753190219800) (lf 9224471030620763357266) (lf 118759605141657)) (node (lf 103916399648923) (lf 8043735273822407524396) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564270233) (lf 1126015366369067090) (lf 14564270233) (lf 14564270233)) (node (lf 9372076526007534436538) (lf 1099008059235991572) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3557138469) (lf 7600833263271384809500) (lf 3557138469) (lf 3557138469)) (node (lf 1564857) (lf 8043744288718243676218) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 1098971775351734280) (lf 8523604055) (lf 8523604055)) (node (lf 3506477) (lf 7748380193164053757978) (lf 3506477) (lf 3506477))) (node (node (lf 97318524477583) (lf 7895981169550786134046) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 801729253887852558) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 11408850956) (lf 68727060930605) (lf 68727060930605)) (node (lf 3441023) (lf 1126008766681628708) (lf 3441023) (lf 3441023)))) (node (node (node (lf 113811198828687) (lf 7896026197850478526480) (lf 8707809056576439468082) (lf 113811198828687)) (node (lf 105015642841239) (lf 9371873823335123632168) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106587207) (lf 801734202965245994) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775538391) (lf 91262015537172) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 119859250970779) (lf 9371756720948718764056) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224227824150619963546) (lf 9150548926545760272430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626072629275) (lf 2416017416) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131196) (lf 1107967979624366102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31338833174565) (lf 7896017197248293535772) (lf 31338833174565) (lf 31338833174565)) (node (lf 1745097) (lf 9371927890719907987540) (lf 1745097) (lf 1745097)) (node (lf 778321) (lf 1062960569982205960) (lf 778321) (lf 778321)) (node (lf 3424585) (lf 111061009776666) (lf 3424585) (lf 3424585))) (node (node (lf 3288703017) (lf 9150422816960100646942) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 108862456250388) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175128751) (lf 1098989367538040844) (lf 16175128751) (lf 16175128751)) (node (lf 9297843639466133225488) (lf 1099008059235991588) (lf 9297843639466133225488) (lf 9297843639466133225488)))) (node (node (node (lf 46731190542357) (lf 9298113855443775946768) (lf 9002920943954426413126) (lf 46731190542357)) (node (lf 3825639465) (lf 6715425585324827770924) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068499) (lf 11946434610) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 945849385739436052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915351) (lf 8043744270026546003992) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685058221) (lf 9371864822732938641460) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 135247849226248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 108861718052886) (lf 1056889) (lf 1056889))) (node (node (lf 102266259734699) (lf 9371783744745506291740) (lf 102266259734699) (lf 102266259734699)) (node (lf 1646665) (lf 97867339808776) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 891790796242665484) (lf 1777873) (lf 1777873)) (node (lf 3473755) (lf 801731996492808228) (lf 3473755) (lf 3473755))) (node (node (lf 32439284441139) (lf 6862963506918730334248) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 1062938032812687382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144042963649282222) (lf 945833992576466958) (lf 1144042963649282222) (lf 1144042963649282222)) (node (lf 9150287701274697891856) (lf 9076743931454231822374) (lf 9150287701274697891856) (lf 9150287701274697891856)))) (node (node (node (lf 118209782210711) (lf 6420178589958019465240) (lf 9076743951245441122378) (lf 118209782210711)) (node (lf 1531963) (lf 7822257251347178405932) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 13556596769) (lf 5973401673) (lf 5973401673)) (node (lf 68177976049722) (lf 1098987168514752532) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 8191075032088930599054) (lf 9371657643955939688476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 9371864823832450269238) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 108856349065224) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 9003074039953478221846) (lf 3408153) (lf 3408153))) (node (node (lf 103365905588394) (lf 8043744272225569259548) (lf 103365905588394) (lf 103365905588394)) (node (lf 120410416455883) (lf 97867339808780) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892519) (lf 97859890610188) (lf 1892519) (lf 1892519)) (node (lf 3408249) (lf 1107978974740693028) (lf 3408249) (lf 3408249))) (node (node (lf 29140480991253) (lf 7527082322370501181480) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 93461307228193) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 8707628892800135020558) (lf 16846315731) (lf 16846315731)) (node (lf 7527028265980833103888) (lf 8707755008982864412714) (lf 7527028265980833103888) (lf 7527028265980833103888)))))) (node (node (node (node (node (lf 40133852274697) (lf 9297915697060171284496) (lf 9076707904856236048426) (lf 40133852274697)) (node (lf 93091568025198314593337380) (lf 7379517376979811090472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5772050515) (lf 108860308766756) (lf 5772050515) (lf 5772050515)) (node (lf 8389599349) (lf 9002812826777043746830) (lf 8389599349) (lf 8389599349))) (node (node (lf 117659959279767) (lf 8043492068447412797464) (lf 137452510462026) (lf 117659959279767)) (node (lf 34638576115755) (lf 7600977387255553949740) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 1107996569813041226) (lf 8120901705) (lf 8120901705)) (node (lf 139105067163867) (lf 1062960569982205972) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 270367) (lf 7527028272577902870556) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 9371927874227233570870) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 134148203511816) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 765696601867190298) (lf 3375389) (lf 3375389))) (node (node (lf 129754989985965) (lf 9150566931048665137180) (lf 129754989985965) (lf 129754989985965)) (node (lf 128656686547147) (lf 129749620105228) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846266603) (lf 129749620129804) (lf 16846266603) (lf 16846266603)) (node (lf 3539321) (lf 11945787428) (lf 3539321) (lf 3539321)))) (node (node (node (lf 25840603766799) (lf 7527055287578597376016) (lf 7748524321546269409330) (lf 25840603766799)) (node (lf 65425170161687) (lf 9371846801737359360040) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400632852) (lf 1157518573862993958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513849524) (lf 9224434964440348983310) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 50031738740763) (lf 7895981166252251250712) (lf 135256305746036) (lf 50031738740763)) (node (lf 105015911276715) (lf 7527082325669036064814) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626206978123) (lf 16509747233) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419804) (lf 84672461881366) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3087335463) (lf 9371720694350722990108) (lf 3087335463) (lf 3087335463)) (node (lf 1548465) (lf 8855392028460266979400) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 945853783786012680) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 7748434236359582302234) (lf 3359031) (lf 3359031))) (node (node (lf 11745452199) (lf 8043591150937750011934) (lf 11745452199) (lf 11745452199)) (node (lf 15906611405) (lf 17248141326) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 11945787404) (lf 139104396091565) (lf 139104396091565)) (node (lf 5829855753602429288464) (lf 1107996566926999588) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 113261375897743) (lf 7822320286348798918672) (lf 134152364916786) (lf 113261375897743)) (node (lf 105015642742935) (lf 8855401018067335692328) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 11409563690) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 115454224138260) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 33537051025421) (lf 8043618169236979400728) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 7896026217641687826484) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 9529573384) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186634616894) (lf 93468555034646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11812544678) (lf 7896026204447548293148) (lf 11812544678) (lf 11812544678)) (node (lf 47284235075655) (lf 93469293944874) (lf 47284235075655) (lf 47284235075655)) (node (lf 1056857) (lf 1108000964973576200) (lf 1056857) (lf 1056857)) (node (lf 3359055) (lf 129752707727386) (lf 3359055) (lf 3359055))) (node (node (lf 11879702697) (lf 8043699237328807100446) (lf 11879702697) (lf 11879702697)) (node (lf 14027448463) (lf 129753177489428) (lf 14027448463) (lf 14027448463)) (node (lf 17114685615) (lf 1126015363751493644) (lf 17114685615) (lf 17114685615)) (node (lf 6420169578360718196752) (lf 1126035154961088548) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 46182978224149) (lf 6346382606463792283672) (lf 9224317901636362715206) (lf 46182978224149)) (node (lf 8120639513) (lf 7822230229749414133804) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 909835987185123398) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315284664) (lf 1125993373518610452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882882575) (lf 6641539521041959993372) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091037) (lf 8043735278220454035508) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956382669815962) (lf 1062931982679457800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 9002920917566147346454) (lf 2105585) (lf 2105585))) (node (node (lf 1417261) (lf 9298059818845317169180) (lf 1417261) (lf 1417261)) (node (lf 1477229061658451976) (lf 115457378631688) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 9445732885817342951584) (lf 108856348934156) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473761) (lf 1062940778772611108) (lf 3473761) (lf 3473761))) (node (node (lf 102816619602099) (lf 7895981175048344272936) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 891801247240732698) (lf 5436448785) (lf 5436448785)) (node (lf 16175177905) (lf 82472901722126) (lf 16175177905) (lf 16175177905)) (node (lf 6862900443329807499280) (lf 9076861025044543668262) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 39584029343753) (lf 6715389541134645952528) (lf 9002956957358282653738) (lf 39584029343753)) (node (lf 134702859460787) (lf 7896026211044618059816) (lf 134702859460787) (lf 134702859460787)) (node (lf 133605361361107) (lf 1056804) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389566517) (lf 111060204470286) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945346069) (lf 6715371531134182948888) (lf 129756465823826) (lf 48929945346069)) (node (lf 67623924949035) (lf 9371864818334892130348) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384969) (lf 17248698450) (lf 14564384969) (lf 14564384969)) (node (lf 140204578660539) (lf 14093533204) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319071) (lf 8043537106642709839900) (lf 1319071) (lf 1319071)) (node (lf 516157) (lf 8855337977568157040698) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 11140382728) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 945840589646364698) (lf 3490077) (lf 3490077))) (node (node (lf 34637770743847) (lf 7822176178857304195102) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388921869) (lf 137449758998540) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925323) (lf 801731996492808204) (lf 1925323) (lf 1925323)) (node (lf 3441021) (lf 1125997771565187108) (lf 3441021) (lf 3441021)))) (node (node (node (lf 25290780835855) (lf 7600869285471334072336) (lf 7748542335944778924082) (lf 25290780835855)) (node (lf 101717107957927) (lf 8043699242826365239336) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804051) (lf 945847192018108454) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511223) (lf 10066509844) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 49481915809819) (lf 7600842268271616311320) (lf 9224471044914414518380) (lf 49481915809819)) (node (lf 102816351084699) (lf 9150404811357684154414) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626341195859) (lf 17249026170) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792886373586534460) (lf 801723200399769622) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100067236446375) (lf 9371729701549977747484) (lf 100067236446375) (lf 100067236446375)) (node (lf 1515681) (lf 9371900864724097204300) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 1125997771565187080) (lf 14967038159) (lf 14967038159)) (node (lf 3375425) (lf 7453376403172240179226) (lf 3375425) (lf 3375425))) (node (node (lf 12819226791) (lf 7379535385880762466334) (lf 12819226791) (lf 12819226791)) (node (lf 44535523106831) (lf 88521021014036) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399415980) (lf 1062958370958917644) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 6641512492847125954576) (lf 1098993765584617508) (lf 6641512492847125954576) (lf 6641512492847125954576)))) (node (node (node (lf 82209907429036952849072140) (lf 8043699229632225706000) (lf 9076861031641613434930) (lf 82209907429036952849072140)) (node (lf 7010591510958326464662) (lf 6641611587432091074604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 1107978977626996778) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372063017957968363734) (lf 135247849357332) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85837127663781805736280076) (lf 8855337958876459368472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 8043618184630142189620) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 2416082952) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889919) (lf 7453286328980669349910) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1400875) (lf 7600896313666168111132) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 78073982730248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 16509747208) (lf 1827025) (lf 1827025)) (node (lf 3490133) (lf 9003074042152501477402) (lf 3490133) (lf 3490133))) (node (node (lf 11879686289) (lf 8855419026968287068190) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 137449758998548) (lf 14966972619) (lf 14966972619)) (node (lf 15503843503) (lf 16778215436) (lf 15503843503) (lf 15503843503)) (node (lf 7379400270195359711248) (lf 97867675353126) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 47830836387863) (lf 7379400274593406222360) (lf 137452242026566) (lf 47830836387863)) (node (lf 16711622839) (lf 6863008545114027376684) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 13288611910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 11945787412) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 7600770212876601507868) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 9371927873127721943092) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 10334978056) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 9002956946363166375958) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723179) (lf 8043699236229295472668) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 135250735710216) (lf 1663051) (lf 1663051)) (node (lf 16242262246) (lf 891795194289242124) (lf 16242262246) (lf 16242262246)) (node (lf 3391845) (lf 801734195516096548) (lf 3391845) (lf 3391845))) (node (node (lf 133053122248883) (lf 7379481348182792060968) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448521) (lf 1062938033081122842) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 9529753614) (lf 16577896691) (lf 16577896691)) (node (lf 7895918111459421437968) (lf 97867943788586) (lf 7895918111459421437968) (lf 7895918111459421437968))))) (node (node (node (node (lf 42333143965709) (lf 7600833256674315042832) (lf 134151828045866) (lf 42333143965709)) (node (lf 1499191) (lf 8043618178033072422952) (lf 1499191) (lf 1499191)) (node (lf 133055269994707) (lf 134149076582436) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664576181) (lf 9002956941965119864846) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107210760) (lf 7822176175558769311768) (lf 9003074072938827055186) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 9298086849239174463532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1108000967859552338) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501002938) (lf 16375513108) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 29140078370853) (lf 6862963500321660567580) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 9371864826031473524794) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 945849385739436040) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 1125984577425539098) (lf 3522847) (lf 3522847))) (node (node (lf 11142112670088899641358) (lf 6862963501421172195358) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100344827939109294114947084) (lf 88520215789582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 891806189405683724) (lf 15772246187) (lf 15772246187)) (node (lf 3359103) (lf 1062958370958917668) (lf 3359103) (lf 3359103)))) (node (node (node (lf 96217938927759) (lf 9371756716550672252944) (lf 9076707909254282559538) (lf 96217938927759)) (node (lf 135802102669479) (lf 8043708250025619996712) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443482325) (lf 1098969579348983846) (lf 16443482325) (lf 16443482325)) (node (lf 65978684325942) (lf 1098962979258581012) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 119857371906203) (lf 7527082313574408159256) (lf 119857371906203) (lf 119857371906203)) (node (lf 7010609527555859234970) (lf 7822338317239982850094) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694859) (lf 1126034058066739316) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067049149) (lf 10066624534) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 126456052433063) (lf 7527082315773431414812) (lf 126456052433063) (lf 126456052433063)) (node (lf 2105505) (lf 8043735292514105196622) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 1126008766681628680) (lf 14966972575) (lf 14966972575)) (node (lf 3506497) (lf 9002902905366661087258) (lf 3506497) (lf 3506497))) (node (node (lf 3288719405) (lf 7896044219945569435678) (lf 3288719405) (lf 3288719405)) (node (lf 52232104501263) (lf 93469293232148) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175161551) (lf 945866977925742604) (lf 16175161551) (lf 16175161551)) (node (lf 7822104113566684741648) (lf 16375513124) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 936845490254913678) (lf 8043708236831480463376) (lf 7748542346939895201862) (lf 936845490254913678)) (node (lf 1515577) (lf 7600842279266732589100) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 945853789087875122) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372063017957162926262) (lf 11140382740) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302559) (lf 8855364980474223640600) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 7822338320538517733428) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 115454224007176) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 9002812831175090257942) (lf 2105473) (lf 2105473))) (node (node (lf 3892690987) (lf 8855274910680699322396) (lf 3892690987) (lf 3892690987)) (node (lf 126457663258823) (lf 10804822024) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810641) (lf 1108019656671526920) (lf 1810641) (lf 1810641)) (node (lf 3539287) (lf 9224470999834437779482) (lf 3539287) (lf 3539287))) (node (node (lf 16174686353) (lf 6420241649148895789096) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 909815645481811990) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080992568866095278) (lf 1126035154961088524) (lf 1080992568866095278) (lf 1080992568866095278)) (node (lf 7895909104260166680592) (lf 7748542329347709157414) (lf 7895909104260166680592) (lf 7895909104260166680592)))) (node (node (node (lf 47281013456919) (lf 8855139800492854706200) (lf 9224480031222948347974) (lf 47281013456919)) (node (lf 12416524441) (lf 8043600165833586163756) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 1126008769299300422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243499579) (lf 945864778902454292) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 105014031999119) (lf 8855148809891132719132) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 7822338321638029361206) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 91262015537160) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 134150485868566) (lf 3490065) (lf 3490065))) (node (node (lf 90673421238059478307602444) (lf 9371873816738053865500) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5235114059) (lf 2416189452) (lf 5235114059) (lf 5235114059)) (node (lf 195720855257124) (lf 747682203089190924) (lf 195720855257124) (lf 195720855257124)) (node (lf 3482023) (lf 11408850980) (lf 3482023) (lf 3482023))) (node (node (lf 31339638579221) (lf 9371729708147047514152) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948557) (lf 91262015537185) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 6567806580245934718990) (lf 16846348531) (lf 16846348531)) (node (lf 6641584550441164013584) (lf 9224173771055123808298) (lf 6641584550441164013584) (lf 6641584550441164013584))))) (node (node (node (node (lf 41783321034765) (lf 9150359758868735950864) (lf 9076861027243566923818) (lf 41783321034765)) (node (lf 34638307680295) (lf 7822320299542938452008) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369429) (lf 135248588226596) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664330421) (lf 134149948997646) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 6641602569237720039448) (lf 9224480037820018114642) (lf 1269787)) (node (lf 138001394393267) (lf 9371900847131911159852) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 1157562557281550418) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 1126029657402867732) (lf 2072701) (lf 2072701))) (node (node (lf 28590255439909) (lf 7822194192156302082076) (lf 28590255439909) (lf 28590255439909)) (node (lf 1564849) (lf 8855419042361449857082) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 1107978974740693000) (lf 6376054815) (lf 6376054815)) (node (lf 3522863) (lf 91269800181786) (lf 3522863) (lf 3522863))) (node (node (lf 11879702695) (lf 8043555122140730982430) (lf 11879702695) (lf 11879702695)) (node (lf 14832738507) (lf 891801246435426318) (lf 14832738507) (lf 14832738507)) (node (lf 8389500973) (lf 1062942977795899404) (lf 8389500973) (lf 8389500973)) (node (lf 3473791) (lf 945866977925742628) (lf 3473791) (lf 3473791)))) (node (node (node (lf 95668115996815) (lf 7527109330774125920272) (lf 9002956961756329164850) (lf 95668115996815)) (node (lf 135802505322675) (lf 7896161319033439420456) (lf 135802505322675) (lf 135802505322675)) (node (lf 52232641470535) (lf 891806195512819754) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775538359) (lf 93461307228180) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 9224218816401005428890) (lf 9371909855430677545006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961242) (lf 108856348868616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 1125982378402283542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 22542605918217) (lf 8043591149838238384156) (lf 22542605918217) (lf 22542605918217)) (node (lf 1745101) (lf 9298239993616737894484) (lf 1745101) (lf 1745101)) (node (lf 761945) (lf 1098989367538040840) (lf 761945) (lf 761945)) (node (lf 3457353) (lf 115459056353306) (lf 3457353) (lf 3457353))) (node (node (lf 3288702993) (lf 9297996769550045495326) (lf 3288702993) (lf 3288702993)) (node (lf 14027448523) (lf 111061479538708) (lf 14027448523) (lf 14027448523)) (node (lf 17114734799) (lf 1107996566926999564) (lf 17114734799) (lf 17114734799)) (node (lf 9371630615761105649680) (lf 1108015258624950308) (lf 9371630615761105649680) (lf 9371630615761105649680)))) (node (node (node (lf 46732801155093) (lf 9371900831738748370960) (lf 9224281872839343685702) (lf 46732801155093)) (node (lf 3825639449) (lf 6862999537914772619308) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 17248436274) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872528070710125068344) (lf 11408850964) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 34636696870927) (lf 8855401009271242670104) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685058205) (lf 7822347327737772490804) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 137447140917256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056881) (lf 8707754997987748134934) (lf 1056881) (lf 1056881))) (node (node (lf 1053944579064430763) (lf 7600959364060951412764) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535120453641) (lf 108862456250376) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105561) (lf 945833992576417804) (lf 2105561) (lf 2105561)) (node (lf 3539291) (lf 891803990382395428) (lf 3539291) (lf 3539291))) (node (node (lf 31889461510195) (lf 7379472340983537303592) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436465229) (lf 1125988427595989014) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132188794928) (lf 9529622542) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 9297861653864642740240) (lf 129753513033766) (lf 9297861653864642740240) (lf 9297861653864642740240)))) (node (node (node (lf 100066162573463) (lf 6641539518842936737816) (lf 9224317903835385970762) (lf 100066162573463)) (node (lf 33539064487979) (lf 7896044227642150830124) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401625) (lf 13557309514) (lf 5973401625) (lf 5973401625)) (node (lf 69277487677498) (lf 1107994367903711252) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 8191210140627843104918) (lf 6346436651858344083484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 9371873831031705026614) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 111055640756232) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 9076861016248450646038) (lf 3424537) (lf 3424537))) (node (node (lf 1062952877965025450) (lf 8855401011470265925660) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 129207314784459) (lf 108862456250380) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 108856349065228) (lf 16577781959) (lf 16577781959)) (node (lf 3424633) (lf 1125993373518610468) (lf 3424633) (lf 3424633))) (node (node (lf 64324987412517) (lf 7600869298665473605672) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 93469293232164) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 9002776797980024717326) (lf 16846315699) (lf 16846315699)) (node (lf 7600815242275805528080) (lf 9002902914162754109482) (lf 7600815242275805528080) (lf 7600815242275805528080)))))) (node (node (node (node (node (lf 40134926016521) (lf 9371702673355143708688) (lf 9224281857446180896810) (lf 40134926016521)) (node (lf 93091568025198314593337364) (lf 7527091329569755938856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6040485971) (lf 111061479538724) (lf 6040485971) (lf 6040485971)) (node (lf 68727597867093) (lf 9224173755661961019406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 6346436649659320827928) (lf 9003074068540780544074) (lf 1253401)) (node (lf 34638576050203) (lf 7822338316140471222316) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973286937) (lf 1157560357721391178) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 1098989367538040852) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270365) (lf 7600815248872875294748) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 9372026953419035902006) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 135247849357320) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 801725399423025178) (lf 3391773) (lf 3391773))) (node (node (lf 1433647) (lf 9298140883638609985564) (lf 1433647) (lf 1433647)) (node (lf 128657491853515) (lf 129753177489420) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906726091) (lf 134148203511820) (lf 15906726091) (lf 15906726091)) (node (lf 3375485) (lf 1062947375842476068) (lf 3375485) (lf 3375485)))) (node (node (node (lf 43432789811215) (lf 7822203192758487072784) (lf 108863597101106) (lf 43432789811215)) (node (lf 65424633159703) (lf 7600977385056530694184) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230484) (lf 801732003941990438) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135043461982617780) (lf 9076897040647423164430) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 31887850700827) (lf 8043555118842196099096) (lf 137455329034356) (lf 31887850700827)) (node (lf 105015911276699) (lf 8043591159733843034158) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398212635) (lf 16509837430) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419772) (lf 8707556839604143472662) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3624206375) (lf 6862972507520915324956) (lf 3624206375) (lf 3624206375)) (node (lf 1548449) (lf 9298113886230101524552) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 11945787400) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 97866870046746) (lf 3424567) (lf 3424567))) (node (node (lf 105015105904783) (lf 6863008537417445982238) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472298815690) (lf 1098966829294845966) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057627309) (lf 1107983372787269644) (lf 132507057627309) (lf 132507057627309)) (node (lf 6198790635077291409424) (lf 1126010965704917028) (lf 6198790635077291409424) (lf 6198790635077291409424)))) (node (node (node (lf 1187857) (lf 9371846788543219826704) (lf 135251876560946) (lf 1187857)) (node (lf 135802505322663) (lf 9298122875837170237480) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 17248370730) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310421687) (lf 294932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 51129237069837) (lf 7600959361861928157208) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107771) (lf 9371765743541136310324) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 1107963581577674760) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889002893577273406) (lf 8707628897198181531670) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12349415590) (lf 8043600157037493141532) (lf 12349415590) (lf 12349415590)) (node (lf 5235081287) (lf 137449759055994) (lf 5235081287) (lf 5235081287)) (node (lf 106390194915959185433296928) (lf 1126015363751493640) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457359) (lf 134150754304026) (lf 3457359) (lf 3457359))) (node (node (lf 11879702673) (lf 8043708244528061857822) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 134151224066068) (lf 122609439695047) (lf 122609439695047)) (node (lf 15772278959) (lf 15838576652) (lf 15772278959) (lf 15772278959)) (node (lf 6641530507245635469328) (lf 93469628776486) (lf 6641530507245635469328) (lf 6641530507245635469328)))) (node (node (node (lf 46182978256917) (lf 6641530511643681980440) (lf 129755660517446) (lf 46182978256917)) (node (lf 12416639157) (lf 7896017206044386557996) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 945864784204152902) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812229816) (lf 891810587452260372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550798358) (lf 6715326497336932417564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 9371900851529957670964) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 1107967979624251400) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 9076707893861119770646) (lf 3416479) (lf 3416479))) (node (node (lf 26941055131661) (lf 7600977378459460927516) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 1318920) (lf 14027399367) (lf 14027399367)) (node (lf 1925351) (lf 163852) (lf 1925351) (lf 1925351)) (node (lf 3490145) (lf 1098969576328445988) (lf 3490145) (lf 3490145))) (node (node (lf 133603213631667) (lf 8043555127638289121320) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 909815645750247450) (lf 5436416017) (lf 5436416017)) (node (lf 16174948529) (lf 693632410356760590) (lf 16174948529) (lf 16174948529)) (node (lf 7526983229984559317008) (lf 7305712387385840779306) (lf 7526983229984559317008) (lf 7526983229984559317008))))) (node (node (node (node (lf 39585103085577) (lf 6862963493724590800912) (lf 9076743933653255077930) (lf 39585103085577)) (node (lf 103366442524850) (lf 7527109343968265453608) (lf 103366442524850) (lf 103366442524850)) (node (lf 133605361377491) (lf 2105380) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852433461) (lf 8707773007988211138574) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759285257) (lf 7379454317788934766616) (lf 134154512400466) (lf 31337759285257)) (node (lf 67623924949019) (lf 7822347323339725979692) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885015) (lf 1062964971585765458) (lf 16711885015) (lf 16711885015)) (node (lf 138004481663163) (lf 1098993765584617492) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319069) (lf 9297915703657241051164) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 7600977394952135344186) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 1062940778772611080) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 10335059994) (lf 3359007) (lf 3359007))) (node (node (lf 25841409253391) (lf 7895963155152276619294) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688525) (lf 88520215658510) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925291) (lf 891803990382395404) (lf 1925291) (lf 1925291)) (node (lf 3473789) (lf 909835981346619428) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42882966880271) (lf 7822230214356251344912) (lf 111062620389426) (lf 42882966880271)) (node (lf 101717107957911) (lf 9371864816135868874792) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206611) (lf 1157540564095877158) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 1125982378402168852) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008792731) (lf 6715425574329711493144) (lf 9224480052113669275756) (lf 102815008792731)) (node (lf 138001260109995) (lf 9371765740242601426990) (lf 138001260109995) (lf 138001260109995)) (node (lf 52232909905947) (lf 1108015261510713452) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245805) (lf 891795194289356822) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1035927981531660455) (lf 6715425576528734748700) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2105529) (lf 8043744298613848326220) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 13288128520) (lf 17114587351) (lf 17114587351)) (node (lf 3408193) (lf 7748524308352129875994) (lf 3408193) (lf 3408193))) (node (node (lf 11745419407) (lf 7527109338470707314718) (lf 11745419407) (lf 11745419407)) (node (lf 52232104534087) (lf 10804822036) (lf 52232104534087) (lf 52232104534087)) (node (lf 1080994218401956012) (lf 1098987168514752524) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 7379382255796850196496) (lf 1108000964973576228) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 82209907429036952849072136) (lf 9150503874056812068880) (lf 9224434984231558283314) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 6862972516317008347180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 891810593559330866) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968363702) (lf 137447141048340) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 85837127663781805736230924) (lf 9298059816646293913624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107757) (lf 9371783757939645825076) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 93461307097096) (lf 138003676356811) (lf 138003676356811)) (node (lf 17114816735) (lf 7748434234160559046678) (lf 17114816735) (lf 17114816735))) (node (node (lf 32438747504683) (lf 7822257242551085383708) (lf 32438747504683) (lf 32438747504683)) (node (lf 127008023060679) (lf 10804690952) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105567) (lf 16778215432) (lf 2105567) (lf 2105567)) (node (lf 3539285) (lf 9076861018447473901594) (lf 3539285) (lf 3539285))) (node (node (lf 16174686381) (lf 9150566932148176764958) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 725164212468531222) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114456239) (lf 1099008059235991564) (lf 17114456239) (lf 17114456239)) (node (lf 7526974222785304559632) (lf 108862791794726) (lf 7526974222785304559632) (lf 7526974222785304559632)))) (node (node (node (lf 47832447000599) (lf 7526974227183351070744) (lf 9003074066341757288518) (lf 47832447000599)) (node (lf 12416622761) (lf 7600878308063751618604) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 17248600134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979483) (lf 1062947375842476052) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218076311) (lf 7822131141761518780444) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309023) (lf 8043618185729653817398) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 1098962979258581000) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 9076743922658138800150) (lf 3547567) (lf 3547567))) (node (node (lf 59926403964941) (lf 9371864809538799108124) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033081294923) (lf 137449758998536) (lf 50033081294923) (lf 50033081294923)) (node (lf 958573) (lf 909809593067159564) (lf 958573) (lf 958573)) (node (lf 3424613) (lf 891806189405683748) (lf 3424613) (lf 3424613))) (node (node (lf 133053390684339) (lf 7600842277067709333544) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948559) (lf 1098966830100152346) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 1107963581577854990) (lf 16846332147) (lf 16846332147)) (node (lf 8043492064049366286352) (lf 8707664936990316838954) (lf 8043492064049366286352) (lf 8043492064049366286352))))) (node (node (node (node (lf 42334217707533) (lf 7822194185559232315408) (lf 135251339690026) (lf 42334217707533)) (node (lf 31339772796967) (lf 9371783751342576058408) (lf 31339772796967) (lf 31339772796967)) (node (lf 133055538430163) (lf 141303619682340) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104933028053) (lf 9076743918260092289038) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107194376) (lf 7895963151853741735960) (lf 9076861049233799479378) (lf 84628054252200188107194376)) (node (lf 94905178124558541550600218) (lf 9371873825534146887724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 1108000965712068690) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034554964132026) (lf 16509747220) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3020234789) (lf 7379472334386467536924) (lf 3020234789) (lf 3020234789)) (node (lf 96718788214909369626001440) (lf 7822347331036307374138) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 11408850952) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 6272640667264605274138) (lf 3391789) (lf 3391789))) (node (node (lf 97318524510375) (lf 7527046288075924013086) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285802504204) (lf 747686058359308302) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1941613) (lf 909820588183601164) (lf 1941613) (lf 1941613)) (node (lf 3383707) (lf 1098987168514752548) (lf 3383707) (lf 3383707)))) (node (node (node (lf 113810124972175) (lf 7379517363785671557136) (lf 9224281861844227407922) (lf 113810124972175)) (node (lf 135802102669463) (lf 8855364989270316662824) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854716114) (lf 1107976778603741222) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69277219209270) (lf 1107970178647539732) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 981886983952629915) (lf 7896017195049270280216) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029098) (lf 9371864819434403758126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 1126035157578367094) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527037) (lf 1062931982679572502) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1384489) (lf 7600869292068403839004) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9371900865823608832078) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 945866977925742600) (lf 17114587295) (lf 17114587295)) (node (lf 3522881) (lf 9076689881661633511450) (lf 3522881) (lf 3522881))) (node (node (lf 3288719401) (lf 8043618172535514284062) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720623630) (lf 141298653020180) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734823) (lf 13556596748) (lf 17114734823) (lf 17114734823)) (node (lf 7895891089861657165840) (lf 16509747236) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 114361021759633) (lf 7896161305839299887120) (lf 111063962566726) (lf 114361021759633)) (node (lf 3825655861) (lf 7822203208151649861676) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 11945787425) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372058511608756486326) (lf 1098969576328445972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 17044242358287) (lf 8855392002071987912728) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107357) (lf 7896125296833490157620) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 163848) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056895) (lf 9076599807470062682134) (lf 1056895) (lf 1056895))) (node (node (lf 102816082665643) (lf 9150422815860589019164) (lf 102816082665643) (lf 102816082665643)) (node (lf 126458200129735) (lf 91270269943816) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105565) (lf 1126034055449444360) (lf 2105565) (lf 2105565)) (node (lf 3359067) (lf 9224480007033692536858) (lf 3359067) (lf 3359067))) (node (node (lf 8855234388183685070992) (lf 6641602578033813061672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 13893165199) (lf 10805755926) (lf 13893165199) (lf 13893165199)) (node (lf 1144046262452601006) (lf 765690004797292558) (lf 1144046262452601006) (lf 1144046262452601006)) (node (lf 8043483056850111528976) (lf 111061815083046) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 47282624069655) (lf 9371648634557661675544) (lf 115462277578826) (lf 47282624069655)) (node (lf 16711622825) (lf 9371765739143089799212) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 945866983227408458) (lf 1777753) (lf 1777753)) (node (lf 69277555056730) (lf 13288128532) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 122606218043535) (lf 9150296715071022415900) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 7896125297933001785398) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 93461307228168) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 135249997512726) (lf 3522833) (lf 3522833))) (node (node (lf 130304007577771) (lf 8043735265026314502172) (lf 130304007577771) (lf 130304007577771)) (node (lf 6040420427) (lf 91270269943820) (lf 6040420427) (lf 6040420427)) (node (lf 2023655) (lf 91262015537164) (lf 2023655) (lf 2023655)) (node (lf 3506545) (lf 1062942977795899428) (lf 3506545) (lf 3506545))) (node (node (lf 33538661834789) (lf 6715425583125804515368) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 91270269943844) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 7748398200965493506062) (lf 16577880275) (lf 16577880275)) (node (lf 6715371526736136437776) (lf 7748524317148222898218) (lf 6715371526736136437776) (lf 6715371526736136437776))))) (node (node (node (node (lf 41784394776589) (lf 9371720687753653223440) (lf 9076897056040585953322) (lf 41784394776589)) (node (lf 30239992635415) (lf 7896107275837910876200) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995624981) (lf 137449758998564) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863572) (lf 135249460641806) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 32437673631771) (lf 7379472332187444281368) (lf 134156257230956) (lf 32437673631771)) (node (lf 103916399583387) (lf 8043744281021662281772) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 17248911468) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 1108019656671526932) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1368103) (lf 7895981168451274506268) (lf 1368103) (lf 1368103)) (node (lf 1564833) (lf 9150566947541339553850) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 1125993373518610440) (lf 8523604047) (lf 8523604047)) (node (lf 3391797) (lf 93468823470106) (lf 3391797) (lf 3391797))) (node (node (lf 11879702671) (lf 8043564129339985739806) (lf 11879702671) (lf 11879702671)) (node (lf 15906480331) (lf 909815644944941070) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 1098971775351734284) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506559) (lf 13556596772) (lf 3506559) (lf 3506559)))) (node (node (node (lf 113260302041231) (lf 7600896307069098344464) (lf 9076743938051301589042) (lf 113260302041231)) (node (lf 100617327796375) (lf 8043735271623384268840) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907539) (lf 909820594022334506) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204444672215) (lf 97859890610196) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15944730714125) (lf 7822239225953552613400) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 9372062977818008420398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 115454223941640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 7748380190965030502422) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26940786663433) (lf 9371756723147742019612) (lf 26940786663433) (lf 26940786663433)) (node (lf 14228750536) (lf 10805583884) (lf 14228750536) (lf 14228750536)) (node (lf 761937) (lf 1107996566926999560) (lf 761937) (lf 761937)) (node (lf 3490121) (lf 8707809043382299934746) (lf 3490121) (lf 3490121))) (node (node (lf 3288670225) (lf 9371783745845017919518) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 115459526115348) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734767) (lf 14093533196) (lf 17114734767) (lf 17114734767)) (node (lf 5829873768000938803216) (lf 1126029657402867748) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 46732801187861) (lf 9371927853336512643088) (lf 115462009143366) (lf 46732801187861)) (node (lf 8120639541) (lf 7379508371979579588652) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 1157559256599134258) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 1062942977795899412) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52228882915343) (lf 9298239960631389061144) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091061) (lf 7896134304032744914996) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 82465788182536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105599) (lf 9224263832052555104278) (lf 2105599) (lf 2105599))) (node (node (lf 128654538801323) (lf 7822320292945868685340) (lf 128654538801323) (lf 128654538801323)) (node (lf 48933166964745) (lf 111061479538696) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777825) (lf 9529573388) (lf 1777825) (lf 1777825)) (node (lf 3375457) (lf 909818389160312868) (lf 3375457) (lf 3375457))) (node (node (lf 3624304691) (lf 7527046293573482151976) (lf 3624304691) (lf 3624304691)) (node (lf 5436465225) (lf 88521021095962) (lf 5436465225) (lf 5436465225)) (node (lf 1657395039200477232) (lf 1062927584632930318) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 9371648630159615164432) (lf 134151559610406) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 117658348617879) (lf 6862900447727854010392) (lf 129755928952906) (lf 117658348617879)) (node (lf 33539064422427) (lf 8043618180232095678508) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385289) (lf 13557047370) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140459) (lf 1126008766681628692) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 8191210140627843104910) (lf 6641584557038233780252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 9371900852629469298742) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 115454224138248) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 9076897045045469675542) (lf 3473689) (lf 3473689))) (node (node (lf 129754184655018) (lf 9298122869240100470812) (lf 129754184655018) (lf 129754184655018)) (node (lf 129207314800843) (lf 111061479538700) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 111055640756236) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 891810587452260388) (lf 3449251) (lf 3449251))) (node (node (lf 64324987412501) (lf 7822230227550390878248) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 97867339808804) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 9224137726864941989902) (lf 16309182643) (lf 16309182643)) (node (lf 7822176171160722800656) (lf 111062083518506) (lf 7822176171160722800656) (lf 7822176171160722800656)))))) (node (node (node (node (node (lf 40134926082057) (lf 6420241635954756255760) (lf 115460130095146) (lf 40134926082057)) (node (lf 93091568025198314593222676) (lf 7600878305864728363048) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6040502355) (lf 294945) (lf 6040502355) (lf 6040502355)) (node (lf 68727597867061) (lf 108861181181966) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13745439023113) (lf 6420223625954293252120) (lf 9224434997425697816650) (lf 13745439023113)) (node (lf 67624193450011) (lf 7896125292435443646508) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 1126010968322555978) (lf 8120901657) (lf 8120901657)) (node (lf 140204578857147) (lf 1107996566926999572) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 270361) (lf 7822176177757792567324) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 9372062982216054931510) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 137447141048328) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 891797393312612378) (lf 3440925) (lf 3440925))) (node (node (lf 26941189349415) (lf 9371927859933582409756) (lf 26941189349415) (lf 26941189349415)) (node (lf 128657491869899) (lf 134151224066060) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726059) (lf 135247849357324) (lf 15906726059) (lf 15906726059)) (node (lf 3391869) (lf 1098976173398310948) (lf 3391869) (lf 3391869)))) (node (node (node (lf 43433863553039) (lf 7379508356586416799760) (lf 9002902918560800620594) (lf 43433863553039)) (node (lf 93696104730989123407855654) (lf 7822338313941447966760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368595) (lf 891803996489564198) (lf 14564368595) (lf 14564368595)) (node (lf 2023543) (lf 82465788182548) (lf 2023543) (lf 2023543))) (node (node (lf 49480036745243) (lf 9297933715856727310360) (lf 137455463252086) (lf 49480036745243)) (node (lf 138001528610995) (lf 9371756733043346669614) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978075) (lf 17248993398) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658288700) (lf 9076491721079005593622) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3624255527) (lf 7527055294175667142684) (lf 3624255527) (lf 3624255527)) (node (lf 2105533) (lf 7896161338824648720460) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 1098976173398310920) (lf 17114587355) (lf 17114587355)) (node (lf 3359035) (lf 9002812833374113513498) (lf 3359035) (lf 3359035))) (node (node (lf 11745452175) (lf 7896026205547059920926) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 1107974028549603342) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 945864778902454284) (lf 139104127393965) (lf 139104127393965)) (node (lf 6346364587667236257808) (lf 14093533220) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 9346855575561) (lf 7600977371862391160848) (lf 137450899849266) (lf 9346855575561)) (node (lf 135802505322647) (lf 9371927866530652176424) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 1062942981353209898) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 129749620129812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51131384569883) (lf 7822320290746845429784) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094074925) (lf 7527109350565335220276) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 82464848642056) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093889002893308837950) (lf 9002776802378071228438) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 101166882300070) (lf 9371765730346996776988) (lf 101166882300070) (lf 101166882300070)) (node (lf 5771952199) (lf 10804625416) (lf 5771952199) (lf 5771952199)) (node (lf 1827037) (lf 15838576648) (lf 1827037) (lf 1827037)) (node (lf 3391829) (lf 135250265948186) (lf 3391829) (lf 3391829))) (node (node (lf 16174686383) (lf 8043735266125826129950) (lf 16174686383) (lf 16174686383)) (node (lf 13893198023) (lf 141303619682324) (lf 13893198023) (lf 13893198023)) (node (lf 17114652879) (lf 16375513100) (lf 17114652879) (lf 17114652879)) (node (lf 6715317483540607893520) (lf 7305712385186817523750) (lf 6715317483540607893520) (lf 6715317483540607893520)))) (node (node (node (lf 1237015) (lf 6715317487938654404632) (lf 134153707094086) (lf 1237015)) (node (lf 12416639145) (lf 8043591158634331406380) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 13288128545) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315055288) (lf 909824986230177812) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86441664369572614550798350) (lf 6862900449926877265948) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 8043744285419708792884) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 765696601867108360) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 115458787917846) (lf 3449251) (lf 3449251))) (node (node (lf 24741897609229) (lf 7822338307344378200092) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 1056776) (lf 14564270279) (lf 14564270279)) (node (lf 1990887) (lf 82465788182540) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 1107976775717404708) (lf 3514795) (lf 3514795))) (node (node (lf 102266796671155) (lf 9371720700947792756776) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 945844442769276954) (lf 7583965201) (lf 7583965201)) (node (lf 132507057660081) (lf 84671925010446) (lf 132507057660081) (lf 132507057660081)) (node (lf 7600770206279531741200) (lf 7453286339975785627690) (lf 7600770206279531741200) (lf 7600770206279531741200))))) (node (node (node (node (lf 39585103151113) (lf 7379472327789397770256) (lf 9224317886243199926314) (lf 39585103151113)) (node (lf 1098981675520925874) (lf 7600896320263237877800) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1089990970954121427) (lf 129749620129825) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028083) (lf 9002920913168100835342) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48929945329673) (lf 7527028270378879615000) (lf 135254024044626) (lf 48929945329673)) (node (lf 67623924883483) (lf 7896134299634698403884) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384921) (lf 1098993768604794962) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501134042) (lf 1126015363751493652) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319065) (lf 6420241642551826022428) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 7822338323837052616762) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 891806189405683720) (lf 6376087639) (lf 6376087639)) (node (lf 3440927) (lf 1098962979258662938) (lf 3440927) (lf 3440927))) (node (node (lf 34637770743823) (lf 8043537107742221467678) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551710733) (lf 725162012908371982) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 909818389160312844) (lf 16846250187) (lf 16846250187)) (node (lf 3506557) (lf 945864778902454308) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42884040622095) (lf 7896017190651223769104) (lf 8707773027779420438578) (lf 42884040622095)) (node (lf 135802102669491) (lf 7822347321140702724136) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443416787) (lf 11141390374) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 84664811470868) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073901723) (lf 6862999526919656341528) (lf 9224480056511715786868) (lf 120409073901723)) (node (lf 138001260109979) (lf 8043618181331607306286) (lf 138001260109979) (lf 138001260109979)) (node (lf 52232909840411) (lf 1126029660020228204) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245757) (lf 909809593067274262) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 126455515512999) (lf 6862999529118679597084) (lf 126455515512999) (lf 126455515512999)) (node (lf 1450145) (lf 9371909871923351961676) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 1062958370958917640) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 108861986488346) (lf 3440961) (lf 3440961))) (node (node (lf 7010555477762724118670) (lf 7600896314765679738910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 17247272980) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930401964) (lf 1107994367903711244) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 7526956208386795044880) (lf 1126015363751493668) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 82209907429036952849055752) (lf 9371864802941729341456) (lf 9224471013028577312818) (lf 82209907429036952849055752)) (node (lf 9076653869361651925142) (lf 7379481350381815316524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 1157533967831318578) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372063017957968232630) (lf 765703198936973332) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 990895282853224602) (lf 9298077831044803428376) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107741) (lf 7822320306140008218676) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 97859890479112) (lf 138003676356763) (lf 138003676356763)) (node (lf 17114816703) (lf 97866601611286) (lf 17114816703) (lf 17114816703))) (node (node (lf 3087368235) (lf 7896044218846057807900) (lf 3087368235) (lf 3087368235)) (node (lf 127008023109831) (lf 88520752545800) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826977) (lf 1099008059235991560) (lf 1826977) (lf 1826977)) (node (lf 3359063) (lf 9224434971037418749978) (lf 3359063) (lf 3359063))) (node (node (lf 11879653521) (lf 9298140884738121613342) (lf 11879653521) (lf 11879653521)) (node (lf 13893197967) (lf 747686058896179222) (lf 13893197967) (lf 13893197967)) (node (lf 1144046262452797646) (lf 1108019656671526924) (lf 1144046262452797646) (lf 1144046262452797646)) (node (lf 7600761199080276983824) (lf 8707755006783841157158) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 47832447049751) (lf 7895909108658213191704) (lf 9224434995226674561094) (lf 47832447049751)) (node (lf 12416622745) (lf 7822239236948668891180) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 1062958374515998790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979451) (lf 1125997771565187092) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014032031887) (lf 7895918118056491204636) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341879) (lf 9371783759039157452854) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 1107970178647539720) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 9224317875248083648534) (lf 3440913) (lf 3440913))) (node (node (lf 59926403915789) (lf 8043708243428550230044) (lf 59926403915789) (lf 59926403915789)) (node (lf 49483258363979) (lf 88520215609356) (lf 49483258363979) (lf 49483258363979)) (node (lf 892965) (lf 1107967979624251404) (lf 892965) (lf 892965)) (node (lf 3375473) (lf 909820588183601188) (lf 3375473) (lf 3375473))) (node (node (lf 133053390700723) (lf 7822203205952626606120) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 1107974029354909722) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 1125977980355772430) (lf 16443662547) (lf 16443662547)) (node (lf 6346436645261274316816) (lf 9002812842170206535722) (lf 6346436645261274316816) (lf 6346436645261274316816))))) (node (node (node (node (lf 42334217805837) (lf 7895981161854204739600) (lf 137450362978346) (lf 42334217805837)) (node (lf 65424767508531) (lf 7527172394363048755240) (lf 65424767508531) (lf 65424767508531)) (node (lf 133055538446547) (lf 135247849357345) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104933028021) (lf 9224317870850037137422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118757994471574) (lf 8855193843688383250456) (lf 9224435001823744327762) (lf 118757994471574)) (node (lf 103916399648939) (lf 7896161321232462676012) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 1157560358258262098) (lf 16711885001) (lf 16711885001)) (node (lf 9298289549712696230074) (lf 16778215444) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3557105701) (lf 7527046286976412385308) (lf 3557105701) (lf 3557105701)) (node (lf 1564861) (lf 8043735281518988918842) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1062942977795899400) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 7305658335394219212826) (lf 3457325) (lf 3457325))) (node (node (lf 97318524510351) (lf 7600833264370896437278) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432139) (lf 765700456868823054) (lf 14027432139) (lf 14027432139)) (node (lf 8389533805) (lf 945849385739436044) (lf 8389533805) (lf 8389533805)) (node (lf 3408255) (lf 1107994367903711268) (lf 3408255) (lf 3408255)))) (node (node (node (lf 113811198713999) (lf 7527091316375616405520) (lf 115460666966066) (lf 113811198713999)) (node (lf 105015642841255) (lf 9298086847040151207976) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 1125991177113255974) (lf 1761367) (lf 1761367)) (node (lf 140204444672243) (lf 1125984577425457172) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119859250954395) (lf 8043591147639215128600) (lf 119859250954395) (lf 119859250954395)) (node (lf 9224227824150620029082) (lf 9371900848231422787630) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694811) (lf 1157562559697469558) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345131228) (lf 1098960780235407382) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26940786663461) (lf 7822230220953321111580) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295867593) (lf 9371927887421373104206) (lf 14295867593) (lf 14295867593)) (node (lf 778329) (lf 13556596744) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 9224263834251578359834) (lf 3547567) (lf 3547567))) (node (node (lf 3288719377) (lf 8855274911780210950174) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720590862) (lf 97867339808788) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175128783) (lf 1062960569982205964) (lf 16175128783) (lf 16175128783)) (node (lf 8043465042451602014224) (lf 16778215460) (lf 8043465042451602014224) (lf 8043465042451602014224)))) (node (node (node (lf 29139004497941) (lf 8855391997673941401616) (lf 8707773038774536716358) (lf 29139004497941)) (node (lf 3825655833) (lf 9371729710346070769708) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 11946696754) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 909820588183601172) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870935) (lf 9371900836136794882072) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091067) (lf 8043699249423435006004) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 134148203380744) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056893) (lf 9224173760060007530518) (lf 1056893) (lf 1056893))) (node (node (lf 129205167055019) (lf 9297996768450533867548) (lf 129205167055019) (lf 129205167055019)) (node (lf 126458200178887) (lf 93469293232136) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810593) (lf 1126035154961088520) (lf 1810593) (lf 1810593)) (node (lf 3391835) (lf 765703198936973348) (lf 3391835) (lf 3391835))) (node (node (lf 1466419) (lf 6715389554328785485864) (lf 1466419) (lf 1466419)) (node (lf 14966972559) (lf 17248206870) (lf 14966972559) (lf 14966972559)) (node (lf 1144046262184165550) (lf 801718802353127438) (lf 1144046262184165550) (lf 1144046262184165550)) (node (lf 8855139796094808195088) (lf 115459861659686) (lf 8855139796094808195088) (lf 8855139796094808195088)))) (node (node (node (lf 47282624118807) (lf 6198817661073102192664) (lf 9002956974950468698186) (lf 47282624118807)) (node (lf 16711622809) (lf 7600896322462261133356) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 945866981079924810) (lf 5973401685) (lf 5973401685)) (node (lf 69277555056698) (lf 1062958370958917652) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 7010483411371519295630) (lf 9297870667660967264284) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325111) (lf 8043699250522946633782) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 97859890610184) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 137449020801046) (lf 3375385) (lf 3375385))) (node (node (lf 130304812884139) (lf 9371900838335818137628) (lf 130304812884139) (lf 130304812884139)) (node (lf 6040436811) (lf 93469293232140) (lf 6040436811) (lf 6040436811)) (node (lf 1892551) (lf 93461307228172) (lf 1892551) (lf 1892551)) (node (lf 3539313) (lf 1098971775351734308) (lf 3539313) (lf 3539313))) (node (node (lf 33538661834773) (lf 7379508369780556333096) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948553) (lf 91268122460196) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 93468018163726) (lf 16577880243) (lf 16577880243)) (node (lf 7379454313390888255504) (lf 108863060230186) (lf 7379454313390888255504) (lf 7379454313390888255504))))) (node (node (node (node (lf 41784394874893) (lf 6641611572038928285712) (lf 9224471008630530801706) (lf 41784394874893)) (node (lf 65424633258023) (lf 8855337967672552390696) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 141304022384676) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863540) (lf 137448483930126) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 50029859676187) (lf 7527046284777389129752) (lf 135255768875116) (lf 50029859676187)) (node (lf 138001394393259) (lf 9371909854331165917228) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398278219) (lf 16375881844) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 1126035154961088532) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 30239724216359) (lf 8043555121041219354652) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105535) (lf 9298140900131284402234) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 891810587452260360) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 9002776804577094483994) (lf 3424565) (lf 3424565))) (node (node (lf 105015105904807) (lf 6715425577628246376478) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629963) (lf 945844441963970574) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 891810587452260364) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539327) (lf 1062960569982205988) (lf 3539327) (lf 3539327)))) (node (node (node (lf 113261375783055) (lf 7822257235954015617040) (lf 9224317890641246437426) (lf 113261375783055)) (node (lf 135801968418983) (lf 9298113868637915480104) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 945849391041364010) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 108856349065236) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025429) (lf 9371765728147973521432) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124085) (lf 6863008549512073887796) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 98312) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 91269531746326) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101166882300070) (lf 6863008536317934354460) (lf 101166882300070) (lf 101166882300070)) (node (lf 1630279) (lf 88520216551438) (lf 1630279) (lf 1630279)) (node (lf 1056861) (lf 14093533192) (lf 1056861) (lf 1056861)) (node (lf 3391821) (lf 9002956948562189631514) (lf 3391821) (lf 3391821))) (node (node (lf 7583703057) (lf 8043681222930297585694) (lf 7583703057) (lf 7583703057)) (node (lf 14027448519) (lf 115457378631700) (lf 14027448519) (lf 14027448519)) (node (lf 16174932143) (lf 1062964968028782604) (lf 16174932143) (lf 16174932143)) (node (lf 6198808649475800924176) (lf 1108019656671526948) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 28589181566997) (lf 5829873772398985314328) (lf 8707809067571555745862) (lf 28589181566997)) (node (lf 3825541145) (lf 7527082324569524437036) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 1107983375673507890) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641107641) (lf 1098971775351734292) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52231030431771) (lf 6346391615862070296604) (lf 52231030431771) (lf 52231030431771)) (node (lf 12684992669) (lf 8043708256622689763380) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 801723200399654920) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 111060741341206) (lf 2105597) (lf 2105597))) (node (node (lf 128655344107691) (lf 7896107269240841109532) (lf 128655344107691) (lf 128655344107691)) (node (lf 1477229061658452038) (lf 115454224113672) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 2105553) (lf 1062927584632881164) (lf 2105553) (lf 2105553)) (node (lf 3408225) (lf 945847186716147748) (lf 3408225) (lf 3408225))) (node (node (lf 3892740147) (lf 7600833269868454576168) (lf 3892740147) (lf 3892740147)) (node (lf 5436465169) (lf 747686059164614682) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188794928) (lf 1098956382188765198) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 6198817656675055681552) (lf 135251071254566) (lf 6198817656675055681552) (lf 6198817656675055681552)))) (node (node (node (lf 963870386419859607) (lf 7600770210677578252312) (lf 134153975529546) (lf 963870386419859607)) (node (lf 67624059232299) (lf 9371783753541599313964) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901717) (lf 17248632906) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140443) (lf 945866977925742612) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8191210140627843072142) (lf 6862945485923151052828) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 8043744286519220420662) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 294920) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 9224480004834669281302) (lf 3490073) (lf 3490073))) (node (node (lf 1062952877965025450) (lf 9371909845535072895004) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1053962173398221003) (lf 115459526115340) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15503777959) (lf 115454224138252) (lf 15503777959) (lf 15503777959)) (node (lf 3473785) (lf 909824986230177828) (lf 3473785) (lf 3473785))) (node (node (lf 64324987297813) (lf 7896017203845363302440) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 108856349065249) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 97866064740366) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 7895963147455695224848) (lf 8707773023381373927466) (lf 7895963147455695224848) (lf 7895963147455695224848)))))))
set_option maxRecDepth 524288 in
private def p27623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17541d39164a2ff12e41bb4c5b8aea316a8bec4b7080d45ee13c81e0a2f3084c0938c3098b72e8c3148565034e058413c8c31194e434462d5177830a049a8bac16702a145ce2208348a2e311fc6534c4f989e30c28b7cc6d194e432c6455165869231b255dc0eb01052aae07580b895531104203462d888e0d22315c56703dd18a62b286e30dbe0cc41939165193911fe37086dd155611fc3158629155111fe36e86e1155611fc3168abaa2db03ac021516b84f2054a8b4c33b0829459e196831f049a305423f50b3886e0d2264ed0b3193945960bc85aaa2c705b40a848239046211c01487e4a2c30094013899ca2bf041402c825f01292af600181bb00222c12308c6110ad52ae616f80d095572aac55e8ab8a2bb08e40f782fb00f5456e17186bca2b30fc427e85628bbb1b6c2ee450b8a16034608680d08d530b3c3545157891614ac1f58562a2ab16042ec515387c20e52389c10307b600a4378c5450de203a2376c0e509761bb438951518212004c27b80cca29f04141658011019945360fd81ff1cc9452e0d08160a24f15c460648bf80b213cc45f46f38ece1bca885c1bf07ce012a590c45f00f927462b28354937b13e416786ab01921e3c385c7670e1525662f5856a91f326f44c38959014623e24dec9d1137a027c59050df8bde42c22efd0df0bbd2746050809d13a14356147815098bb31743ee8017103931760098015124530566188ca7043e316a373c6e70e9210925e3c601042122fe08388be96131b8436f8c148e5f0c54049872f0df71df437d4b078e5e0c52582c107012a013c3a5c6fb0efa1bba375c6eb0e951c8e3ca872295fb041404f851515e3449c06546ff8ece1bfa3adc6e30dbe16aa378c70d0eb91ba637486f08ddb1bb43ad470d8f2a1c324a3cbc70e9122fe04a86d301991dc625984068e77151432d877b0ec11bd637686f48e0b04148854207840e1c7437c46d38e0a1e2437c46038dd21dc22ebc7730e7511fe36e86e3160a11fc36f8b0921aa29d42cc8c9c88ff175c36e86e1160e1b8c36f85a908fe180a302c1bf07ce177a301c6030dba155419983270c0a251c2ca86dd0dc22c1c36f8b090da6156c199832d0f0e098c04c88be8c0b1b743708b070dbe2c242ad85550c02181421a8afc8f0f0b3c27c865b0d561de4241c7890f0d11fe23f848315fa0cdc57846038dbe1b843018c158bde42e2301c6dd0dc22c1c36f8b090c0632825e3c77d0f151c063768700928f03444a345d78dc215a436f85830bae18742c286dd0aaa153421784d9160632ac63f84b31915175e36e86e1160e1b7c584832d064e08445628607182a2f1c0fc81eb18b917562eb85650ba94526193831f189e0ada8a3c5fb055e07ba8a2c5750b9d450e37186df0dba16242e785670d21450615780b0a27f15dc1ab513d81d602ca89dc21d024d44e6259840492431b8c36f85870b510b3616682c505822482166c913059a255a89bd127019944d618f854d01f944c62459130a24b15148928424a2671514872911d0eb944c61f5834b06d144be0e18129028d44b688f90e6a22b44b426d4879804e009443c4b878bda15aa5c2cb850ada2e1a5e2c6e322292ebe5e1856d178917a637185e8975b2ebc5d68334915721fc01188aa8e5b1cb418a465387d6194c2b1512d8822104c2fc84de86f30de41d2511fa23e0c52329c36707b1193e32785670ca544ae2fb81eca2530a2c0f047698dda1da23bdc6e70ef5449e2a287050f121d7a38ac7890e2944963af87478f121d1a3b2c6eb0eca1512891cf9708823eb2890c54907b118be12a862f062a439488fc72b223b1e543c9511b9f5e12d47d2471d8f121c7288cc207062a1c743c4872ca22f125c333511587ee17a2889c5830b5d44461538237221f17ec0f7510d8b0616b260fcc1d183e0cd2885c0cd040e1c1c38fc77d0e3d44262f9856aa20f16442b5420f85b2083a882c583220715fc2b5510185b2072419a40f7821603da87fc5830ad543f6085810f10ed308e6108c23066943ee7e0856d1f792ed65d98bb5066943e62bb856aa1ef164c2b550f58b1a15aa879c58d21dd43c62c983868d8f1b5428c86c6a1df15d42b550ed8d9215d432a50eb8b2243aa393c7950e4d43ae1568160a1d316242b550e78daa147436350e58daa1b1a871c7890e09438636d85dd21bf0c543b887730e6143762fb856a8e9f1e543a747438f2a1d0a372c5750ca114fe38e871f0dca1b9c3968707062a14fc06650d586620c9c0c150c7831a054a627c5890dbe1b7462785fb0d220ab413c86e30dbe31140a881630b5632740b48c0c989f162408e86e30dc21b7c36e85550a9a43542f985750d1e1a4486385cf0c96193413c84db074e10dc10983c703c20d2462750d788be020a86ac5890dc61b7462d90d50baa0614093821f194d435662d85890dbe1b7486b90d50d29436e25a8376a1af0e9c86b84d1078e31b4653834921b310fc64550d798b6162436f86dd0aaa153426d85f90d22435613c90d1194d434e21f8348a1a3087c0f050cf8bf615aa866c0bd0151432e21f8406a1931b8c36f839d0b51431e37086dd065a0c7c325864d08c2092a862c0bd00c9430e0fd81de957b18bc55e50c18512078285fc357217b0e9c1bb50bb88be0d5a85cc42f0c3942de0b7838f216b02f400f50b38ade3032858c45f082d) (q (ReplayFast.packedGroup 6 0x478603d848f0131477e24e8414a3bb13548cf51db8442078200ec3a7007e011400e51d981f6010a8ebc2d903820cd28eac57706a52e065c08b7f0669474e0b6814ea3a317b430d8696a39f087c0ee43f387e617a28dec447237947363bd865a81df03bc12851cb81a601da8e4c1d307f617a28e3c443044a01da8e2c43f068d470e1f68352a3830bcc88fd11f0d8946fe22191bd844a461a8ddc419080946c622191b0a37305b400e51b7842607828dac447230d46ce2178414a36308848c351af830a054a1dfc3bf0d2946b634c868f05ae1afa12ec2dd0d7d05ae2b7816b0bf246b420a849d04b946b62b6842f1f6505ae2b7816b1f4d46ae14490d0a35317e487446ed8a2a1bb28d3c56d1f55469624e8437233d15162eb8544a34713042648562a34310bc209519f8bf2105a8adc359067905ae8ad816a8d2b0d941a946938d2a15a4349519d88620e9419e519b8e220c528ccc3a701a6010a8b3c3a722cd465e1db87450a8946562b68f64a32709e4058426183f607720b5c595221615bc130816b1e19098625a825d86ea0e3c6c0416b8b1216541fe866b04ba464c8ca856f1816301c2fd91470426360431a8633024e04941c7818b030e09840b58374a32b10fc2b78f90a32716541fe866b04ba46462fd858921f1463e0c6814e8c6318cc31886d505de463689386c4a31704d40985189875e0dca8c3c08700e94616075803aa307099c12751818af245e62c48b86a2e3143417180d0a19f16242bc90cea2df10fc2218eaca2cb0fb48b251678d8217628b2c1d10bd1456e2c485790ade456a8afc2130265456e2b6856b0bda3eca8a9c437074e0d5a8a4c1ad025d450e20f8402a26f011c00e51358b1215dc5c3471385e21c4a893c7650f39445e2fd82af03d9442e45f8f60a20315b47ee4afd871e0dca55ec5d9093a42f24dec4b5080d22fe2b78fda91570ebc1a448798bb6180c2a2462f85de18ba376c1030dd91e5608291368f130f9455e470585921c123c3c6d70f0d1df62768afc8a7f041429f4773890222fa3b6c10513791dae43c88aa8ecf12048af476389de454a354c6d70d511cde13691008cb71b6432d40cb820a032a064c1050191033608280cc8d871b5436146c58daa1b1232cc6d90cb11a9636b86a4809f0424027404b8212012a04ac1070129024608380908127041c04946a78dae1a9a355c6d70d551a8e36b86a28bb71b6c2ed471b8e6e1c6a39ec7670e791c463b387108e8b1dcc3a247418ee61d0238bc7730e2d1d863be87608ea31df43a847498efa1d2239cc77d0e711c963be87248ae71e242b947578f121d5a39fc7890e7d1ca63c487288eab1e543aa45738ed615ca3b0c76d0ae515163b185448ebf1d842a2475d8ebe1512399c75d0a890c5639983148e631cc418a40e582060392073c10301cd0136084804c81d3040c07446e18dc2445a36fc6df22b54326084910a8c0b1b6c302420f84da083a02ac11100a9014e0888052819f043406740ff821603fa07dc10b01f502660878098812f043c04b47698b0a432235fc6df0d7d19a637086688ccf1b8433346658dc21992331c6e10cc51986370866081f3042c07c40fd821603f2368c6dd0da11af636f86bc8d771b7c35d46b98dbe1ae235bc6df0d6d1cd618a85450ed21cd2653cf9d0f2715bc83e425d84ba12a6820856f1f0505ae360849d09521a6436282790f2605443ca816b0e571cac18a425d84ba3ec4845821f024e087c0f0818d1c32329c2c4821f04f2101c24e8571213a17b465050d9862a1cdc39a4ca7886e10fc62d906499431a6464dc6c10c69325e075803c84bb15bc7d3856d04ba05b46c0425d980e302c10f8151029e09ec1418187031a37ac64b81dd0c6618d412e83150e561cd43ca87370f261e0c36285370cb5325e21b843f18db3e4462dc57707aa0d5a627c5ef0ad530b60d08042982b16442fc856a981b12741bb4ba3881a15aa580c1a10265269e023802e9073449c6504629896e10122afc5fd0ad5156e4d3802510711556109827903dd0c7e18f8c0d0ae22c24650454d842207aa199c4d3070d0cc619c8412863f15dc18f432d84f2431a193c49d080d0c7e2bc8575064e157c2aa802106620c7c0d7832d049a156c2a68469066645c22afcb010ab615342348327063e0cb4126855f22e2172c5d191430c512e8e19385670aca1b7c36e8ba30d1e0ac424e9149080e30b25d1c3270c51157e2aa80210aca1b8c36e855f0a9a06142ea815d17460f62580cc6d21b2329a314c31f065a09342ad854d08d21b7c8b38cab182a45bc3368b00864f15d41938ca688ff0aac0f74327864e156c2a6846908fe084c3144c31831a049a314c55518620ccc093447f86620c7c2aa8021035e11fc199cc45031a30c2193c565064e0614314815f055645e41998555004244d42a6855b08d2020c6188bd70c5708940934629864e06140aa91790c550c9e2b2815d0a9a155401085650dc61b742af8331064e175431483d89747159419883270c5343240c145558af215dc31485550dba159c2b286df0d220ac4627455598b618a45d185750aa932161d383488aab069c2aa86e30dba17541d383cf18da326c1a490d9190a325c65bc4b306ed326e65b90d3193515562b39165082e159437186dd0aaa15340d385d502c20f3c15584dea2cb10dc37186dd034e) (ReplayFast.packedGroup 6 0x26144c187d510e22604140828726431b5c1318487037e0f9c86c87778f061ddc32c869d0bb54c764c1809d13994c6e04e84f9139d220e085810d021e220c04e88708cdb155c192866b0d7a0444085810d0ac20cbc47c93170cda210498d81bf263d4c6e08689510aae0c9433586bd163e13e4167810b136a148417a86d502021584197931b21b21e7c8728627263a4c7e2f48b1aa63b040408788c3022221042ae832b07ce1cd4243866716394c6e08589b50a420bd408788c30222210436a855d0656040412b826304b62bb458e8acb26322c6c1f386672606189c3208b1721ca2c6423b9126a633158419785e8809b01343748730a62f042c08686730cde4862336c10b021a19b490bd21713754c562fb81eea62709941285311887e450a987c1c103054c36082810900314c2e0d0812ea61316342e9530780f214bc07d53058b260e0a981c2710c3219a2980c1cb00a94bfe218843306694bf61ce8384a5f716340d38160a5f344fc8ab91d4a5ef092494152f586aa0fac1ab52f385c207040bc52f1870a0fa41c352ef8b0617b43568696a5db019405081de8a6b14d436843338666134c2b48416a5d706940cb82bca5d307b413281eea5cf09e40af51ad8b1e46b2925c3e90bf2468c2fc919f24961052972c58b070d08ee153823b03dd4b8e8f9852507094b862f685910d5a1a442e49106a317084c8c5811aa28b1b248a252df84f2077a96ec5790346174a96dc443080d4b6621b807ca5af11048a152cda59a319296ac111021600f2969c11102164b461e4803ca59f2e7c2698b90a59b134c5f152cb83f2077a590c10b021e2c82964c111021600ea963c0c901ca1c3438152c58df62c1a961d22701994b0616786a6a3f3032c8fc804aa57f04c495ec55d0a9e15f42bf8470a57717c40f548bb874e00f241ac111021e280c45d800110694ae61348130a56f09b41328130a56b15a416c82dd0b5d0a6615e8299049d4ace0758aab256302c4957c50101a12f4e614822517a506060f582d103dd05f60be832303011d2e0df83e70bb911ce131848701261d2c026446f88e6152423752ad891611a2955c3e309de1d7a897c267225d070e2b48565026604c40f581ef05f2070c136820b05794aa6248848906a94a9e1e48382a3870d5c2e985d50b1214b25e2cbc5238617a28a4c579229144262be9108a54b162c1e78382a547090c09952a18882100a94fc48b08d94a7627f86bca5370fbc02a51658af2459294cc6bd0c45496e2c982ff24b54a5e34986990bda1afa94ac53125270c0c368529185fa1b42947c5cf0bb24a360e385e8a2af148c8ab528b8a5e47b2944d1fb0d4d4a1e2c6815ca50b141c06852838af206b4099528184e601ea93fc57f026549f6043800ea4bf06842c6857924be452a93dc4d1233d49e60b082d302b949de20991ef082d49d60ca81d1025d49ce0e98052a4e316342bc85d8a2af122c8ab429f82ee0a7c0af526f87360d9c19a526d8afe058492fc12f02ba0bdc133925ea4d7058492f815ca4d30c0403c852f01fd499e2c681a30af2499c92682fb01fe0574099812f0462497a926c58d2499499e29985350bb149962c9815ea4c70e9c930c045007d497e0e482d305794976097812b0aca496e17b8160a4b32f7c05e8bb09613042c0878b08a4af042c08682ab01614956088810b24a7068401d52298af648a2928c2b501612346088810b021e23443da80251101493e2fe8412a49b068c0b0524b891249262958334a48f15d4364864aa2cb17442ec9165025d49161a3800f024a10dc04282130101490e2fd81ec815f0bec29480af01f549062fd81eaa47f0874092523d80aa07140ae523b891a199a91cc489081211b291bc4610bea104a91ac2750cd148ce02b847b012114b629683030c8e1b428f9c39d23e548c617085a70d7948be24d8277013148b60e980548c9f126c247864e8933122c24c8080a4572e1c35f522988ce0d5a913c6d30121489624d8668a44722244fe805911f9184e30982dd0ad6162435e522189a20e128ebc5f321dd468e27e850308290c7e18f91d6a2b30c7c8d15157863e456239bc31f22ad194e18f87368ac70c7c3294335863e158a15ec31f06690aee15d83170579487e0ba815ca43b0c7c0ae812f026605d41338334a43712741d38386a43331144e75217813e255a90ac58b0ad5484e1e48386a423148417a873486630cc41aa48e591de01a4437486791ca01ac433520f8be6441a906d11d0d89482e4b589c3013a2c424cdc4d50165264e46f899b0142264a904c02506e5481e2c882b102bd47e63748708993b0a3c0a9431f863e3272655c989141601ac4454c8b843a077263fc59123f1311658f809d13092c2611e807a95e312d420249a58ef61d7a490c0d3030a010a41cc4d307091da64d989a500da21f23adc00316091b760098af0863f160418f8c450dba06143ad8163029d0c7e41c8b0919161da463f831f0b0e24845c38389195648162598374a407437415a52018b0215aa8ffc5fd03dd47f62c3856aa3f7120c3ae51f9856205828fbc2ab02c147d688e90e48e8b160c5c346e38e8a1e6a36ec31f0dc61b742c085d0a3e716141c151f184d6199a8f7c4fb09bd47b618280fca3d717e426a8414a3d3010c8f3c03d23cb071402a4bd7830a457a5eacbd717aa0cd28f1c443230d))) (q (q (ReplayFast.packedGroup 6 0x11cc5578aed000244bc50940c181b20f9c0df8735062a030406286f30dfe432406a809081b306fc06f80dd01b20c5437986ff264106f6143804d021e230c08681111082042c4da80490aba10840de825f04ae096c5098aed15964c642cb8b1b11f20f9c2909235021e230c0868951021626d408086010c32185c58b8c4509e612049444287809a042c4da8049021a0c942ab86db0daa1b5c5a28b1b11f2311433e85b5245506f60268537084206f408788c3021a25440888841021626d4024855d0656040418a872d0dfe120c1728a1300021d9c58b82870cd10b960268537084206f4088884100924c6417283e7163514de08589b5021a0bd417688f90b2e2bb2210c10d009a254408589b5064a155c16482cf15961d4c62242e5821e230c0868951021626d42ae8101062a1cb437f8483246a0a1c58b84f30902016439a80d901210a1e3008615188a13e435341bd822221040df9319163501360248111021604040868883050e027416187ed009a14dc2a1853b090211ec24389c7139227340de820f11f20b9429c842121b114e62ae810b04be096c4c789a30c3248d2172c55d0656042c3cf87910d86189c33286010c2a181a107c55d065618f433341bd8216043417282eb1352165c47c404d82160a1c04e81110fda0b0c4418049065604040868325041e263c00081bd04be14e447c804d13961b6c1f386f505ca26a42cb89cd0e9a2c1402780570dde268c3bd8bc70cb51d36085810d064a0cbc008818313251bd612f81bd00020c5435086f30e990136088810b0fda04042dd85bd138a01044ce83df22c20b9c59f804c8a73220c12f8111021602743f681bd00020b0c08086d505d61a8486c8315017a1e7c379804f0a721b12107c10b050e027408887ed11060124080810d064a155c37a820f061a095c131825b135227344d1931913960f9c2cb88f90c7e189c32089c90a321b0c3ce876526361d4e30b86be8c7f157419586668b2f1574195863f0ccd083e143809d02160124086820f05ce0b94175899d135223e409485bd139619b44e785c30b2e1a7e2a7832b063a1b4412685fb0d2d165e3648597195d19b619285570d7a1afc33e866c841f0a1c04e811102161fb41078421837e1a7a107c287013a1bd408582c30092157408090d90f2210844d1820f139a48d430086172636181e35389ce841f0a1c04e810b02021bd4161931913961cac39390d90f221e0c1928557041e1afc2ccc6010cb510860808287013a1bd41618b070df6220c02b84210129083e14382c3013a0124085810d064a0cbc98d89cf0d521a9c30385990c02268c4c9820f03ae05ec148c14b05211d3605e804e8deb042c36d869fa632272a210c10b050e02742b0832f08421b6c2f489ca88430a1c085809d110604443f68003137e015c1618101021a436458383150e9a1bec385809122a2482c2108337138d10868a88111021615842ab84f3229e033489b83a5171a4b442108aa917710a1e441832b0222042c080810d064a155c19788f10faa0ba414389850d7e1a7c30b8615127625d415f825b00b612045a086a10292242a350c001037a4b1404a469f8aae0c940868287130a1afc08588f105d2220c2b0832f130617a44c0869f0582060c48f469f821a04443ea81bf090e098c36c86010ce3040428d466d8b922e1a28dd0d90f06196a143c10b021a23c41748883058a0a1c4c18263021a04443ea81010ac20cbc2f48981037e0f9c87042878d36012414383118d2632a2143c69b0aba153c195831d050e1b4433285890bda1a5a143c10b021a23c44418049021e18fc31e894500fe01a43648bda8093153c085810d063a043c335866d0da215d414386370c7e18f403f804906220a3c4418671013a25e44a2806f0a3519c6085810f00fe26a44e4806d0a3743d45e843118216043c2ab83250cd61af40888101021a158419789b510822c7c4a888c316322bb436b84f9059e11ec28d825705da17a458d81bf07ce1cd2024c66b0a9e0c7436886270aae0c9435e810b0202043c25384b709620c4434e88690dae012404f86f50ed226cc23d86598ebe1d4422440498dae042c087807f0222040408688e70f9224fc4a7806904ae0bb423d844917b21d4c3a786a10e021cac399804901250c46085810d0cb10a1e3368557064a19ac35e810b021a0a1c18886598146028433888f6862319ac2a7831d0da2189c088810d10fa0c4432c86f5013e1f241f383df12a616ec4a546598d3a121c1318557064a19ac35e88690dae12c42538111020204342b0832f0eca1e042f486590d3e1cd43bb809f0f9206fc4a947778222042c3f181bf136d0c462ab83250cd61af4434869d0a9e0c7436886270eee0c4243ec10b021a26e404f895490d3042c08692168eef044408686f5013e0bc43e4892507ce16f44a946f58222042c3f183e707be26dc2dd89ae8d3b042c086810f10d2027c43e4311861e0c3418884b1094e042c080810d0ac20cbc24387650f021dd42f486590d3a176c4db809f12a50a1e335854f063a19b436886270aae0c9435e8111021604042b0832f021e17a49918287136a210458f88c3163a2c6c36b82cf04c6121c0df83e70eee1bd438090d901b6035c990d0c9017a0242143c111021604041408287110602744e689cf0fda4c844e5532382220404086810f12a2) (ReplayFast.packedGroup 6 0x444085809d0fda043423992ef072223e417581bf0a761b642d085a31386264c00981bb17161cc4147871702e106fe36c81bf07ce177a140c539059a108436c804908e64bbc300804d0222042c080810d021e25443ea887111e2121c131839111f2148414082c1058a0afc48f89851276169c30d896b12ea473495542818502042c08682cd11e20134024847325de0e4447c852112a20ba429c8421021e21c4131848702221f5436c86010b2a040425381bb037e0e4c48f853b095e1694352896b09060f8c27a875c894f1b64338428182160434026804908e64bbc166839111f2254447882e90a721084087887104c6121c36c860102020a0498b851b0727043408887d512a2013402481bb037e247c2d1853a8723153c18e8392859b012423992ef009a153c085810d063a0b341c8867311f20e4e29b86d08723012423992ef19510b3629c804908e6180402685950222043434e887d090e098c1c987c9059a0e444a4865b0ef21dfc24186030c0a254c2d0886909d61a8a1c8c10b021a239c28a81110f921a7413184870db204041f184e90e750b36085810d0726239c28a81110f92013434e853910fa121c36c80490b2a040425c84a7059a25241f1875d0e7e0e42166c04d094e042c086839311ce145408887c90d3a14e443e84870db211cc30080490b2a040425887790f02120c3b283e712a616842d28869059a1aaa258c04d0d3a14e443e8263090e16642394393809a1a7429c887d04c6121c36c80490b2a04440858101013e13b43f1854310d2165c25c84b1072626b42d080c5136d0e4e1f180130eba1cfc1c94597821604443f1804908e64bbc300804d0b2a043432d877f0c0618144db85a10b4626b44c980151715150e026869d0a7221f41318487009211cc30085950f0d14ee085810d130202744e54539809211cc31f85378bd6036a210c04d08422c72257c04d0216043490c447388e6327a252c43f137911ce2b88c088843042c086931c8623042c087807c85e315f42b542ed8b9a1a4a172c8190026247a143c5ef2365083e0c28160837b15d44ac41218bea117420b40df879e4b9206ec5f701b7160487740d9865e0c742bc81ae81af16742b540c5837e0f9c43c40c384be1a82024c049009b042c08680b517d101262ae832b0222042c080810d064a155c0878049009a030c05180a110be1ef498c88f30db60f9c06b80d911f2031417586bd0d8a23dc3cb911d09d60b1424187330d4e121c300866911e9036606b810d009a030c0518111021602843de931911e60f9c36d8101064a155c06c80db0e961dd43b284eb09ce23dc47686bd0d7e19f430840db821a044408587bd0b92171c470804111d6009c5d040d9821a042c087885f08f6121c477820f11e9035e086804d01860284051810b0a2223ac28988f9064a155c2e380d7058a0afc47b88e30c261afa06bc0c3009a028c050810b021a144c47c851111d6173447082e7021e217c28788ef041e23d413181110f7a4c6447983e7037e040487040c38222042c2b0832f01861f8c06e9319009a1a7406b887d090e0404085810d0186239c27680db01b223e428987650eea1e0413181110fc626dc32d856d0c0903662b0832f0bd2042c06180db009a1a7406b887d090e043447384ed020203643b28775136e1ddc2ee40d9809a042c061854f063a143c2578511136626bc2e085c701be036436886430ad5036636480d881bf0f1c63d40d98aba153c192855708d217e434b80d90829035e06d810b0186013408680df0242035c28785131366083c47c40db8216030c2b0832f0db6036a090c10b0186013434e8481090a26c419c89aa81bf042c08887e30ac20cbc06ec3e701b5035e026810b021a030c47384ed02021d943ae878f0e8e035a06dc5e9136d035e026810b021a030c47384ed0d3a01242ae832b01ae180433440d78216043447383250aae4b044dd86bf0c2a26c402c84248187013434e81110216040408683250aae027c28a87c9018623e436a931912a60f9c06b86bd0d7e4a5c300858f01b621f430a8617129a24bc273848100b61d745dd8747096a108a06dc10d009a027c98c89530a2a042c06188f90daa04443e483e70aae0c9406b86bf0c021af494b858f0d3a098c243810118f6196c25289a481af030c0248310818b0c942ab8589252d030e086804d013e158419780c30bd2254a061c10d009a027c34e80490aba0cac085810f0186031443e8597041e24fc03f806917b61b2433340c58222043404f87c9124a008c1f381bf0db6145434e8101090e0314086811102160c942ab84eb09ce12844ab894d0d7a1afc33e80db0b8e01042178b9e8187030c0268111021a027c3e483e70db6145434e81010b8617242e6894b004a036c06b887d0b2e083c49f894f00d211ec37840d7890e035a06dc10d064a155c27584e712ae253406cc6110d7d035e088810d0f920f9c0df86db020203163b287750bb9030e088810d009a027c3e4869d0092042c18782f501b6035c17882ed11f2249449f85bd0b2e254c43e83e708e6000447f866d0252048461b85c30d921a7a026c04d0ac20cbc98f810f009a230c0de8b1d090e098c143810d12a20444420810b136a0cac080832f037e0f9c06280c1017e030c58280010292284a062c10f11860444420810b136a036c06b82f105da)) (q (ReplayFast.packedGroup 6 0x49a389c51f0e25184e28c8612939715dc4e540c58db6031237ac58f0de906a62be81a8846715f411948f18af223c23c0c58d0f0149562fa876891ff164447f466d8b0a19b22efd2550bbd49be13c80d3017149b624e80b8a48f068c2bc812ea3072c04985914b248e0bdc8c15267831a44ea5e2c1d11789497e2bf8ac2a4bb17b48825249a14a44bc85042d385a60aca347c6ad0d1d491e2be81a124aa08cc9235225843a110420392250e9d491e98581a1035249aa91ec3c906ad444e3569112a473087c618523389c200fa918c43f20893fbe2b88feea45b021403f51578bda455a4e6c58f1399260e2c78982a45708946185225814601da39dc6d90e7548860f890c4a43b15f4907521b840e0252122c5930b0a3fb20d4c245035204ca90cc6d50dae19da90bc58b037948462f590f297a3077c5e8867885e317ac178520b8442110c86451d7896a3a2282dc4b720b5264e2bc8992a39b10fc8be429d8b0e05dc14e815ea38710dc20351b38be215aa8d6c16302a1468624e90cca31b0a243a751618886088420380770146476a8abc6ad0c45454626d8048a28b16144ac512f8b0e25623a7c21d03c1118e2bd846288971d3c22550ed8516431a354c31d0aae0c9415b86a8a1d30e7c262853aa1c307f43534fd9843a08847ec50c981aa01da85fc0d50155397e36a918c8e031c043cf4b1d893a2c72701cf670bd63d92349c1a30b1a1a4a352d2d307921a949534de383c2061413c84ae9bbf16440b04dd78bf643a2654c2250249327e2c88b86988b0f540d6869f25052fa6311861d17b709c491d47778b161dda5e8c69b17a12f66144828d1ef52f460f88622978f058c0ac4b458af6483a5a0c1fd1f292c7e2338c5a963b0e2429d4b1b83fa077258cc1851623084c93f4aed82d2053a1e9c3d307820cd2561c4b5137a10dc85f4ab987b6465a4e7c0bb00c9118e23183d106ad273626b838493970f540d69149138f253c01f49c5a2ee05724c0c981024d270e1078126937f02bc02149bb883e10124dcc26b0cd126de17d80fa936b0ebc1bb474389663aea1dac7330e860ed24d9c44113791d26145815288471d2421149b182da007a4d7c53301f526b61d390b293571b2434c49a9873646b24d2c1ff2091268e0ff90c4934307342f4499f879e378a4cec1fb03f2397a4c9c21311e1263e0fe8778930b0614091498389ae0e1a4c0c20f03c1255e21f840292ab0bf415b49538266099c097494f839e24fa4a6c28902a108ce1198132928b01cc03b8257012924fe097813304ce0522497c1fd00c52496976840491ff0ab40af48f9838a0af247bc5e90ba50c1618280fa91eb12d420048f388820d1a478c1a3026523be29291ee91db10dc28d48e788be0d52471d269016123861e586d091870e0c29284dc8c5f040c31748b58482451a456c2ff063d220e000882690fb1a1416b86ba90f70e1c978924890f308c4940813090d31b24347479d9586267c03588ac8f231e244d0806911691e26037806d10f51dee3bd8ddf03f2380a3c3c4ff0d6d1e0e05884de8f03068c93c477f87b2149429581448ef707ec0ff8dd68ef30a240ef4777878e0e1c97c83828edb08f40f54769847e07aa3b2c279094d1d4e27d850307091d3624986608e9707ec3a3c22103b91cfe0fd8c8a8e6307ec8e747238692486c20346ff855a129a37ac4d10b86492c1c346f3896a0dd2373c2ab03d91b7e14490c2841f09e410746c3888245f2354c4dd00911a9e14681de8d4b455c1c346a18b0e4872317c6d52421184e36a862e818b042406240c38212030a14cc2f705310976309825c8d3f15dc8e1469d86ca49ba349d26d24fd19f624287888ce317bc8d0466d873a4b8a332c58923ad196e12d9232833f067c92e4643a60248f231fc3fb24e518f636b876c818f185c063461b8b0a4bf20a2c5fd082d050e0a28329028518662c692dc8c0f16248a2423b8bea08ea2efd25f250517762919238853f164414f45cd8216499a2e1c58f244116f62f990ec8b3317cc9234597834649c22a1c4f90d5114ee2c983848a730c04983453585be142a290c4932605146e2bf835686130c2429a44eb8afe0d52271c277244913861fd922c8963142491844af8b260582253c5fd03d911ce2838ab88843143436f4393893a10dc20b4391852e4baa166c4e30a8e1382140c57904c7066c09942298afa092409941bf8bee09040f541b78be21882063c2dd04e2030635d85510cd102fe27f86ba813b024c11487230ded013627c86aa80930134024811102160404086810f08e618049778539059a108436c8281013a26d446188410722121c47c852101820b2c16480c7017e0b3c53e8acb163e186c2d38b1716221b9c95540c1859a042c04e89b5021a0134024847325de0e4447c82f50a72108408788c304c6121c08888410db2180408080c114fa06ec28d40c1859a0274080804d021626d408888410502043c461853908421b64131810d009211cc977839111f20bd424380c11636148430085950b4616942578b1109f21aac1f191fa813b0a0429c82cd08421b64024847325de180402685950222042c080810d1106027416182630fda0e4447c82eb037e14ec1c984af262e4c6c96087850f22447486c81b70d8a267428e85bf13890e4e02682cd020201242ca853908420a04161888304c6) (ReplayFast.packedGroup 6 0x59c403537f8216043c03d8213064e30c45cf5379893a101c61553718b1615d486e48498fa6205c00b884890470444085810d0f86208c9b88a510022249a9b8c023004e2702074cbfd0a9e042c086855701d2136c8a084d8a59312741ba8377074e1f0a074cc7b1642042c08780e918764b245cb92d911554b2618e832b064a2ff4584832f1846042c087925180f6084c8e1c11102161dfe8bb803a81d32ff459080e90bfa4b2496a93690b9615aa074cb2117fa4cf45848561065e0c743bf81af01d22c8424e828506ea1f0c5bd4b3f842609e48ff4285893a26d2074d1c317fa2c845cd8b91167e019c0808b8d16de127405e837506ee4334053838d07160eb413c828501d24bf438681f10e664314240805ea3872ff48e1937104262ff45848b95024a2d2409d8b92a387042c584849d021a02c413c8b21136a31868638c2697fb31849a38c612386307c61c8bfd26862de413c9174a387134c26b9250862310dc1884c61983e3184629849d0216043c8e1807c98c30c7460f8c39093a0cac085810f164231345bc8c6118a226d45cc807d00f6118499a824c99372444431805b1235318660f8be109a231841478be1093a43345db4c8983f2431260fcc1f19122c84085810f26f201ec124807d04264dfc109843719362f8c0eb934717c600841fe854f0ac20c749bd92cd09aa0f643688596993731c40f090c1187600842a7856104f20a340248c7309a20f6464d8596a6ff075c088810b1736494c61d934721822f8a9acd35918514df60ab856a8f07162c2c68782a6f7042c08680b2a6eb32042b88c04983f4dd460f93799912075c195810b063a043c188807b08c2093260fcc890216043c03d807d042610dc9bc81dd03c209e402484d1183e07e45e5828d1755307e1958325065e0c7460f828d17b94de699a81dd26ee4de40fc88ab18094de64558bbaa6ef2e340fc8b92a6eb075c64493470216043405984d313362c842a7832b0222158418e810f062201ec230852d049a494c1ec859699133224085810f00fa01ec21b8213080e12748bd8048a6e704ec09153718216043c03d536f893a02ca9b6c21300f54dae088810d008e02f43e252518d52042c0868325063a4942354c54f0d514d0e2a7810b021a155c9a18048881b15742a7810b021a155c02480b1222a4d1426d84710b12103487c53698a9e0444085856107b2171401d5355871e0dd2494c10b021e4d523e1c111021624a49b487c3002e1f8401488068f870444085810d0f8600a43de53698216043400a80250026237a494d367002624a29b3c111021a204c00b87cea69717dc2fa85f326954d966288bbb03fa32029b1c441088e324a9b0cb5d010e2eea9afcb490f3a2e329aec57924014d6e5c78b49230e2e3262fc21d044a317a9acc3af17294d5e195832f028d4d56120807aa6a715741958111021a1584197810f028e0da45ad87cb10d600044805351855e1354024534f80d60d222afc55f268d4d36085810d016124a6085810d1252008c47553458a9e0c942ab831d26894d2e2a783250aae0c7415a84d900914d26088810b07aa00f28a8c54f064a155c18e9150a68f042c0868325063a266c92853458572137c02453438162136a9a0c31d0a9e042c08683250aae136402480b305711e0e2a7810b021a0c942ab831d056a1e0c024533f8a9e155c26d82af09b14cf6192832f02f1482e2a7810b021a155c05980b1056213628a8c2b322a11dee3bd8b92979f2e545e78bdf184a30ac9058c3490d317cc4344b6d855a2db23d9c0070f654cee989857b21b94ce605884dca66f063409153358222042c0d6803aa667127413c8048a6631434068532f85fa0ae2996c55306d14cae0a2931d091214ac23846bf8afa08fc131453f8d721afc26085052639080629f82008d3f066c09781d10d3d418e35c929d085a1af282dc48f092a104a3b4c5f70ed1414e0e78054860314dc2f440f98602020407c4f37810203ea796c6810da13cae14d9242981f303c795905b20a5303e607906309723cb2607c4b509663cda1dbc341076d07160e285d4970715942d44b7396e6303c0b38b8291f30bfc47c5329839605e2895c2f704a13156955912b03da09442b3812e96e705a40b68b729783301c5e081f918a94c9e25a80a6a557092c127857d025d10d62838434885b10b495548ff883e4312456c26511fe22b487553258d5a160c97786910a4e13ec26d532385122534951c11903bd1c460d592a28a3f147c18a871101c94c862f881ec8f3b17f48c3821303d607c403147918f221e7234cc5910d313c4e2c6857924ea1742784d11b1e263c2c2598f08a237446c25c84b71f354c7e8b784411f2d4c762fe841490f71d4c43d531b89fa137a981d30305994b8e1158879262e4b8a98cc0590cf94c4e8ff9313094d4c5e116826f00f54c1e237846d09160d4a981c4dd09fa4c1297ec4a724860b3297cc5e90ba94bc6058830103dd26be01d89af007d4b7615f92dca5db17f40f552e58306161c0b052e38ace07aa96ec2590e554b4615581588e371c6c3cf52c58bee43ca960c2a3055a1b42955c5ef08294a5e24b8660a51317b4311861d092e09c43334063810e018a43dc48910f521a62c48868a50313ec2448523066919d62598674a4e70994135861e84ef126c13b8666a4e312dc85f4de39bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x51413c82ad085e08449768251257a440c19785830b1e24fc0c281530aae15841d2832f064a05ec1958211063a30f45fd8c4916ee2ed462381ff0fc11a0e2fe86a90aba0cac19284d118ae1a3434192fd042210bc333861c98af17f4354856b0aba0cac2fe8667011a0c9418e857f2676094434292ed21720842354c6650d51307e1958325065e0c745c046a98d520c9418e8c1f00924b1415c4c1f8d52153c2ab937109bd2f861ce85850b511aa660f86a917bf17d42ba921496f347cc2f4401f8efe0c9418e8593011e0adc024815f095e12740b1818516f2007c5ef913b17c12de63bf8b7922762dd200fc08d06560c74125877f003e02f492c913b176d007e3bf810b021a043c053801f07124c141d3834900de219a354c6650d51307e60f86a922a217cc8794c1f983e30d62fa90f29847117428d4c1f8cca4d1260ec45d066130263bf8bfd888232125fac167226d2f764748bcd00262f5600b87a6979b0444086810f11d2218c00a87a096a7042c0869140814b02943bf47e1871e05bc52f47bd8f7a1f82474c10d021e21b4088810f113e00443d747e58efe2eec5ce80bd014b0354052933316a51ef6088810b021a1ef447480110fc91ef6088810b021a005c00a87bc975715ec87f4ba9973a12e45d44ba18efe2eac63a8ba119312eae3bf90bf24e212d46434ba1897242fa4cac1110216054c0c28377074e010246fc4b325b51f86088810b021a265446f80130fc12e5e0148152908f04440868847150600444b24b8f821a043c4318013113d2e2e6328a0717c52db62c090f896b72fec60e828f17b92d4e06a80a696a301242a7810b021a155c99c495983fa25646474b4fa6c60d225a2c405068a2d0e20c915a9643068c9434b0982ce053a3bfc08d0efd281e269937a925307f40ef490f86b20d1241ac057118d1fd60468b8f17322e445d39161173d1f763ee84eb0afe1fc6046855d0a9e483c3f847dd96ca0234195831d23220c94197890f17aa4d5c610808d06560c7412587f518ae0234195831d049630843ee8221168a30d23fac111021e20d23eec111021608743ee89890fea0094503490f811e2e8241ac8350fea000c44547f1982a11b2047c1110216494c0478c2e8caf15ec897408f8222042c929808f0cae00ea3eec08d06560444085831d021e075c10e824b111626243fa806b0006282c1a588348eff0cac192832f063a2f5232bcc21130918ce1108c348c5f17ec15681ee8a2b02345e6844717dd023e088810b24a62d5428a82ad011e470a28ac08d169e0444085925316aa2d6410e877e81d322ec1a4408f811a2d3c1098225043a2dac98a8b58811b2d940468515161203a492b8111021a043c047862f000a001c31987a08c5f0234197851516120cac09f862f01d2495c0478633a4b22dd2317c111021a043c3df800310c10c465b880471719023e604813b0216043c9b68124811b145407492570216043c1888b2100fa10dc046808f173e2e44203917d093a2ea41568048811f1fc4188408d8216043c28a831100f6084c03e843712522c840749257011a2f9c5f78bab080e127420186330092106420f865703ca078c3108bec811b03a428a810f02160c4403e8437164202345de8407093a12dc02482ad1795023607485150216043c188807b042601f421b8b2116120cac192832f063a02345c08b75080e049c25b818521d62e2a046c90f0216043c28a807b00fa24a459080e924ae153c088810d0aae011c05e87bd0f421f2c046808f06961f3c006801900360f6c0dc8389260a136c02487d52582078c27487dd26d60b1c317431186221454074925716f62f8c5dc80bd0a2a2c241889352921f0c445ad810b021e2c8403e84370a2a03a492b8b5116c2101c24e84b716da01223f8c10b021e145403d807d164203a408892d500760d3c969934303ca4df2188c311068d145660f8c568677044408581a7007503a660f833b16f2042c0748b090676012413c810f00f6084c28a47df8276049228acb7516ee431c8e18b6e867703a40248325063a4dec1598b09185e042c087925101d2012413c833b172645d45cb433ba67a03a4033832b0222042c080810d064a0cbc18e810f18c206bc09f833b1686308c5ab8bfb0276011c40087bf0f4a1f7c3f887ef09da0b2c04f85150366064496380e5011a466a19dc32f0656318409f831d035e0cec99e8111121e2fd45a9818d008e2ff43f8490f8222042c0868167259a2d540c688071322243c0099208a59b04449c0818d185d318660f8b0918ad0cee19d8c7a986f2f8c5dc80bd16f530865fe8c2e8fc727ac3f88003110d0cee07480490fc6042c087807d12520c742ae854f021a0c9405982b90b1e0e141c383c708d20cec98e4bfd827630223f1c0e90092042c0868325063a02cc15940e98222042c07487e3079e00f23f1c0e925b20ff4268849d0fc64b3c5cb8ba9051e2e348668b6e8fc74b645fe87e306222c2407483fd1642134463085fd09a60c7419284d1057207bc10981110216043c1a38349024e04946188029004e2d5c00387a28fc70c445fe92d9161203a41fe8b2109a2134c18e8325057231845ca8c2117be30dc1478c9d0222042c96687e300520d22966c0270691318661d92cd173631cc1478c60a5b3042c08792d917fa2c249bc937f093a101c61f5381808e) (ReplayFast.packedGroup 6 0x5ee3bf8111021605ec9b090bd007905ee00f934d04f21dfc9a48c63266a309c4ca8075043a30ec92b8c4c827f153c2ab84d9014b4dec00f408f880e2e7a00fc77f011a15742a783250aae0c74354813f08e2023c00f84df00920adc0a280a518e2303c96d8c64814b1dfc2a78557011e007c26f86a90aba023409f8471063a0c9402482b7028a4d8c0528bf117ca1dc45f340a58a9e155c047801f09be1aa42ae808d027e11c418e832500920adc0a2877f26c609e45d0817b014905fe472894282f7007c09f854f0aae023c26f86a90aba0234238831d064a012415b814504f22e845d4833b2689029618e8325011e153c2ab801f09be012415b93450d521574046813f08e21dfc19581110216043408788d9139225e40348aff04a2078c9298ae700ae2e3200fc08f0d520c9418e80a5196a2fbc5c48bc9003e0ae46258049051e468200fc6a9022202945c48bef02f62f2405e813f18e211b42ae808d0a9e11c4195810b063a494c128801f028a47fc24e8279015105ee35480a5027e31c4047854f0aae1374649817b181243c2052c13f18d21dfc052808f0d521574046854f027e11c41928557063a111c1a483a704320ae4024849d09ba19c48f98b8502fe1574354808d0a9e04fc2388557011e0c7419282b900921374338849d179632cc866857116b508663bf80a5088e0d241d3808f0d521574046854f027e11c487891f3093a4c0c3388b85011e05fc659856d195d05fe0478557064a1af45d7854f063a1aa404786d10aba023409f8471021a02f4866897f0cde25f2052c6a9027e2f8c28a808f014a05ec5f380e98b261c8a052c6a9027e2f8c28a855d011a153c2388349074e19c45f6856d23e62faa047c08f0d5204fc5f185150566163c2ae808d0a9e11c493d872317cd023e15986a90aba02342a7813f08e21dfc052808f24f603a46498c711896110464281111712042c02091f3030a474c65640e98d521574046854f027e11c415980a524f61dfc088810b02fe4d8c074417f8d521574046854f027e11c415980a5011e49ec3bf8c3b18ca110c6328b7b080e1274024861b04f2458c63740a58d521574046854f027e11c4159855b0b9e10343bf80d50b1e19ac085810f088e02941a48347219222041d382190446088493d838723e6127485f817f017a01642018c1e82ff0b0c08581110fd6043c4408003090a1dfc192832f0cfa25144cc86f702fe1c9c14845cf8d5211b22adc77f0566163c354855d011a153c09f847117362e9c223927b0e462e7a159c13f0d521dfc088810b05662fbc5f18be5088e0d241d383af1722173c0d6804085671aa42ee808f056611b65c48ba7179202f405242b38ab61dfc22385dd011e04fc046846d056610bc354855d0a9e11c4195810b064a0c7408782110dfe093c3c8936511561dea2eec46d0ab61aa4159842f08321a0c2ee93350d1917765c485dd19611a363468783171a2dbc4d18b928f071dfc22388ab26e91a363bf8447190222ac5d2468388da1dfc2ad82b3085e1aa434686831962312461985cf24562e92346c6a90efe2ddc5ba8b892456173c5b746838d52156c046877f056610642ee84470c5a173c9ac87e5044a22ac9ad45dd9792268c60c45cf8efe0444085862d074e01040c2862b185d156e09f8c6888db0acc20c813f0d521dfc2368c7118ca2f8c631844311e911b6354877f26c6153c2ab84db009209e423684030222042c1a483a711562e7c0478041235e30fa236c40318e90ace09f86a90aba02342a784710efe0c942b0831d08da01242e7855b0ace15a42fd86870566023c1ec85d9034606145e78c5f024d156e354855d011a153c09f847108da173c02482790efe0c9418e85dd0566156c6388c6517c6318c22189bc8ab71aa42ad868317de324c6258c83096a2652341c77f0222042c45d862c8ab71aa43bf93630ab62e445cf89b31739156e09f86a90aba02342a7847106560444085831d1bae15e41a488ab04a2156c5e98c828bbb1dfc354855d011a153c09f847108da173c024832b0222042c18e82ad011e441c127840d26c60d24346855b1156317c2bc8c288b9f17e4207446d827e1aa42ae808d0a9e11c42ab9114881b04fc5f18c37014a2e6a09fc5770b9e0c9409f831d0d060acc024854f011a1574354832b049e0cbc0a4813116ca055c23684d10bba10322e7c13f063a1a0c354854f0ac20cbc36893450f0615dc1e38b790b9d1a0e18e808d0d520cac09f824f0a9e0c942ab8683056e012426f84af24ca4c3c1e391f28d070cac197857702921a0a346c6a90fe91a0e0988b650fe2055a319c77f18be18ca0abc6830d1904fe354808d0aba153c195832f02ae11b43f0813f176a2d94341c6830efd1f863f08bfb865e15fc0d1893e976b153c046855d08da0cac197831d04a204fc3468b6598422d923f0c157232205ea346c77f0216043c65546838d0601bc03690fc8d071dfc085810f112a01a44c6417b864a0c7415c8b5082af05ec34181570b164d120abc6830aca05ec354808d0a9e0cac1928557065e0c742c984df00924c740ab842f04224bb40a4812f04a11a0e0bd85fd0d5215742a7832b064a155c3338683042219c4217856b082a18741a784df23e64a72341c5fd0d520234195831d25da440c128417b8bfa1aa4046832b064a0c743418049263a)) (q (ReplayFast.packedGroup 6 0x22e2c191088113092c044808d16fd02260118389003e042c0868a0716fa02cc039c49d06e90096220872280470094011404995521dfa012c0250092007c012836b2415012600f877f01120ac44e6804918ea127455480728113007c085810d01124dbc0394089803e042c086936f003e495c09f93050b260e9c044877f18a611040bd408986921dfc9b184410aea02244ac8bbc81131dfc0ef8c8b04f249346154025803e495c085810d140e4dec058849d04f20cec012808901162eec0ef81f91809022e00f937b093a26d4039408980e626d46284025803e042c08680b104f2495c5cc937703bd008e0a3802316de08645a440238522051c012808901c22dec5bb8b3d003e1dfc2a78111021604342b0810f140e0f645be8b71075e036424e80b506e609e40a9815100461ec43e780e301160b2c1f0877c81130a440128b7b16ee2cf40a3801f01361dfc2a78111021604040868561021e04a4503933d07b22df45b883af1382265c06c87e711d606ec16584e9019600c443f870b031e022418a4129804a03865bf829116f602363bf8441064e0292012c291028e007c046855d0a9e0c9419780e1140e0294235849d02f20092071c77f00d60d0a012c0730efe1ef42368025269e0792070c77f011a15742a78111020204342b0832f063a4cf41ec87bd02ae208c07180e1004a06bc1e3806908da11c4313812910221f0440583db09ee1904323881b18ba1b64243912721cd04a6313846d0f7a1dfc1e3806902220404086832b0f9a20dc16581290c82191c3fc884d109e097c0dc86d922590cae313832b022204040868325002e1f1c09486410c8e08fc3df87d918ba083412f81b90db2439c3e2879f058e4362236c77f0f7a0f1c0358111021a21221e3c111021e23a45ea8bcc85230cfc125c073093a029210cc77f0222043c99e8b8d010e2f720a3c01f021604340a380b283cb23a400a8b8e82af04344239367002a004c48c4147803e4a9424e8073067e0444085803d0076172c9b4855f0a9e4a9424e8073067e0444085803d074e103499a877f011a1574195831d26824cfc235824b0b7a2d3a039c073028e007c085810d02ae313492b8c3b16f602c413c815102ce30020abc073028e1dfc0eb832b02160c940878bb902ae0774106878882af01cc0a381f91801051e21b801f011a0cac085810d065e0c741488219078e15dc0a381570b8a02c40a4856b02624d2c0f2824e82af15dc197893e828f0cac1978147003e0234085810d063a0d5405980b116ca0ce40ab824b249e4cfa1e3c437227d08661488219086e1584197831d0aee0f1c2c591f30a3606bc47b429197f60a42206d34d003d0a4600f9257086e0234195832f063a092c0a38b6502ad0866088810b007a0e9c969837718f503661bb8b7c811f09e49a64073803e026c039808f080e2e2a047c0d9003e01cc503877f081a0864148808e881b007c503832b064a0cbc18e84071701023e00f8a0725a6023c0238111021e007c3db84d7080e007c5038b5104f2043408781110f4230fc8d687a702da005c646839d0f5d036600f8073140e1dfc92b821902f603642068291810e0a42206c0750efd05ee2038c5281b3084c00f8073140e0364969808f04321dfc2038221043a2dfc6498c2b008e15ec098813502f60c46043800882f701cc00f8a0705210366039801f140e05ea039c01f00e6042c06c810d13360a443bf817b0aee1f7410c8359230e49f4109813502623082039c0d9003e0444085810d00e6266c01e83a7080e0ddc63a417b880e3192039c0d900e605ec148c407177905ee00f877f23ba13549a88bb908ba01245db8bc904f2476a039c0d9003e042c086817b00e6101c4cd8c6480e7007c3bf808d00e64d6c5cc840704422e7c5d3822388ba4772039c77f00e62d5c61c9187044219946254073a67a01cc13c822280e7007c088810b00e61354148831106ee054c01387ec85231dfc9b0829080e71dfc10c808700e60c442038c7486232e5c1bb4223803e012426a93428433101c5b0417b81b22d4c00f40d98a9e158409f817b0432318c63983d917360dd4111933d18762dec1c787c318de061406c85810e9215ac2fe8c4c844731cc00f877f24ae4d3462682790cf61d3c3608597184d08663bf813f0432007c188934d04f2495c1118c5123b6077c641936508ba19c2111c01f24ae1dfc1bb83a704462d648ed874f16d6308c5aa42238efe021c8c38213044610345cc8c2511a2117462f440d8efe08743198b9508ba2342188c01f269a09e492b877f176e1d3c5d8899303c10866088832b064a0cbc18e933d04322ecc5a6840d16e20c4440c81671759103609f8219267a2dc45dd801f268e17f49aa8bc3081a1604881440d971a0cbc18e81af2591086699e8219173a30f45be810f02222d743bf9361008e1e9c159c16718090a46088810d021e21c43db88a500222df210cc77f027e0c9418e821900920ad40a2931d0bfa117420c879d26be2d5c5a38b6b06ea0e3c9158b6926ba2d5210cc77f267a04fc10c8087230e084c09f933d065e0c741bb83a7044606bc1488111021a043c43787b5114623440088b6e852315dc2a78561065e0c7422e86d122aa4be2111c08d06560cbc28d8149257d0866197831d16920dd41bb83a7168e15dc964838f035e2da428d85811745) (ReplayFast.packedGroup 6 0x9c185820084ab04b412a81eb0569095633081e904aa2bbc57c8b0314ea2bec556814d18ba264e1b68d9484ab095451689e7142a27cc62e81d9029a364212ac30f04aa2c4c5458ab503b205340898f6a84ab095462e892b023e362c6ba899303b2044c53e492b94ae24ac55b811300ba1c124c9cd8f1aea0db40898a948cc3280456c8aeb158a2a9c5708c5d023e0db46c7460f8cc2199c33185510c1e15ac2ce85e9064616244c94661865217a42ce85a10ad6183c94b866109260cf24ccc6d505d6483496e499785d60bbc55f4995820e184a4c9c6bb0d7a183c900459f8a12167c35e49918d0a4a724c6c2db0a1523a635088e8931340442b78f7292fb17f411e894303d525e61cb812892eb124c29091f103d5256612486508c4b1ad430e92b50c491a3e2f685830d1d21362fa884c928b4bb44a1c8f923fd043e1dc810e924319b415e83bd23e523e61318133256e0be247bc45f0046493a477c417082a23ae22b842b0251172e2f786850b9523a6310922f193523962b4862091b3159c31048d187d60fe401e42d5885e17bc8b4833c81a344f455582d501a122ee0828103264d1946040922f0ca10cb619681ec915b34042b68d029103148c26f487f87ea16b222acabb00f6115404c487ba2da26b455d48778ab2448201cc52910ee1374166803909fa0e0a43bc52923d921c6023802c901717ec405486f81a610dc041484d8af63072424c41306ae4bd429284fb255204a2423c5690af617061ab85c10ca920de12b806d0121027e04f80c88dbb161c90f46d387c61b7232dc0570592196c36980c8904714941f4812890370e24379481980fe034c053446588ca0f141a847898aea1e22405c2ad095f07b425781ee8a5f17d420a8413097e113c094433389a60e5c1cd842702521fd4297853306651fd605c80b305aa142a257c265095e499492d81ae8fb31f6409147f18afe04c2303c6c90b12181c94785e507e51fb61ce92a48ea31d443cc47eba3da020a323c03b0c8e010a17dc0b305f602da3f3c16325cd1f968f584d5240e0ac423980b68fc30ac497d47dd89ae273436489a88fb3009c00647c789a2105219ac145066a4c723e1c23d24fd1ef60f692e9035d15062fd9147065e1b9a29ec5410a7a4b0a16bc2d724051ede0e8826702211ebe02c84f3244e032238dc5130daa0414161871a8f3b074418092348f131b242c485d0857f1b5415f871b8ce6447a0c9d0e50e36064a3c1c42b067a10442a9855106961cda3bfc5a925e616b23bec56f1e611dee2b78f4a8eef04ec3adc21f02491cde1b4833c8e5f149c26c46ff87ca1214001825b00ae2c1237ad30f18fe05f2026c2cf00991b6608284f923f6150a354c47d224907160e981c481cf0ba407346a189ee226c02c8a6289ef017402b88a089db07b4126430f861e13b44b384e712d513b627484ef12e90c3e27984f709da2ca217dc2fb01fd0c2e187830b23f101ae1fa930080d31a84034889500de222a034c06900d6282a350c98d10ee01b44c443b78a2e0eda34ec2fd1e591a4e34e86931ff205bc6c9469d9f2635ec0b68f6c8d2705a40b38daa890f096c243437987d20de2341c05b0d051a3603580928d070f9412d875a85f30b4417c81108cfb068c2c681610af223c417b81ba8cdf109c09442ed930631fc26b82b105d9194e112844700e9191e1f790528c6716340af45dd81e603ac01c816124f20ada2e7c67b02a61b040c2915485eb1b5423d810705ea01ac39745cb8812188a2e2cf8302763f2a2b1c28d051234722b0c13b198d157e16182cb0592296a2aec1130e09156e2b8901c81f303e407e45579c9a07f47e0454f9c6607e479345158a2a07e40ff90428a2b3a4c0fd8e6a890f016c04a446d88da07e44d2446d9cda07ec74c442381960a540b681671f79014e18a870b019100de28783ff08ee108c3af4035839a05e2019c053006600d401b89908067265c0198a5288d715fc28d92f50a4a04a2011c07d01061254011440d81d601f2171c5290a5e0512067c50d05c6033a1e9c3d31a4e07fc66743d383f607e466b43c78be616244d54391842644a21a1c41311de105a19dc48908d1007e00f88f8866b007c43d432f803e22b2195c01f25010c9600f8692863f007c1e9431d803e1bd215ec01f25fd0ace00f83908533007c14c4291803e4baa0e1c01f0385092e00f924a8433007c93541e5803e1a720ddc01f0d4106be00f831e82f7007c8ac4157803e1cda0a3c01f0ca504fe00f85628253007c19a4111803e0af2087c3970705043600f877682170f248f94101a38e248431540e3a28e17ec1578213194103861209314814b1b541778b06811f03c48f4408d875e0d12044c0eb1576012603e802384d2026200fc01f011e008c1c480490aae15841d2808d004601240448389014a12741ba8c3d05660542046c77f003e495c2c3840d04f2023462891db0e9e077c6418c2905e24d92046c01f00e64dea024c01f021604348c98023073a007c503877f0112012404680e11856495c3a78c52811b0234125404980460e7400f8a070efe092c07192570b260124178810118a6476c6494101803e281c3bf936301d1012600f8a0702160434080936f00910406646856d191d038e011839d003e281c3bf824b0112042c08680b3093a2aa4070cc8d22c630fa06cc57d21b9))) (q (q (ReplayFast.packedGroup 6 0xce02580370b46168427180c70c4e1aec05f84e50aa2141428692350cd20c64129805300d2032c01988631136228c45088a50d420302019c10701222a7c48e8a65152e2a7453886d505de0b2435084810a26439489980c30f2e1e7c1ed881721c6436404f81b50065024623d80a114d2244452c80910d420292050c0a11236247c64d80c187fe0302050c47b05921a8406080a114de032454d40a181420ffc53940a188f601b441b87af0dee026c88e82b701222a840508a7e819727544f389d713c623ec44289e109ee11dc064c091014b1c0441b4069806e16842d180bf0d7613942a885050a1a014c12983190a8e189c0528069140223f44ff89f513fa488c44486d50596005c28c847700da0322034c06912162424483886107fe016c060ce431d1a07ec7344069858e165400b80c100ba033438187070e12447437d87410ec601a444588951132024617786c680d31204048806700d203fc62d8369143a20dc50140c1820a28f45048a3b1482224c28982ef00da11ec36a80570a7a44ca052c0370b42168c05f86bb09ca1414286805304a616540dc80a50daa032c16381130182041400b81730e321c54385872d019a0bbc02e80571179030608985510a8e1cdc0868c5b0c7e0304040801505f63c243ea40cb8c4e032c49d8939126e2194496851308ee0ffc177806d21ca1d4422440cb8daa094c18c8627020a0b2c00b80d70196033404d82b7132e05c486c80590f3e2b8c28990e482e322dc05088ae81af1b5412983190e121c2c38b831502e2265c0a582d6814b02945758ae515d224f445c8ac508ee0ffc28782cb002e01640368bbf019314f43ca40a58372044c052898712ee25fc43a83ff00b6390a052c2c7002e05cc38c870b019a017402b88d680a7014c5978a2d12da2b645458b311656044c06b405384a602941c280528183044c6c040a594be245c5428a8909ee2a1c1ff8e8a80a703040648053126625a44368941058e2652029c1050596014c56a8ac115a622cc052847700b21bec41b40538596041436a811303262bd45938b2d05de017488d8052832704143098af715e6035e02e83ff1c85032651489f9140a240c16381050c25030618981b9145227e45028a2b144e240c447806d00ba11dc1ff87af1cfe12e4747404b86460ca406040138026035c01bc5e906461ae2009c0c70c1e189c300865d0c2a0c043ce856b063606c419181cd038e074c2ce859f08424a742d890f3242e16cc01b86d50026012c5288a5f122e277454182f3020a0b2412c912c80971b5418786270326144c02582b9056a026c0eb81eb0c82032449389670f9a25944b482f30212080a064c1050596081406487f9144e004410042058daa2a8c56a8ad310522b44179820388ee0f7c89940c98596041436a82590226080c390871d0e161cb406482f300ba2aca025c04b0409064e187896b15ae28ac594885d1095012e0c9804a840b2b1c5068b0f1292217441d41938daa0bac33990e70f2e447487187290582240c0c98932809728944b28ad1161a0964175871a80270c3c31382550026012c172836d040a20f45648b151296089c507420586da144c36a82eb0ce643943cb911d21c61ca41608205032624d2160c2c10142108a172c30b002e00543e487c50f7e19cc0898fa480970b9402582eb05e62aba025c6d521ce1e5c02590e312a22b2c58b884100ba453a172c85312de2b7c5198b33044f00542ae404b8f361ba488e83db044e064c4858801009627c2113c3db127620c4552804b802e009c025419382264b745b98bf880271b543138013123e29f453389e515220414175851d23ea4b72009c6270a26004c320819305ca089a0c9c80d14ee29ac4ec8a4d004e0bbc08f8192844f144c175867321ca1e5c3cc87570e4a12f41b68a6113be294c5368259023e076411340138a261b5400982eb0ce60b9487287970eae12f425d836d151e0ffc546401394f6203452d891314f211dc1f1855f002601743ca42e58a2619cc050891111f61f04084899884ab0c3c31382b9056a026c0eb931d03d6190412a82e5061a144c330891b123a24641ff836d1b65198636a81050cc2292c5308a6514c60bcc1ed84772265198616480cb04021c0c52a911d05e64392186c91f1532299c164820085cb0c34172836d194d0c3648c80131025095612a8017002a1f443e987d50f8a1efc3e783ff02260db47cd42558daa0c2c6c08255061a24ec5718ae71062041416584770a321b4a186c6d50a260db449a8add15b620ac08282cb08ee1b4a12ac2c7022608141008a3d06da28ba102c90b06da2412100c05d01961c0c383911d0e3e0814186825921ca439c28c8a30806f0c3c12a86410822198410080368cc328b44b6884f15b100de62e8661006e29a2330c923061619841b6898716721574523430b86163652491cacd15d62a9c570814d1325080618782b9056a026c0eb820114d22b645758ae515d220cc49e8ae108ee0ffc287810905960db463b86d284030c3c1008a2d12da213e4278a8b1656217612c811300ba1c160088704840331744c48037040227cc12c892a806f20744918aa1153e2a6c54a810907c601741ff836d18ee00da100c20106160db4330c973166a28e42aec05d04b21572185cdb702d235f2100c2c7166e261c59c8a4710ba0f6c02e82590226) (ReplayFast.packedGroup 6 0x4ca40d8825100ce004c029810901ae24144808907121205c448640d7812618f4167804d0f0a1e34393860301ae181402c889681af28444f782e70525024e51f8a45146e292427980c480a71efc3d287fd1006016406b40138066004c083805301261b6c08287cf0f961f6c3e887d30a2e0742082c05910aa214442c88430a2e0412049c7d700b2215a029c25f0002024c37b86f90dfa1c9c24185d70c06181402983e506c2074c4b8834112f5074e2a180591675014e5858ab103a62582009c2010026014c00288cd1192232c46284f1018b145c06242018f6a1e843d887ad01fe1ee2009c20111b6237443988d511a6232c36b84f10a86145c241801284030f9c2ed876f0eea1c9c39e8363118222a443581d385ce0b0c14941c7837217b42e39200837317b48ab86ad0c3a09c40678583036a2f6c33385510a921a4434781c703720c6c0ba82d3249e2f8426d41d187ba06ca0e3c6ad0b0617b43489157019e0b6430e8271055e08320e0c691054e08320dad1570bda1ab430e80cf05b209c40da81110d9606e6067915705b217b4356861d04e204442c18691055205e20dac0cf03821e22019ccd5006639120d9c47702ff1b5c278817e83271b5c1f084f502ff1d7424186a28027042423c801282e70c1c0d741718dae13c4351851707ba47ea0a0c4fd0a4604a2037c76b0f621e8c01487a880db05fc433806f00da217a06bc4f1084a251c35140cf8b0617b42b585830d5a17b406b80cf0d21035e8ab82d10bda1ab430e85830b5609c40a082a701ad05068ab85ed0d5a18741688271041904161ee86d881ff145c1ee86d70db1035e2f18110819f160c35680cd8b6a16aa065c8ef0193132c09440c38482118406140c7a4aa08fc2be894281874bb42fe924f0a421b92060c52308e2154426f40ad855647dc3de815e814b09042fb857b108e15aa050c1cf0075027e104820b0221025626a91eb222e0abc2c491d0812317d420b406b834e0574035803e80d315fc0974057807a0c1401f404f8bea036a019c13b1ca5005675b8eab03fa389a009c3e50eb900460098575018e032407f8015019215d406380c104ee159c2b281b106460ca40e681c703a648ec33386630a9211d401985b5009e4cc4300801100d2015c44188b080af096402b889d0f5a21ac089805d09e61c1202bc2590002016c4228821101e1b5417982c702264462008c60100221eb44138057101d00460488095159e22c4498825f059600443b940958226332c04a895d00b621aa04ac05d1069024644e8a5d1502293c47489150daa0bcc16480c2809f15d419486670a92198c30084750aa2032413b80c1039a48ec0e38015018e013c0028091012a035c2b3856519aa23a40898d0102ba32e40b68cf4812b0c8c9984091802a15d413b80c1018e0324194923b03a6199c2a8854908ea198c300804f000a0c6c0e383230ace159419e85a10d7a0e942db857913060e1c01f899101f213b403e879119c615bc66e404f8b6a07340e98033038e0c8c0d88565009e097c00380a100ae20cc416881f105e1464179809100b24cc43e240918daa025404886f71052447404f40a1902a20244038817103a016c24386d50a320bcc37b911d0122204404fc5a101421af2048c3e109de1aa202bc25f058e044c04888252436015c3e880cf02ba33d40a6883f0d3a02b442d87e905ea2152048c05b040e121a027c1d3038e073419181b10f6a1eac3d387a904b20b1c2da85e30f761af428c82f30cd6013a019c109020e1eac3d38113180d005606480a50aea031c06082770122041419481d32476199c2a880150212041c3d2401583a6071c0e68329064606c418d80cb002a00cc06689e3112a27fc04f87fe80670c6c0d88323065207340e381d3002a05044f18895145227fc12d850b006505060e981c7039a0c8c0d880cd8bc61af42da85b70aee19ac066814113d227ec50081710fe505063358173019a032c0a089e713a61fbc17980030d8a1c042434173819a224444c88870f4a05c61ee802705e60edc37186c482830b1c065825b00b6050451c88050682000c3418d2f02de33e20a0c0cd0cd6013c17987e313da0d04668404f8daa447a00ac0cb112627bc4fe89e11476096c1638015144e168435e85b50b6e19ac52080cd0daa470200ac7fd00060f944fe825b13c2005437f804f120e1bbc06786fb01261a34033806d131628240568c54820b15d406380c901ff17a406bc5a10679033628b85191471032e23e84851125032624b857706d102960e88579014902462ba80c104ee22344fb810704b6024450b85a107e64a340d88323039a27ac2da85b713b6288c50c82c70daa0bcc395911d0a121af428e80a18cd61b12048c57504ee22340638a1b0902041c06084ef014217a42db85a30b6a16e404840c78c2a1d32060c2710c2e198a052c275028102464ed8a19144627ac4fb888d0a3a0f6c36a82f30366096c04840a183620ca40e681c703a6074491d86670dc227ac4ed8a1d08ea126c4fb87f7111a096c163810907c602842da8a2281431b5417985190e69027e00a868281230b1c39a406980a61ecc4214053800a0004463404b8276345201bc167231d00ce44a8a1d0ffe4c6448440138026199430740138c1e004c2b485eb0bee17d431c86370c7600dc2d08033064219a424984970679)) (q (ReplayFast.packedGroup 6 0x68c2bc831300d206540dc41e980f64a2c04040d9847e17dc2be87f10d7e03640a48321256e09d429681e887470e8c19e4387a2220e1a161c5f7058514be1d388ec88cf027c99040a588ce02921d2c19702c10ace15982a3074914b632686890b1a4cba1f4c45d08ae1134217849b07d204a2294c5ef1092437a293c5fd0a43117c42490b089ff10bc14386710c46148c2e584ff09bd04862fa8120898313042164519886e19c2286c37722a6101a285c4190805142614581de80eb148c03a45058276336a281c56f1a5d03e625984b91e4501f607c807c873f14c41cf44818af21202278c76d11f2443a04bd05b012d13b635b878708564c7225fc64b137219521e8c45f00910ee604c809704d2435a1c1c3d1227d0d961b283b907050ef62fa852f098e1052177c3bb05dd0d9e1f0865885f710bc3388157067902fe2c28be10c3602fc2d642e1877a0bea05fc2e1017d043e1b3810e87070e0c2b283528923116c07a8022854b17f415244838922122c9274449a60a14ec29283bb0579105e25f878307010b262c58383070a0eec16443c5843e44a21bfc0230a6614a42244367884e0d9c19e410f882e043c1bf82c9078a120a20bc4870ad2104c4e8836509e2105a1f8c4ed254d01260248082819313dc1f8833706ce03242084501939e02da27ccd37010e3a02138c56709ca199c1908271253113962b388d909ca187227bc4fd0a06104227ac1cf07ea0152279c5fd095d13c621382c889db159491e44e585ba1af2271c21902ba49e418d8182890f138c22b844d090e0ee41a588eb0679138e22b844d090e0dfc2b2869508ae113424382c907010dfe08782c906fd05be0b78dbf02ce3ea20b7c16d02de35fa25ec0d30081126e2f78be909fe0a1a1f4c365067a0fa434a44538b1e043c90983c9254e1a9429184d708a6124a24ac17d261e377a249c05700aa479418d91d8890f0e6c4bc417f88e605fa242c5a90b6e15aa241c78302510fae19e83eb070512062f7920088f7479c8b64465a54e13f49094453879211941cb835108a604a223ac42f000111ae2fc842b09821052225c5f9025205ec22d8416889342c422f856706ad0a962bf8413054a105a090c57d024211741528412873f1914949416f82de05a46cb42c9898e0b221ccc39f073204a2211c16d02ce3ee2210c5750611103e17f82f706360c5c9728158838708f40e143fb9b3a36140b48dcc87e7125404043e78ade422a17cd2a501be0f3c27e916d008603d426e41af843e378a0d2c5fd24fe4df40f74197832e06940d782f902bd0f8e17189b687bf14c436843cb83da07bc9898265077f0c5c10843b7898e12fc337924e874b0a5c36e8110870f027c18043798bf6162434b43618a7e0b74795435f855e445c4e684d706ab263405b4315a18e155461843138a5a4a541ab430f875e434a186c43f0e450a16142828685830b040f5430b85c2169c987426f84de0262183cdf905163802182ce2320de0ebc843426784ce09b497642e786360b9a014c077069200a40934303871e02f44d843019e564904115811085fb0c2405880b90a021cba17dc3cd02510bd6214844f081d0bce1b3844d06a90bbe1e5812885cf073c4d742e584e64ae216bc2d3207e12e481542d3896a12dc81a424f8266254c49f831b049d0b461c786f2859f12d44dd42cb962244a2164c4bf02510b1e2bb874485871da411f82c191f207ba15ac58102520e842f085a8854b13ec954846a852717cc3ee4257a64a000204ec257013901ae2c6806a84ef15d4303408f8a96023a12fc067263d096e3c0867c84b30a9497842558af21a7a129c5f90f8d089e27e8378841b15dc1df4195832a3c4a103c3d523a9081627e8822840713fc43e42018af21c420f1c5df0b99074e14481da83a308f40404007800e0d1a03ac48d0251001e03a8007024907362b68fa0838f0e3c90241c189de15141af41b98292050c133927e836b0fd41d241b38512054a0d8c3ed0bb105fe8b885ae82e70fec43f417189160fe409441478ae23fea026c03d07ae0132062c0c5204e45347be41078ae2428a082c5711a9103fe1e7898281af3bb410f8ecc819f1c3496e40c5818a07e40fd8e78818b2d0471f40939ed601be2b78fec80db05ec8cf405983f20772029c44b0e6501361e181288003033c8ab82d90bda1ab430e82710002073408885830d9e0702009ce290ac2389a002c6970a4e1a42000c6ad22ae033c16c85ed0c3a09c410681c722ae17b4356861d04e2033c0dc8173036a199c23a854925122f6c13b85830b520b642ca86010cd615ac29a801305fa078c15782ad028e3cdc994857900a600cc002800110d61f2c4b0895b12be258c4ae810707ce145c0d9400580fe0014003804d00da3382026c007197e02f467540058082080403780051985004e35685830b52033c8ab85ed0ad618740da8bdb038e09c40dc866708ea15242a8928904ee180434b8be10025000602c86d7009a000408287ac80b3233402c8b2480031e2c3c686fb0c0618144658b2300021d9a029c05301261fdc5108a1d143e286427c80c48127035c04983e50dae013436c878d0c06181452185171469035e3ff87fb01fe200a029c90512021efc4838909121a145c1ee810902fd004e29a924f03ae05cc16c85950cd6136c04d914718fe0c0c0a381110af2) (ReplayFast.packedGroup 6 0x1a0c32e864c8d07094c341465d835e1972341d1ab0cbb04343328f968c9b04347b64639874e061493045c584a63e9c2e285c78b1e0c34129864c8b8b17140f282531f2117162e282531f4d17162e282531f0517162e285c704a618e43328dec8b8f19742e3464d8cca3ed231cc58f0619171e40585c68b8b094c2e2880b021a3df22e2c11d04a618e47b58de9266e171467b463984a637ac32e85c784a63dca07ec31901f912161d390d284ef15bc6e2425384ee094c2b8856f1b8e18e46e24277863a121413b880b206e15c4745908d03f2431420c800107cd121613b84851016163c186864d244a378c3918213086e18f4334866f017a171a33ec56f2081171e0fc90c500be0ffc042881880ff034c03f4277863a171c6de85c704a6121413b863d873a186c8f9849d074e2d1213bc58f061a09dc6e445c784a6171c18e863d063a15bc2b890090c72402a339c6651d29171e2c7848504a60c3433985c70cf909de95283cf04ed171e0b385c68cfb047401984651d2919ce2b78571202218e480946618ade397231ec1671d16171e31e90b484a71214129880b0b8d188e26882868b8f163c311831d0b8e15c40de908c8c47163c3308723086e378c1098571061a16f4311466f8ade3bc2334c56f1d21188e851856f0c46427a331c56f213d19862c7830d0c9b199482244538ade42a2129c2530c9a37dc2c78dff08a61b7c0de8e1a84a719346ae84850b1e198470884d104a60a1c6ed84191346386a330c30d26e2387232ec5fb062919562b88dc68c9b0454242864d0ca919662b890128cab0c74803464d8cca163c18690148bb715c480545c78b8e40da232c5750bb5114e6ff91ab1c3907962c79213099a11941e492a708a607941a84485821a1212325c56f1c3119160c68aec890b185c24287450c7f15c4833463d87124a9231dc5710ade41b2242c617090a15c48338623873a112400044858ace163c2ba91f3073a186c2db84850b5a1a1435886ad02f20ca410892430c46409231cc921000104568c78115266d188e7fb91ab20d1185e2b7906482c7058c88645e98ae242322e3c1af211d16be2b8903a8a6315bc81c44598ae241821b4c0d903760b9c22c8f0b1e12432c1b4450b834e4a1a22cc5771e5d0f7e0fc91ce874b06ec79d43698aea3c42197c5791e310b9e0dd82e71e4a3c3406c85670b3e175c12b8279259638c2191c5791e290b9e17381bb01b23ce478685671e763cbc19785751e8e10fc298859f0a160002173c57701b106ee06c82e70af606ec78683690b3d0b9e0dd82e6845315e42bb8f1683773c342cf84750bad03e615983a5094d036606c80f91e1a175c897859e82b3068412740f9864603e406c85af1e7206ec7a381591bce3cbc1878f3a837703e406c823f0b5d05660dd81590bae08a2096c14902590c8e07c82e78b4217a213ac1a3040224fc93a819507be1862121c2f303c60f42114c5df045108fe13a88f082b34c2c0d0893f06360c8c17381c90f860adc0ac42299e223c1c6f2830f1e1508669859183160206841188243043103e678680d90b222e1c2cf40d98b5e171c78e861701b23ce42e38f0d045211642d7862307fa3a8c11f8f291e4203e4554423f847e17dc79c920125061df47a48cb7075e379a311cf2508b216bc0638f3a81b33c742e384590b5e036430bc6071e91036606c8f248b8f1164786856f0be643fc7a1454f83f6153a114c4590b5e08a40c28f1d0cca171c3a48f488b8f0b0c792459d887e1dc222cc5af0b3a116478e8f490c0e3c9229fc38908320cf222cc59d08b214fc2e3863b0b3e0ff478385cb9e12432a2e3c59d0a7e11642d78f390be215ac0e185c71e6a3d542d98ea68b8f17c42d7856b03863ce430b85c70be215bc90085cb1e61171e90085c68a7f17a422c859d0b5e17c429f8f0b0ade480479e453f885e14fa22ccf390b3a16bc22c86230c7118ee7a885711e2118e67aa8f410c6f12cc297462392fa0a944a28ea71c6a10dc109918719dd11662f4859d08b23ce42d785f12206070c7a488df1d45185e1fe8f0925b63a822cecf390c2e167478846178a621d142f446158bf214820ddc58703422c0493c840f037514be1bb852f080d184e6228bc52291183e2fd90fe8c0f0a2c8948bd702a518161a491a506ed13c62fd823d09e114fe4be853e8c07494c0d0894f261516be2d78f1a865f0cbc31745af8b5e17a22edc6c90b1204940918213030a16f44d685d88b5f16bc2f586030bb6050c30391fd0c09181e1fe8f390c0e0b3415d8f0d19d63d2478e8f25027612cc1458a128c0f17ac87f86058bae3c32301c5af1e1a15bc06e8f428bb73cec2ed85e98b3e3c322edc5af08b2176c1b442f58bea15442a484df05e9176e2d78f0d0bea43fc2ebc56f1e85116679d8f0d07d2167a1b4c2870ce20b5422c844f06d217362a984de8b9716cc7a745c78ade3a922d9c4b3155116c62b88f1e8a6b14d431745af9e363d1c78685af19d604ec3ad8f248b5f3c342cf856f0a863d0a16ac42f05aa19c419e85232635169e2b78f4e8b4310bc3388287093622022cfc5711e8916762ce87450ae23d422cec56f1e9915862b8877a8abf15c479f43e987d219c22aec11703b915162f891fc8a8717c4900453fa63a0304927453d83e21d9229ac5fb065f0ab419781ec8a633c740b58f4284eb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8e2b78ec4852b02ec10e91cb133509be89e850701a1046609d811883b348fc08b8c8a82334dcc0928295023207640a8407b8bda03ac0928213157601ec917848f013209bc190861f0c424acc94286852279064609d8167026e06440a842db824a084c43d42a981d611ea14ac11b029a077a148c4cf01e202ca0c8c1d9024904de0b381dd1612047c08d4127855e445c07592b305b64502072c5711b59020e2f683fd00021ab412b841904f20aa420080ab052210dc0699273010500a62b78d508023150400886bb0b31004608a86450a8203fc00882e70052039437d88ab086e4774332812681cb41d43f28ffc805319142a080ff00220b9c014813703220ebc04688ab08f210ec07281f58cca4052072cc7f030a03920c8c0ff00220b9c2a08645026e19948404127a01a1bbc6a140e5a6e6049c018802f043603941f28362826f10fc10f866b0eb6049c8e790d10c6a04dc0c2819103ea1b5463f829518821be2322c5410dc6191436c46b78d12422a322c1d7006e48e43228dc90d121ada36cd2390db11b8e2a080ff00220b9c37d86fd0b220ac463f85710dde34b437f85f30dc51bfe85192e10cc51bf600880ff05ce1bec7fb90150d12262237dc66b043e473c3ad90d1024e07d409b8185032231fc14a8c4118861be639392dc8def0d64046469981a649b22e4c5c90d3100a610e80288ddf04ec4c28c7e8dcb4ac405c45b58b1215d43648abd078d15062da85410cf91b8609d8d248a83192c07f801105ce451c1098c3101fe00441738541131116d63728dff0dca1b8407f801105ce1bbc81b84d50bf21a4c16386ad24021a3c81285b523120e245c146ef8d9e1b843729045061e4094374c2c70d251b9637080ff00220b9c04a86e51c2203fc00882e7222e451c13282af0bf6160c37486c90d221ab435882108dd31b8437280ff00220b9c1578e1d2322381c21f85711c360c9c97746e581fe00441739147042602542a086e51862401a372c0ff00220b9c8a38213055e1504372802918623b0c070830f20291b9600880ff05ce15042fd831516da3fda371c57b0ad51b8607f902d01fe00441738541228e084c7058c311ff91b7e2b7857120910de62b785712031025626a8095222e451c157837904ca084435883608053110401445998cca3872129d05d232240da008c01104a615c42b78e1b08ea38621f6cecf195241121ecc0230825094e1f6801104a60f642cc46dd9cf239ec29b8e768b3316642fc858921f21b66332906884a70fb400883d900221b6412986db8da64092129c13b0bf2464418a812504a63fda36cc0110c5e347c369c577235118be8c88d2c87db03fc31786d307d918be07f8d3702764cdc09282130c5e40b236bd19120a906c62c486c90aea06c43c446bb843e15743ad469f83f2322a2ccc1d7043e15bc0ee81f90a2a39d41638e90895b07e472d43ed9d020f7c84043d9875e1812185c5711dd509de3328d1a84c303fc7fe40a38ae23b8a008c4ad1c22098413b80ff095a41d41d7833f1156028c21b90070b2215d436485bd0b32084c09381850f1217641f6801107b214944344261895a423c1f3869f061617b410f82608d3f12b407f809b0616434410f827904ae0986130908c861712b434f9036814706341bb830b0146054a34fc4ad0bf60c542e2c535200d12b62e280ff1c161a7c32543b5895a12841ee847d0769171613b80ff0d761afc07f85c50da71e4c367c5f30aea43fa2e2c66b205a420463c85c48d9715bc81746c7842621ba2e2c43f219612b42e246c58ae2400235dc09b0bf61aec15685710ade1afc83f825720f91afe25a89b48d7717ec18a8ffd11560c3c21b8441202a3b0c12085bc8d7315bc2b890928d5315bc2b88e2088b3087c4e190d084ef09dc22c83e68cbb15bc706427788b203fc32e919104ee1aa416886b78aee45e4820909d0e62199484f46a98aee1a868bc86828cbb185c22cc65d1c22197422c86a10d1240dc352c6a30eb6423a351c13b1a7d1a866de85e90bf61a2400086ad1d1610644ba92210c3d116607f8da70d42408c22c80010832322473946a188b217ec6d3809b04ae0ab401b8ff48d3f171c346c5711c3500d604d881b0069197607f865d0d121a348c885c70d2615c485187771a911a4e2b890428d1b0b1c34146898be62eaa341c57120fd18be3178ffc8cbb41542e3863e8baf17b412b45c78002106457845c5843e1d6c86891cf0c6a04dc4cc41ff83fe23fa01ac5fb04ae1d143569113055a0a6c01a8b8284a7084c317424b8cca392a07fc31d049603fc7d3424b81fe094c26b8983139a092c30d83e684a703fc12981e5863a3cea07fc1e501fe17120f2c1e51bd617144c183a709ae175c2e3436386c61ce438745c783ca171c2e2c5c503ca3c322ebc18d02a649bc18545c785da3dca0f2c5c70042175c4c189cd09ae0e6c0f280d1074e0d24220899e83cb175c2e389cd073a079430b45d78b8e17141e791f30bad171e32e85c7139a0e7413b465d8b8e0bb44e6839d0cba00dc325465d939a0e744c445c78b8e171431e85d68b8f17142e389cd073a0bb432e810d0d26364c8c78d588cbb0bb40868ff7006e381a2e3c10d1e5d0c2e0c6803085db273463f920706160bb2035c3cf00d64a92148c29f02220a4436e45c587fa171c2e2464d861a3ed22e2c5c504a6) (ReplayFast.packedGroup 6 0x94a1b1c57f07d20d8c1c6c6931f050d8e2bf83e9024208821aac68d1bd508861aa8eb31f6a3ecc722822116350d5628a847b03ba088408342db9ec215dc1f4815c85a305747b041f5827e17f40fa8fc5059715dc87a429584220b6431940ad88fe02b417f91f684af17f429083e9077e4c4a0fac5fd0afe25f41528945086e1134109825704aa07d478e42578afe43d212acdf721923b0a129c6591ee504fe09f82531ec217f42bb9201117d094e1b58253037615fc4a28213054a10dc4be825704aa0a461d3917e84af3bdc8648e1e84ab15fc4a2825504a60dac0dd8213054a10dc4be893f030a32740ed4253854a11342fe81f5841a032a0edcef71a9a461c74b40cb8196130c477413f86d604fc22f81db0a360e9c0fa81bb22fe3edc22f857f0a520322111c185059507d622f851b09d615fc1b580a6819315c485240a788be0bcc06483d10a66029a0edc13f08be3d84338815d8ae23f7209fc07b027e3d842bf86071f6d04fe03d813f024215fc1f4847b0c0e429c3a590a4827f01ec75f8fe1051644a4110815121863f7c0b48fdd0a6e3f6a089c4c30859029e09f84c30f0501ee7c1857707d21a4a008c57707aa081c0d39309007e05741fb9300800f0f0434a4005800e0014008807b239e07d496f92fa80f707e472d859108b219ca003c00701fe01ec83a800500223a0405384d523d61a7c1378ede814f001407f932305cd01ee07f800500f64c8c17380070022029c14f800500f6001c35d908f0d461192053c33f0d76029c26a91dd23d6122420c81131c563a5439f85890aea21a43088e92822707e403280bb0522199423840a79dce3a2c847821d227607e40c281db04f216d203dc07b000a001c00880ff014e0b9c14f905d1d1607e48e7908f0ade1ada053d1ab0ef207e473a8b1f1d2901ee002807b01fe029c173822319aa47ac20c91dd086e07e48e78065052a044a111c13b0eb648fc089ced904463bd2053c28902a21de40fc8113247e38aa03dc005000e3b9c34f8e8a800b0014129825700ce349409d846507d9001612980a7000e36f4003807b02ce16242fd857107ce054484686ad000209e4219800508620ad214fc4d504de47aa12bc29f04ae15bc2b8904108ea410a14fc25304ae029e008809501fe0b9c14f82d1014e15bc6e284750ca9029e16d8167017a181458483a7030a42d400c836d008a12f405342db85b615c474942db88ea19a2168c56f20fa15c423a907e853f14d42b8898908ea404a12bc257000e40da12bc0071dce001c6de8007002214d480385fb01fe059c2b883e7211a049c12b827902a1094e12986db2322185c23a863e84a7001c12940a591a20aa203dc5c5000f001c052813b00f607e414f407b80f616441b18006853f0044003807b05a215bc2b880ff1d263a4414f800108322bc417382b118fe4acc0c2913b1c55029616d82d1002201ec07f85710ade35246a3829f0002106457892a105ce029467042db80f6164400385710ade0b6c09d835503f20d8e08d87e703bd0d5673a8e91058e3a4a16dcd2d1a920b1c6a342d180f6001c07f8d37027615c483f8125043e09f6908908080f7001c03d856f0d7604646a386cf1a9501ee168827d002203fc02585711312404c000841925422bc4761807b05cd0b4600380ff1ffa046469b427d800e09f40fc82d1026e1aec3328dc885a33fdc4c486890d76405213ecd651cb6064466a426182ce25320ffc41915e20b9a052c2b1256500d61549306800f001c29a803500ce349409d856f07da1b3c8204007800e3fac07f902d1b4600d40338167161205440c282790b6a1b841f64007806a03fc0ff8261014a1104479835904fa0b4417391470426001c65f42d188821bcc29f88f484fb02944798359088203fc13e82e70806445c1578aa9083212741aa833c814b17ec2b7808302ce054413c924303e2029408d42618dae15bc83e80dd210213e432941ff806a09846cc81ff1fee03fc16d84b505a2432c80880dd202907fe07f8d9903fe0b6e17391470426012c09241ff896a0b4496d90110d124052052c13b0c5d020e6d48b6d1b8900d60088083006a02940ff801101fe3fac7678da306c60b9c692813b1612061416d4363896a0b4486590410d9e41120ffc01101fe07fc1b1838d01fe1994283438d802203fc13e836385ce451c10981270fbe338213ec167096a1bcc1bb8b0907160e341d681870316054445d89bd04f209f421c924303e2046c09c813b16ce1cd20ffcec307ca432c0fa40a5806a03fc8168011004203fc76f80a5024e0b9a052cc7d18f21994840843f219647144ab83b5069100d601a8011010714d405280ff1d9e3494377856f0ae20b9c8209043096a020a052c0ff205900d607f81ff06c600d481690250d123b3c91483a71b462bf48204035806a1a24052866e806b03fc2008ed901fe22d407082e704f20ff407f8da922c641942b8803520cd100682a80a51dbd0d8e0ff83631fca1a24037436383fe3fdc34480a506c507fe07f81ff080240b4812904502d61ba482044019fd607fe20081ff232210ea283c57107fa37246e3816b006a371223dc5711de510ee76c801101fe049c2b882e707fa41a4833816b006a41920ffce5b1d86366407f8011024e0b9c0ff83fd01fe404c01a8988880303fc36b43e5893a12d417382af1555)) (q (ReplayFast.packedGroup 6 0x1419f8d4b0276328c65290a709661dc489c837706ea11dc28b83db09de48fc02942638d760642126d2df049906460c88fdf032206942bf850d096615bc08390a724ba427a0c8c1a5054a064413142db851645d2131cfe1039312cc2bb850c83230a940e481a506d60cfc17981f904c60b6c92f91b101ae142470f8ef701d6064418f8dca84c707e42bf81a507ee14340ee84b304263bdc3f8813304c605240c28dcb10f2011c069802a85b708fc16d42f3834a0a942bf850d09663a5a152c2a5058f442c16382d0854b0a940fc82ff0ae20bcc6e3833196122c640ee431f830a2c2217fc56f0ae215fc335826902b716440ad9106854b15c415242f38afe45e216dc9cb1bed0a962bf8e9324ba327c748816b1cb5072668581c9047e353468a828b02a2059c65f41c99a1615c42b7857f1a921d146a3415b8346491c49f81c9032a1a1c0ad42979b8e372c3a28dc484d3404c808925d202d095e8d38fa88453001c7d341a5800e3e9c0b98229034a001c35242298af6001c2b880f1225e42320d2c0071fae0c940b9c00702e63e9a0c8c64700d105ce0b981a5000e095c11481911b79095e0038fd6834b05cc2b881a5000e36f4846816724ba4244128c28b02a10936438869906ed08a60038d3e834b001c0784173800e401a0aac0eb0c8d03c61f38fa681af08a406c40cb88b23eb201ec007192e0d5c01e80f1260d01f60028fa680f74b7c2eb40559fb2035c75e4007800e117c03e8055079248f41f883510ace0cdc2094055800e117c33884eb0da6001c1b5805506fe001c02a80cb00f90156003845f00aa19c41c6405580f6047402a836b0da6001c426845f0ce2041c0dd821f04ae1aec0a0c557239d015603e8007109a117c075840d157609a4126831b05fe010c01d83c100a9032e07588f6804747bc0758022814f103455d8269081e093203dc00708be19c4168807d000e117c2bf851b05e60e9c18f84f7181a1e0a003c84d00f60b6c0658535069a13ac03d80cb0a6a0d34083807b019614d41a6825500f601f40658141014e14d41a683cb07c6001c2b281a50856109c19c831f06a2010c01e83bf030a05540b9862b0771069603d82db019601f40a080a70a6a493c98e8457069e137c2a98492800f01ec03e80cb0282029c2fe8535069a0f2c14b82a304a20ca41798007066223bc02a8457093a42f402b4141834a0a92065c1410aee032a17bc3f50679032e03d85fd00fa0bcc1f480070796032c477817b05ed050603d807d0bfa15fc15282f3000e115c06588ef077e050419e834b092513fe69e8ee5230e3a1a27cc20903d5069603e857f034206949858603127e14e40e492d089db06145e344eb8d063e7226acdc70ae2360225ec13f07db3ec42b68fb2877344047ed431388ea0b42090c3b903f20fb203dc07b02420954189807d18b610dc1ea821d227606148e580428627048418982d0873700147b943138afe01f41ea9283073646a40d6831322a9126e09f90fa890f0a3c232c4b9219911360c291b724fd088e0b88056812f17f404b410f8516088c0a9407d821a01f47ce810f0936213403e80050d060d361f4842f0ce20f942268457069a04a42328270876f001484142db85b6121c1db81448937043424d807d1f39126e24d810f890e043c1ce8671027d126e03e8fd500fa15fc1f48682866b134c19a445d9ede3e8c14591da885b07e4353425184a2153217bc18105ee094419082b8879717f41e5418183d60604108831905710fb60fe8f64877338e40fd8e54870716841c6432d9c9215b47234257851a078207ec587015901f6369884d00fa0dac07e8deb0ae2386c2fe85a1085e0fa43388113093504862bb83e8820f041c7da40fd80fa048407e85fd023a15dc5b68989065a431c13c81ef04ca095a07ec5fd0595029e2fe80ad0aca149c216407d8aee0fa42bb838d014e0dac03e858102420d5407e825588f63aca07ecc8b247e44ec08b818d04423dca053c25506d60fb403ec45f070642ec473845f05e6029c03e83b901fa02621f6c13f1d65095612a85f508ba15ac1f682130b810fb612a812107da04fc6f543ed8bea43cc618898884ab048412a83ec880304fc7da43ed87da0874112904487db262409f8f83227644a40c68dee84ab1634090813f1f0608863a7820f227504fe2b785712139048609f8221080217f48828221080204fc2bf82a50242305404a836b05ce17f41608213086e149c25e825509aa0fb40b58ef489ab05ac70e44bd8afe149c7a18e1907da3bc224dc44d069a09c4065846587420cf221dc58d01590dfe22f924f0bfa42c41bf91ee885b17f4155847f081e4c4a110c40102420882013cafd071e474c01391b884431004110857f07d108861c68401027e15fc30a8220882f0e9c2e74401827e3d842b88fdd08ea22fa1fbc1f90e8d0fb61528945086e084c86443eb8ad214b2175c5ef09fd07061f081c084870bac121416f829605ba1bfc45f06fd0f96217849a817f0e7405f40f98b0e03e21b0c36109d90e5e1cb83ea87a30fe432143bf884e23aa0d2c57f03490ed626987f486034444180439b8afe184a1b2c39b082d0d8e2c98334858715f416142db872e0d9215fd0310bd640ca0e0c47d0381090e28982be8207040c37841f58afa2562008c58d002104fe09f81f505b615fc1f483630486) (ReplayFast.packedGroup 6 0xb0c2be8299026606141848b0906150c260998185161236c214cc2c304260c2414c430b8c0e367a184c2c32252409214cc0592051073e7cc8f6d1efa0e4494140a1808a41740228ff7008a04bc7c881cf01424a0c11e811d01ae15c414c84f51ad645f42218dae853315e4838854303a715bc83740a1808a073c097811d01ae3e4405084f52646367a0e7d283025e01147c88155039e41542b89283046e08f42bc81ad12a632dc1d3856f008600fc18481c522aa119c83641cf847a084c73e90731dba478c69940a1a0d6011609780a1008a0b0c2be80d90532073c7b88e59201e10b47f441cf825e0a6405080450afa036416181cf2506084c0e9860709ea36820e9ce8f207e07e40e94299814204bc022857d01b20c2c19192f7053211048be89b320090c8e7bd92f70d863aa2185c04505860284097857d01b20c2c94192f704260c8c197932309ea26cc6b4432f896e13d45548d6c86470c8c99189b31dad0c8e81a80591d110c2e161857d01b23c2497b830b03b626cc3038eaa86173e944d98eba808b0114803811d025e02840228233039e41d4941830b09720a3c2bc8377074e43542e7816e8617084c1858eef047a4c8c81f4233865e03620e7cfaf04664a0a022c0a1025e047402281cf1ffa129480a41cf86460362022c12f0142073c2348579008a0362051c56f0d06150c83e4045a50608f48a481ad014612d409a89bd08820112051c579210612dc55480a288d315e406c9283042611a499184a509f3414427a8da488d34304223c2d3219640ca0e7c0a1025e3c242bc92830426073c11e83c99552432c75c41db95523aba0e7c0d92182432c7c440a183b6073c09792830426028497b9007053211041e484470ee2398a223c4410ee211048c38d1c8793395c8c38d10853315c42b78ec70a6e3b120edc1cf01420b0c97b81db05864a0c109856f053244a481c85710a6e40ea14cd0970ae214dc84c41dba506084c8a481ad053215e40ed86071d9d076e71680591dad02860e781550142103c2bc81db2506084c0d6908f00ef111c316919900ed0c2e84d8e8f236a35120edc56f0616150c77440a182aa073c097840f2506084c2bc81ad12a6452405081db0533110403b80d30c8d076e2079149026a4a0c10981ad03b612cc022c377080e0e9c1a0843f007e3394022800c83b7103c77f843f03b502860518441042613fc30280770532034c05040a38146150c2b78ee08093012423480d0839f4a0c0e78faf1ee208ce72182130af233f4119823d1d62461c1618447224508ce3038f80839f08cc941823d0af206b48a4893f039e0f2401f423382aa4bdc2bc81ad04660f261d383c882ab45242bc81ad02aa093a27ac16721a9119e14c8466825f15e41e781ad025e4a9226ec431067908ce0d482330266271c95544d98ae215bc77c412f807e13d409743cd89ba152c1e691e888d313e426c8549011101262a3855108d20122308c00709e5181622180770d324b6a2eeceaf1d723aa40b58eb48baf3e5c0b58f928b8b2e1c1c645c3821a3e722e0c98924ba094a2dacf8524ba0e322ccc1fd1f7d155e2b68f928aa7001c7c8454d8afa181a054c0bd008e433458e801a80bb0a3425b8629015201743534541851614fe7c991631af508b618c822c852b0aac37392e9052914ce0758532856f49e4079c0f3056d14b60e68f9e846b08d418fc593063d08d62c982e1046a14b2299c1a1185a494c32383ef025e15943214393872622aa0cfd14b24f2067a1c9c39306ed121622884848a5b0cfc21785ef050e19c41b290f7098e11c4123c48d09c908d621782870ce20d941cb84c708a204a20cfc2b706320c6c0a4819e845b0ca4116849282eb084c11a8247138a05d4088452b9f4a3ef457e8d888a533c242034527996e3f0a290cbfd23e503a621f80e88a3701f47af4515838e3ad2289c5510a921362283d16d192e023c8f2855309b2034227cc52309b2154423444f78a56023a279c1d7069909be13784148927027c95d44858252234419e846387ea081464b445f87122d0a048c4610121115e142838c88ab19c47d0442b8bea0ddc1c98348849315f42fa824908c21942214c8ab087e041a207c23d01d62aec97191e0881b3aec3168fc287e343b47d243e9872204ca1f1c41912ad0f2e65b8fb6879345cc75943c1873a170a128c16d04a10efe7c3856d1f090ef6269828687330e647dd43b987023dd21ccc56d1f7d0e062b68f7686ff16141a74181830247fa1b1c5fd06c501b6213806c86c710a4104865f0c410b261cc82c886a30e7498285b7017d0d3e1ce861b0cda13742a885530ea61cda1a6cf91066b3e747c1834d06690c9e19380de869b162c9b8864c869712148f943399c963f0c7888d87066e12dc86643379f860a3c788422f845e13e219acf831f4e3d8407f8fb70b160cd478683371bd6037c035849d1b023dcc14790cd1c890cde2c583351e1a17f47228d81062a3dcc279836304f24682199c5dd0c8600ea198c1bf048203ac98b8454854b0ccc152431f885e0e5c1de42e1a3e60e74217867122620cf2152c2e1070109a68ca8f62841b098c0d28325041a118c2bd850d096615c42b78268852f26748bc8e6284d309a415281f906620a5a152ce93057a0a9217fd20f24910bce259850c854b3a4c74b80011d21098e1318191034a))) (q (q (ReplayFast.packedGroup 6 0x408210bd0d3087e432c8e2821707660eac250835d0e7618c20f9c58f221240520f4c1e919ce33240fc857103be33b4145918119e107a60f491810ac6077c0fc81f319a6473466d41e987a607a40ef82891a2633349888d1883e707e41e98cd90b160bc20f4c1df051209dc2b141db8ade353a0e9c58d03464b7c0b041b9875e45fa0b6c30d1c3901be31e866280d304cc0f482e50132152424787ea80b301bc02c80691f323df40f08f6d021f0a2c0a981850af20fa2034c06f00d2001c0868f7f1f02016431b8f8a80d315fc08781a505e60164037857f021e06941b58def1b12341c1928f7b061605b4013850d064609e410c8191030a01a493f81590bc606e20c8c49d008e269c015836d01a6006c05ac0bb0169043e0378059021a3e94192810f1edd01be0379025032201bc02c81db0ade15c40e982431ff612047fc41d383a6120483841db80de076c73a419180b201bc0c881f284870a2c106d2a302a107ce83585790c0e3fda0f0c58d014106460ed819100de016483585710ade39c482e84b30ee244e41bb837508ee0e9c2778597084a1b0437586750cf61e3c16286aa83b74b2c13c924c83230644037805920d60b6c6d4419180de3fdc0adc58b014315e40d1924704b6254c271406f80de0284003810d206e18dc81640a180b2411c037c06f00b20434087820d210501be086856f0142083483e85871d0215fc96587e7054101660ad806f1efa16d40ad806f00b2052c7be810d0b2a19940ed415b82b601bc812415b82b64974037867c82b70e34037c15b00de3e420c4d1810c7d056e8c0815a82e7011c006415b80de18fa0a7c39d139901be037810d1bd6053c92e820d0cb9053e08e85710ade383c7108689032101be02c806f029605ca037c059021a01bc67f815b0a5e12740b68279078e15fc8bc814f020d05960fe841f1636450c4978063042610dc04280811d71053e0b6852f093e497c6058c071b02391413d828323620594109821724fe06140a74165808e09ec14181dd03e6053c0c28189029a01a41218019026a18d432d8008829f011c4d3814f0056059428f416d889a054a0adc5c300df08342bf86a080b3016481280590b8215fc2c885c480b3016403785c11ed901be0ad816d1f1e17e40378f950af248042ab416d82b638fc2bc81a322f231fc0628f95025e3c1a0adc57f02b5016602c85c11fed01660b6810d02da15fc2c88b8700b105b62c8863f0af22e1a097c41f124901be2c885f9050e19c4217847505e22fa43578685092a057a02cc20d0d05007600e804501ea016409785df0afa17d4900806e825f01642ef8f6a803b04bc02280f500b215f42fa81ad240219f46bc8f85071e05b400e8afc825f01640978f7f008a03d42be85f524021b2a02cc0f50cca03d40f080590a9a4a0c10985df008a15f42fa920103ba07e43304059808a03d40f09283042615f42fa92010ade016474d42199f7a181c7ba41e181ea4bdc8a481352506084c09785df0afa01142fa920103c20864138ce4d0c0e38ea10ccb1b0432181c67a8f770a32461a10ccd070a5649f41a0918683c33aa475d8eb504a2359a0cfc0071fed03d6022832101e9055600391dd23d60a7c24484f708e103d6138836b01ea01140aa838282b3160490085d1073e174a07ac4ad03c203d429981590aca452c13c853325963a548ed8e2a81eb0114138836b033e05643018219160203d429c856924ed12b625680451312120412944ad84e207841b5804502aa4c8c0dd4247848e15aa0f0c5df04e20dac0229283042605540dd8bd903c10a4625c829084e309c40978045090213aa234c28d1e3d0c862bc91a884e309c4097879284e304bc7ce42478bde10bc209842f07ca091c13842dd885e17bc143867106f62fa419e906305ba122c190866711c9076e7b581db1efd01164e585df008901ee31f8f90808b01ec867804488a7110477d40e3893a038a0d4c57108a501ee03d81a91f0201142bc91790b5d06a603d81a91ee215e402291790bb506a60d68045035204bc941821308d201120d4c5f30af2480427a409396be2d8c399407b80f6024c1c685790e8a0112049c07b025e01140d48093035a460436f84ac89eb162427a44ad8b1213d40edcf8502d63e220d4c57903b63dfa03dc045025e06a4173807b1f224c8c7fb41a9808a13fc03d812f008a06b42c484f50af212b40d491790c7512b60ed8f8c854307e48c580588353175c7b6407b825e06a41508525008a0b9c9918253008a0b9c99184ad00f51496150804509ff022c0aa42a1835204bc02281ad0b120a8427ac6c922c90a862bc815505ce4c8c8bc837883b715c42b79179210906a609784f5008a4a0c2c491490af206b427f85f303524bdc3c486c90f6e455435883a710d21a4424e82a105ce436c0ed44ff8af206b44a98589229205240aa85e305ce174c1d390db21a63e8a27ac4f5008a15e47ba856d22f23dda27ac12f008a06b42c491650d924a0c109846982aa4304173426189aa098412944678ae215847a8834b1e650e4621f84411add0a4614885ce865f15c483843238af20362185d25f1f490c260d28f80853310fc77e41a18a4a023a022c5df0089067e0d08565033d073e2b790a080e3021c03840a1841a3ff2022c9cb008a3fdc02280a10586073c161857d053239f43038e648533) (ReplayFast.packedGroup 6 0x36247d281e51f7902e6018801b016a02e40f983ec817307cc12d40b5864200c2049c0b51f4900c601880930172006c7d340b980b20ebc00d83ca8127006c7d38059006246041878665020d00c600d803101263e940f080b5821e3dba049c01b03c2024c7d7810f1ee1024e02c801b03c2162c049809d0172096c17880b5067102e62bc80b8817709447dd40b9821e36247e18fbd1c9a0bc48e98fc1030a457c58d409d8b160c32049c0590036162c1868f7905e2096c1dc403180b2006c8c080311f3639047d093110cca3e8a018c01b230207840188cfd1ee23eac6bf8e43131e3c2c4e6814f071205bc89b403180b2006c0f08589230200c46b08e3b012638bc0a7830d0526392a049c28922c6391c1a5824a8063460408e8031012602e4988841f16364b5c0fe9143125e084c0ef843708720a0c2de8165013902e62c48f0f029e0c341498fbe81273c0c7bb814f26220a4c7bc403180620a244c78d8522c63ee4332834b1f7d00c67bb81fd025d00be74385371d09006e00d8dff00b2006c017809300620a1481b853723020ebc13090d320a1024e017801b02d2024c1de902c812700bc00d8031012615f48a2902c812701640b4801b005e00c4049902d016b16042bc839d0cda186c8f984c507760af4094815b067a125c31280b5049e16fc3bf40b58af2080424c82310222066c2f1815881270424000808b20560f8c8194031803619f2017c38d003715bc00d802f02d200c421791eb09020a1c24e842f0bde388c6ee81f917a2074c18340318062006c0178059012602d4106828b1c3d02d62b780b50a6e38740f08df50b3a37f205ac1e11bf1024e8c0802e8063006c017816900620ef47054031803600bc02c80311c1615bc08480931c2e0a2c8ba8d5a8127024c2c2834b05e23872049ce23051645d46af401b805e01640498285003502ce1d78392803700bc049816900b2006c1de8671085e10dc8f5856f067e08341a4828b09020c1200dc02f012605a402c856f0bde0ef46da8287093a10bc8f58671086e02cc1a38bd106b209dc13c833d008e0e2400d80bb0162034c934802b030a15e409940b383c24012049c02f02d2016405980b9029a15bc1d7809b06e60ddc106808d115612742748279051611e41f0850f09761d643aa874101260e540b3804710e2006406980b4829b46041068279075e0ddc45583ff0966127474b81f90a0104262f6821681730164059802f02d202e410682790516424407892ef09ae41d205cc56f041a0a2c8c080b90c7a420a05cd087242e162c18690ac816715bc02c802f02d2078401883af0172344c72c80b31b2d02e61d788ab086e32dc8b990d3017240542f5808b03ea3b2205ccd171cba366c059c1f9049900c60f0900703c215bc02c802f01663ff42c0834b006102ce7ff92170b160c3480d403185e24052017c68d02d200bc02c80310ae23a4c1d781f906ee22ac24e843703be104413c84190a0100c60f18682805f00c4346402d805e00b40c786ec806315c4059805903c605a419f907f075e0dcc1bb8389093a15bc046820d11560d6423c82790516143c19e80b7017211cc8b8843501a621dc0168031021205340c98a92816715c40b4805903c6064413d82970ade09142c38683075e02341bb8359093a46241c4833d02fe02cc069887109a90a5e805900104c2407a122c245210a0984855427b9a7635046aa8261875e32da0c8c27b0322022c130900b20020c3c80e41918ade0de48428dcd18fe0ac41d78377030a064213dcd3b1a823464455921d087e354a130c1a318fd091683b8dc1212607961d78afc83c705a40f2831d04b615c40f1831d052e0de20f1c4d30a76078c1da41e583ca05a413084d70c361aa20f2c16903ca091412d86b8848b135c30d86b883cb091402c816903ca09ec12d8571052f15bc855828b25963a6213dc58f139a0c341c48bf50ae2135c30d82931b9d098612d86a8848b15c40b4824504b615bc84e424589ae186c176837883cb079426b861b03b5079612d81db8ae2076a0b4c1e51e4a07946ff826103ca01640b49181052d05a60b481f304c105a602c8261048a079414f918105ae26d48159035088e43542be85eb02d2480413d429f84c209140f280592302485c27c9047239a40da14bd047037240b213dd02f0d7e40e2122c1e51e4a079412281e11be509160f28059048a09840f08fe7037246047f9426183ca1a4a122c05903ca0784130824503e63fa2122c27b0ade091213dc2f1061a3fc2130c1e503c23fba12dc57923e602fc2f185bf127d08d618e823483cb07946f381e503c24c8c2b88dfb230237542168dfc83d30b8416e41e583c201640f2832303d20984991825a84ef120469c425ba302096c37b82d484c301640f081e5064607a499183232302096c0dc86bf201d096e802842d1cad07a60f2832303c209820f2c1e904ee096c13d83fd041a0a2c0f282e10b4d09ee2cf8277a646096e0f481e103e6094a10bc579242907ce2bc858b189d07a602c81e103d207cc10b8f3b00b23c7412d81f92302090c71b425b83be0a2c2c59181037a169c1a58f54842f07a40f9855f03d207cc2a7833f0b62077c14585790b1615c42b58f530be6119a0f9c26103e64c8c80341f3a64607cc0fc85790b1606f414b91cd1cc107ce620860103ba1a9c10b81f3242e)) (q (ReplayFast.packedGroup 6 0x10a47ce400b80623e9c01580750036002c0068f6904c23d72006c00d1ef63e946c48d07031a0ebc4d3400d84c243b47b7400b80360b4403a802b00163ddc8768fc0801701d4015856d0c7a02e47ba4009886e084c02380090682002c006402b80360b4403a80f7021e00c404083ec8017002c08f808500fe00aa004c213008e269c438811f01a648b400440818b1a075c19f835123fa47cc33680bf0a4217fc1bf83a7077616ec12a90e9053a0d240948175086e193c040410f81ee3e74084c2611f6d03de0188fa681270ebc04688ab06ee143c23c84a306ce462203ac09300ea006c07b83bf01ee17dc084856d1ec60c547ba41099eca0c547bb40f78aea48042fb838c812701d4962838c80eb006c19f8031069a041c1878fa680b30b8403a40318aa6006c0188059078203fc2688f63050e465202cc0310b16016403a8092816b17d487740758bde10bc143856b072e0d9427280750ce1024e1f6805980b200c42c5801b05c20e74027883901ee024c05a8f571eca38e44c78f008127024c78840b5a47202d207bc39d260a19b416483a7084e01a68ad83448063006c018805900d230d47ae858d014501a603480590062006c61a8285073200b413440698036013c02c80310b1a01a47ae80a388b23e8a049cfc31f7e43847254069809e016400d828500621634168806788b2041a02cc01b00ce0a1405985fd071900c600d80310126199404985f50aea480402c8f5d1ede3e7c9338eaf0ada118422a40598bea15d4900806900b217d42ba920101ed01a62fa8575240201a47b140939f3a028c0498109131248e47da41099eae3d9c0b58f628147024c05180d500b203de14280b9a1da43ea051c0931eba3d8c1d78afd1ae9024e04980a308ea02e4076d239020d028e05180d587e23dba051c285014602e67bc80b59eee38ec10f8b1a814743b47db40939eae3d74049828b06263da2049c1df050a0482018c01b006101a6142919480b33dd41428380806300c40338059050a094a033c00706990166013845680633d7414282d0805b163422c40278bfa0c5200dc01b0126009a00dc01b018e016400d8579005a00c46eb85fd042e17f49ae857912fa3e7c0b281cc8063016400d802d06420dac2bc897d02ca00c202cc01b005a06542fe935d042e15e44be81a3006317f49ae83ec804f00b46f58027005a3e9a013c027005a006c0188f9700b201a4016801b01463de47cb857902b20d7c7df81091f7602d475c823d0266019c6c340b5a5ae392a02cc02d004e00c47cb801b00b201a67d183af219e149a02cc031005a3c440138f970af2006c8678fc301723de419b86c31d7208f48d781328063009c016801b00b2043c86780a30af202d4034823d04020a040988133092605240c2826d04e621e40f381d101da09e4956833b067a0e2406a8153006103567cc92051f1902d612f80b511563e7205acf9911be3e32033c18523a5016600d802d004e019c8678579016a0164034cead061e3aba033c069004e019c237802d04be15e400d810f06463c2416680d5139203dc18c831b046e04b2087c069016b00b400d815902120fb2034c5791bae006a013c02d1f4e006c0168579021a05340348fa31ef2361c31b80271f86183c7dd4069803600b40a680690af204340c7810f016a04347ce81910e8604fa0c8c23d05021f0c3f88185029209b48b581e6831f043496d849d031e3edc2598f9c831f15e42fd9147055e162488b90ff230208ac34b82110d66097209fc52f1d5d043e2fd90ff09e21772034c02d021a0c8c00d857900d2043c5618eae821f04342bc844306464b6c8648f09042617ec160402d831e006c016857912fa17f49ae813f042e068c354801b005a031c00d802d0bfa04fc10b857912fa4d740d184d9003600b409f810f0af225f42fe821726ba06440d1c00702260a1c33884cb033711c40c9c559090646720c8c5710ade06a40c8908482cb001c0c9413f803600b42fe935d02ca0c842d0813e825b06ac0964195818e006a0c9c287018219c20c8c3af0c59063e00d80c7005906261478290830748046d5410f805a006c2bc8007021d05fe003906882df001c83541698be243da051c1a30b1a47da016c0a3012605a401681650af2006c0b78543020e15e42a1830f0d0505be0b28663061e1e4a0b4c01b0af204ba0b2c01b219e042409f81598be2085a0a7cd470a8635220a6c2c30a6a08fa097c68d0a86192a016c02d0af2006c087c63f0a86185a084c5790036150c12d40b98036068c2c6816105462c843c091f70af20d3c0c19275032a238430c402d805a028e2bc801b07ce150c2f4402d805a18dc05140b59312150c12940a38af2006c08680a2805b15e4016801b039e150c06440938586006a034c57f00b308f4034402d8312464400dc02d00363e0a016c01b005a37aa018cf711eee4c4471d402d817202d40188059003604bc084814f0136013c0a6848100ce0ff42bc8093075e0ddc8c484e904e205640878d891a0e011c016415999ea35dc7bb887106921b1c58d414f803602d405c812f021200c4027814d0af20c8c5ec91b700d105362bc8274825f02e405a803100b2006c08481e1009e04bc02783af029a043c206414d9d5218b47bc412f9f4a11747574109817202d402c801b03c215e40498219021207940878d768213) (ReplayFast.packedGroup 6 0x17e02f8061087e100c1a48347080e10641d383591e12325c17b82a880c3361c60b8c1b1c963e8c7e18149038e1d8202fc05f087e47144ab834906b210641d3833d0712040475792051d75017e7d18eb90b663f0a00fc05f06d2007c07581270091013600b8003009a03fc06f83cf093a47cc12b8039080245bc203404d802e000c030804c80bf01f402f40619f223e9c08e8061024e0cd408384a506d101860308107087e100c1a3840708320d6424e8f0907460342030c401087e101c196849b262212cc7d0405f9c863e6c6bf84871f5d013600f804d1f2e3e5471f916f2285013604b8cfe803f3eb47218f8f1d6246f467e4017a6e2000c00b801f000a019c2fb814b009a06fc12080e10662082c99782b922ba193c04c404d809a41742fb856f000a180431385750a6e060c36e90571db634bc8378b0902760c4431c8cb6809b013429b866f000a11042b7907d0ee24282026c5f701b60f9a020d1750aaa049200fc665037a17dc0a5801f037e0904070820b0662034c15c922f22b9007e3328537003e3e3c6bd8f8d1f26071c7cc401f8cca14dc08e8fa7003e11041a68771017d007e6b38eaf0a2a3aea00bc5f70aea480425e4003802e000c00f804101fe0132020c42f008206ec02f80050b41017e71e8d791efe121c0e980011f1501062f78151208a40940208ece803f000c00b801e808308948bb8076803f007c0028041009b07a402c4041800a19c41438523086e10bc2f7811d0b422fa40a8806122e21ad4238825909060d8c368931302221374057838900820e9c1a4837320a9007e048805f085e0a1c33885ef0982025423a8be90d5e19fc34291ff094e14e4104819302f601341e184e1003e1752030c671050e148c2f7811302a2066a02fc5ef012219c41438523093a10bc08e834d0b422fa40a8917108e20964241848d26261b4426e81b7015e0e2404f818d06e1000e1c68003012203fc0a585fd010e060410985710fbe352200cc21301ed000e00b80c3037604740d08005069a074405c8fb502d63ecc0028e451f6236047c8846b00c202f4032845b08a2017c0948003074217840b1801883a3001467f41a1818617f40a58181042606843ef8e45037604743088d81090e3eda0d0c10519fd030e06185fd02a2041423d863f0ae2041c8de8e92818717f4061815184de03ac0d084c307b2102424240c399fe02e67c880979d66041c8de8e44802f2f7c00b409186d604741a6408786ca134c20a84270549005e33285750bea480400b8671085e12a40318279010e15bc8ba8dc4810f36048b18fb080c717d48ff84a70c82082c831861c802f005c2544023a46e118404884910045005e2fa80c3002e02e409d857103a2054459f8124802f025c1b088ad065a14b40a5817d03aa360c7dc8eb5010e017c03188a7002e0dd446781db893a45a2031c6090c16018a0eac14b02fa15b40e88d851d6e0e3c0438373113e474c1d391a3030a06d401f41d39c7a3dfc1818f8480a306742f2805103a907460a5842307f507368df8eca838b40cc15f80da83633bdc1458ec283570bcc17f405b9a56348c2d98cde801f016c00741a98a1241ba0d1c4b5015506561538239221d02060688551011100e62c5808101be4a9417c84fd00720f320c8c4b71e71063e25989ba828b0f0c0204065868e10dc030c0bd249e051420c849d00ca14f4866405f80c2183402f418d874e01060ce81c5008100be0178e8281030f3c95280df01020aa20bac28b0966105c65b40a5800e0f541038c5b014a023c94f4165851a18a425b841917a104fe145815302a2062c2cd813f21a219e433b879f095643920acd1d3071e2bf40c292632371053636682b4829344e465b841b083a0eb41d4875e827f0a2c89481532432077c10d8215030e07dc86c40a581d6081c1ea80a4826708748c3412d85520fd464b403b808600ec1f78642821f1e240d889a0821304ec69640f7830a21ea07ac1eb225607b2076d02f209a16cc76840d5a2ce19ea02ac1d700a9034e2b283ea817f073c7db40b983b622b2051c007061102160dd823281031564231407f80623f5a03ac0072655019e2f5822e808f00c47af401d803a006a022c0f5003500c6022801a801716342f781bd048d00266f580f70012006c0058031058e3d6a018c01b001600247ad8f69021a07247ae400b8012002c7c8400d837a11647cb400b801644d400685c2804b17c4165400d8aee0bcc7db400b80123e440058589001a46443328067071900362bb800d07da1a240768252801b375c1c6400b9f6e3ecc00584b313763912005cf9d001204347c840098062006c00580091ebe01f47af833f001a0d340068f810be20dac18a8f710b1a02b478489b4801b3ebc8768f710b1a484406540098012002c00d800d061e3d9c2ba86011c064804885400d80360024005800d1ece3d7400d834b2215003690b8f5c80130024006802480570dac24e84b505ce0ac42e48c7e804b0c3c7da400d801200340844009804a0022006c00d0015009607f8f9c801b16240de4009867e006c1a6800901aa18f47db90ed1311002600d833f069a1634005800d014606bc2c680251d72361c01583a721e212744c08009080d00ae0d78d870b1a009475c8981069200260048d04801b485c7ce400b801600c400d851b00360b4400580ff0cca)))) (q (q (q (ReplayFast.packedGroup 6 0xac1ef857500dd00ae0418017001200ac02d843f064e3e7202dc02b00ca002400b804d006615d47d18c1701fe4a9401c8fc3073a3de409f8fba805700ac1b580330106005c2ba8fb5087e1dc48a18fb71f6605ac7d885c700ee0da2015c083002e15d42b38fb51ee61674865802b1f6d01360328577009a159c04880090106005c2ba8fb51f06000c7b992fb08760ab42e5404d802e019404185770aea0014043804d00063ff480a859d202d01360438065000a005c01980830aea159c026902d00b6411a026c005087601348409083087e019c203404d800a025c25a82cf2196428c85382610d8615bc70e8ef5009a427a04bcf470b3a3d22043c0170aea020c0378565002e0c34041403380ca15dc04380030aea3a540198017010603a472d40878066019407f8575010e02640d78e5a810f3a540438e968067020c03280170aee15d42bc8097015a02bc0198e4a815f3a0400280af0d763a7a057c4b321963a52056c0031cb502a60018e3a812f005c0418099087e15e42ba8065012e159c05480091c7a4bec21d82ad0a5102a62bc8575012e159c2b28005087e02a47378e89087626f471b40a9a196019c25980ad1ccd02662ba8e94812f3a54019c0330eb5020e2bb80831ce9021e1e2800e810715dc6968577002e019404180870aea41a404b8109237e15c43ad902520ce3b64007856f1fee4194026c22d0099025e08480051a5a31ac633906b20aa381c6d484b302e6101c202843d03824812043c5771f21020e2bb8f910aee019407f856f010600e47038d2d1b52419409d839d06a205cc224915a810715bc03285771fee03fc08a800303f206a48f983cf1c0d01962bc910b0af20b4404180650af2000421986ad08620ad40a6868f099a3f52041c57905a201941b58017000207fc03bc00108661ab421882b5029a133c34740658aee15e47e680170c7a005c2ba85791fbe10fc7ea87711fc1005e2bc8fd700ca005c00492a5073a03c2032c0650aca159c00b8e8b206e36f40079007015a00e479d8e11095e34fc13c80a880cb15d435240178aea423c00b8fa707be3a2a00bcfa70aee40dc0328017200d019600285650aee40dc2b380ad2122417474590751e7612e44da8e1125f609e42328dbc80c33e44002906a809b0acc97d4039834e4bec01c83cf01be0be44df40419f6600148524039a54a0f3c06f81a70a161a2c2ea803f0b4a472201bc8c30709009e0de84bc803f003c2ba85f724022622007c00f004e007c08a8dfe804f000c00f8027021619f2013c027003e0014001902d0392411a013c003000e40da007c003003e009c2b785710aee00e40078041006e04ba020c33f0081003e09d85770ae20cfc1038c5b06b210dc020800f0cd2150c749400f82ce100c007811a808315bc2b88dc70be2020a01cc577029d009e001801f0ae215dc00380f10a86423200fcf8300060434001801f1f3a15dc01385432322072405f40279f3a46442bb802705e63f02013ce45031e3eda00fc2290007009c001801e804f000c6ff8013802e000c009801f822a0022009ce070026162c9b8816d1c21004e004801305c21a3200bc003002e002408a8e06802f000c00b8009004e045400f4027801204540048571004e17dc2f88e251c26167470740279bb6382c0048e11096632dc89c84070a2e0ea420e841b1aba059c9868b0922ea01040c5818704fe04ec09c8b4b0e69007e00480051c3d005e0138017001215c400485fd000a037470d8d5d0ce210bc2d08be922e245d413c88e323fd005e01380138c960022001c0030026005c812801f000a037c1e78039093a47cc298856f15523b4200fd02d206e15c42b7801f009a0014024805b20a23ca421f82d7080d016e9188770809b19f429b838c803f00140768005003e40b4002805b02760134828805f99523b5a026c5b30ee210fc76a401f8c4e14dc0e28ed30b66413a00bcf830027000c00b801f002601340308065079e47cc31d85f100bd01960028daf1976358c8df80391ad50186002856f0c7a162c01c830d08a61c8a026c04d0ade1fb482f404d800a00e40264013802636a402f85f10c7d017e08480408027017c00280611aca059c74a80130ace15a42f8806501b243548eb90ca80cb2c248ba818504f201da009c43f00260014203804100ce1412009c005009204745849175008209e4009811f0c09018602f800500c2159c2b485f10ae201940b38b0922ea061413c807701b2435484484a5215d01de2b8800500920bf42ec83a722e60a641a440659b72373c2ce8dd080c3017c002811d00c201940b38b0922ea0104986818b023e09e409d81ef03da08241058077010e10fc8e28957080e0d2431a83dd09ce106c28880671cbd021e6ab8d3d090e33ba03bc04901de1b92032c0651b9210fc2038dcb00cf12cc0c8406580920e441a483a700ca04046b687711ae101966dd8dd30b6635ba030c4d5008204ec082405f8bd217c482e8005009a012402f813b008236f202fccbd1a6a334c6a2848719d1013669f908f1dce46f4745404981d6012200fc01700060134048801f0c02047402f84f300c23e5c71f8cf902d646fc7c98ead0002049c20c8af106d1018608e84f30b123ed421f89bd080e038c1b4405f8042017c7cb8e3f18062ffc7c68f99096632dc2028407240a107420d843d1571) (ReplayFast.packedGroup 6 0x20e00580828043008400440a7808a029a063c119001d030635d8e9c8163002c6a940ad8016346204fc00904f20a2c97d8f7080e308748c380710e9e48fc22280e705d204f40674099801612f204ad02b03f239fa047c0051d0210b4841408b801200e47b64085809e0112032c0390011018e00b90f480b30194900403d808e001c7ad4035800e00f4047835306ae0fe401a404d810a018c02c804d00a2020c0ae408580c601340288f6080c70014722805900c6020c00280cb0cd601040429143086e31b2042c2291f1d01ce0028f9c80c7018c002805901061994335807d1c8a041c98880408007000c7b5406380b20134028808305a10166026805100ae19940aa40578196006a028c08b0089013604a8098803f002c880401b85a2002e02680590016007c028801b00ae3f2200dc01b071201cc1434051809a007c003801d2049013600d838900b219c421b800b0bde10bc0288063009a477c1ba8fd51d82395c0998d10809b018c028801b07120164338800b009a19ac2f7842f246e116c22882872346081424e84df025a00241ba8fd50d76400a031c04d0516006c2f7842f03b62f42028c04d0016007c003801d008a3fdc1458051009e14fa028c007259645d46b1401b8ce210bc143833d0a46018c00d8051022644c40b881ad007d018e338842f067a0d64143849d086e002c00f804d0bde001c0428063001e3faa042cbd105160d1c7fb40518ce210bc19e848b050e148c0288059809a19ac2c5805880c70d1c7e34057801e3f9a005c00b2422013433585ef085e001c0f0858d00b23f543388057050e148c031833d091611c40a88df1050a3f32031c671242217bc2178be9050e1274026866b0b1a016400581e11faa007c00384b10a16057c6f88279050a2f447e3400b8ce20134335800b0bde48442178be907ca0a1c291806325f6142c0d392910962168c17d85d480c7018c9088007003e00248348d2d0eee4092031d2110bde10bc5f48287093a1a6c026866b0b1a018c25880ad02bd018e21784370161015e026866b0b1a016490885a080a30134335842f000e0a1c2e68736803f0134335801f00a20c7c03180c680a3007c0428209041610bc927804d0cd617bc5f483e50d7a0b8407c80da803f10bc927801f05860f94026866b010a082c2f7805717d1007e0eb801f05c20304028801f0bde0a140698085085e4c7410592af05c2031c12c809f022612749278523009a19ac2f180dd033a1b442ea83a705f60e241b740c19faa003c7fe401f885e0214105924f03ae013433585ef20c62fa400f910a8163038419e405183ae001c028836b05c2185c1a64051828610bc98e808504164abc92785230bde001c063811304b202c4060809f089e05f409480510c2e0022063c42f263a493c291804d0cd6001c2d082d509be0bd499640c18a6e02c6217931d010a082c95785ef04b2493c06091ff262601e405840c1885e493c2f78be90d364c7424e804d015b09e433c4085885e493c2f7862125da123413586410ccd015e24086bc809b17bc217800700ae013404280ad050e104c29180c7008a030423881130902064a063c007018e007483540ad80ae01641de8365010a01342f7842f050e104c1bd84c706fa006c111833c810b013402b842f246e02b402281c300b21682026c04d1fc2015e026862308ea10bc8f5800707fa015c068808500363f5414280fc812339440fc8fc680af0c7423a842f23d617bc00383fd050e104c2608085099203dc0ab817100ae00fc91b80911faa038c07ecfcf1b1a394485b8f5a81ef0c74217833d098211d40da8287044e00fc8f584c900ae48dc0488389093a0dd47ea4091808a06641c3404d8bde10bc04880ff000a013420980e3067a0e2407b8f9c81c710dc070c359068d0136003804c8123001c0308d4d1f6e02440079047202e08d407180e1041203e40e74091827610bc0489237024a087477b40f7a3be0dd2078c00f1f8d03be2ea8421261103b617082d081c717f437382eb094d034e069800901a2001c3468e0701c3001c3388287046a148c06d844f00c6137c99682d480c719c421785ef01fa0aac03140db8ce210bc2f78be90b4245c423f82ab11c5034e0eb801b1be2003c6fb40d1803637c4065c0050011030e7e980051f3502f613e907e8173112c228806c815f47cc1ce861b077613141778499067a0cac1f94097812e072c8c240ad815a00c41248044815b103c00d4099802e375a04bd16d25364612048c777214d021e1d390b3068501de0dd801701b101be1598161032e07b2036c5f900da104a019c06f073600062c48001016a00142c484591f690006002836b0012069c63f8369000201dc0028009034e043c2854001800a00cc1b58009010e000403e4087800a00cc004836b034e31fc1b48077a5f609e42c4808308b2077c03b860d1f7d020e00b917880ef2bc4065403388ea001400492fb04f21624332803280df016c1cd40678022002202dc00500120044026c66b00c100ce22c81df0b32392a000c1a718fe142c1fe80170be61b243c491550b460e9c1eb88690692136c21b855109f6000425f402b83ae003a00bc5670aea005c032808300660134015805b07be42040fc8005214e15c485182611c3a12cc2d981dd080e059477a8213086e2aec7a3405b802e01940418033009a)) (q (ReplayFast.packedGroup 6 0x145c8cb401983ae006200dc00120b900660008017204a01ec2a286168027001c000803119e634242b88fdd0be215bc02c8d0c800f000400780071a2600040038d23000233f400b858d0ae246cc6a04007800e004c00c801b1a42000467d80170b1a15c48d98d3a8037001c00980190036008c2ce8cf7000a34aa011c4a500ee007615592fa8037004c00380190036347c67c8d33096615c4698806f0a05006e29a800519ed00660078019000a33d200cc00f1a1e34742ce8d108027003c0038d291a3634f429a8d57096634142b88d5300de00a2003c007000200e468a400b803e3f12003c00f1a16000e01880018132002c00085fd26ba0004059802b05a1000604280030016006400982d10016000408a868c8003000400381468027007400c80850006002c00980010036010408a899d00461b142c2839d1072077c2b88469016d008e0058001075e1aec215855a803b0214001800b0002007200cc0850002002c0018019003b01141684019810a000c009804f0fda006400e80850035007600586bb0046077c2b8828b215d006600581fb03f203047ee4003810a004c00c8003000e002c0438f9900fe38fc7ca828b125100661ce92a50011000e00580130002001c01e85670bea010c7b98003003a0144145801921a23e8a028c1411f850066004818922521d2400c83688087002c0098042807b002c009803d00873f847e5807f0242142201ec00b0002001c7b98003001200742c080b502a20da4067810680270ff4026858308d60c741d2801300a200f403f80970512007405c83a10bc246b42d6403d8026014405640138bf243fc2ba85f921fe01e4036803d06520c040eb800b0002001c129801305a100f62fc90ff001601e403692e904f20ca402681d707fa0c741d2846b0b06000400381f10086015c03480a1017205e42d582030d02105403a84190baa06140548f6d002600f2054c0a9218a054c6bb40a1874205e42d64069815a015e2fc90ff001601e4036826525d209e41338001025606140a982528087013400580a108d6178405c80690bf243fc2db85b90bf243fc2bc804300ad02a60548e38815b001400d40798b063cac14d86b105b20334348406d801602842fc90ff0422044425392ed00da19249ae807880db17e487f800b233e01b410183a10bce2e0a03cc00b04224bb425380a1022211ac2c185f901ea02e42a583a10bce16a4101869d233e01e40a28056814317e418b83192222065411d821101e901160078fee804700740028001004601142b880ac808b002c00087770ab501060058354803b075c020801d008a0c840204045800e000405080451ed90286020816f0c0e001c83580410afa02c414591db02fd011602081d7008a15f405081350262084c2ae40a18016075c00380c50142002c00380e502ce046a068c0df001102de00090168083006c05b8041016208740688005000e44a4005832e81a3001c02080b70162087489480d1163638fa068c00701a200140058f9481a3001c0059070816f0284020c0410167002c0008252808302cc00d80b1001608740208d03043a010458d8e44808315c489480408167002c05882d1043a00040ec8f7301662c6c0ec8e44816707640108c1318223924038c21d03ba032c03840b180160952050c001033d025e0078f58810f000400380f11fc901fe0008f7280d30b8c07d4001800201fc04b80d30bfa007c05b800500d20dac0688086812f01a403f85fd016602da03fc07f0bde01a405b80b3012d01fe00f807f00d202dc04b83af0b1a035c22c842b01623a7204bc09701ae002c70d40978b1a028400f8001000a00ee28581a725f6025c15b803a8163035c00f800101b6116405840db803e4b2c107937281430284000800b08f5035e2b88000816f001c05b40a1986a0282068c5fd0875028600f80010ae2001c0058e93214618fc8de8d488003002c06b801f00124bec13c874f04aa01a400f80d101ae00042c68009034e49e497d80a101b60f0c19940dba2da03cc02140d7814201fa068c0a1000e3df40048e3f25f609e400589291f29028600380a1016f002c03d40a1801217f4034836b087614d4043c0870123069c021923301dd01fe005838c80d3002c048801f0b2603fc03f84bd0c3647cc1ce83510ad6102c1d380688123002c275407f800e01fc7c685710016416203fc06b001215c4003800b20cd017673a8e930cae19a200fc1e1003d00fe075858d034e00ea00fc2d1003e020c7f0401f80ba007c7ea807f04c237c42598377080a0e9c20c920507120cf42c681a707a200fa03fc05d003e01fc06b8fd51f9a006c00b8ac280df161c2f8806f06320ca4104849304d646ec310407f80fe3f8490382b10122127405b82df01a1024600f8fd51f9a017400d80170a1901fe00f8fd51f9a017400d801705e5017600d807e803f007c0ad80911fb5007e0ad801f00ba056c7eb409180ba01fc0ad80ec80bb01741fe803080bb01747e580910ae23f741fe801702d10176048810d00b902461fe806480bb15c47ee800b00fe164c05081bd00ba0c342b7863d1fc501762c980a1037a3f4402e85930142075c728809103ba0fdc109856f1d7e02bc7e7405d83c20ff400b8f171ca201742b88fe1193e3f72054c33f0151016e000805a81a3013437a40cfa356003a065d18d001d) (ReplayFast.packedGroup 6 0x37fa012c013205a009400680230036004c2c9830d0c7a15bc82581bd0dbd00960868024805307043ec401d800e006c011801f000a004c03582d3003a00a4006856f155200cc76840298022008a00ec023002601ac81680010046161c00f80050036001c04d801321b60e9c00b850b25f6069c0bb89550bb1006e0008013206e0004011801f000e026c00d80ff0b260434006806507ce0e748f98037074e1d4c48783a2803700040038023003e006c02d801d1c8635fc7d7809f08c900760008007034a003400e8029037210b46ec4029800200740038023003e0694006805b1d1e370c70b81f92312023422f90c4803b0004011801f00b642440118007003e016c8bf83a70121006e0008023003e001c009811d1f36030c83d80950d4d001e009800700620e32003c023005a001a00cc019135a00a2003c0230036004c00385710ade11b40ef803b1a9d001e00d857100720074006863d0002008c00e800d0072007c00d8005007a005c2ca80070c4e02f417f8ef304c200cc70d403d8b0e088400f40398002006c2f48031804600b69088006803b00740d280010046004c00e801b000e00b432b8530805b000400d80130b5e007600e8023021a006c003858d037a1a0a00ec023000e006c2bd85710ade06aa00dc0070046002400a8011001900560008023003e0024009858d0cca00cc0de80151f0208847584015803600547268ebb25ae3f0200dc023001201ac7208eaf25ae3e8200ac0130966005471e8eab25ae3e1a00ac02300124bec13c8013155200540ef40078026006c0039044803700e4011801f00620014016800d000e007400d803d1d3e09846f0401b80823a540fc801b007e34f2020c56f0cd235440fc803fa59600ee13c803a807b07e400f8005259609e401d8d5704c2331201dc01f02764dcc276811a807300c40038023003e001401981d91de900ce011858d002600ea018c02d001a0074003801300460024788806b0b1a1f847d18fc309662aa401d8eb8805b008c033810d000e098c840401d8002001c00980231e8240f47d6801d021a098c83c401d8002007c7d68005023a00346a1813b024a48fc1098055003a38540358048803b00047d6856f212a001484d8c91192a024c0579078800f001c00e8001002640da00ec023003e00740038777000234fa00ec023003e087c004917b25f5001e003810d001a03a40114007800200740168013002e001c8168023003e00141798013208d001e00e802d001a001c012843f0046007c002801311561dc47024025802640b2003c00d0046007c03b858d005a001400992fb034e001c13c813b007e00c401281cd1ccd00c6009802300be007a012c001002e0092016c0010026008c0048f0500d63dfc00b858d0fc2004497d81a71f16003413c802589660354869401d804600b400f40138046004c00e80010a6a004401280310012005c08682f30d0500c60648008803b008c00980250046004c0088009000217a2009c0230062008c009800d003a00cc01180130012003429a836b0ae20d5401e803900ed00f60008355001215c414a85f71a820c3c6a940338046004c006803306d6007c00485350ae20d5401c8077052a15a48fb818526e500e600083af21b626d425c90988067003400ec009258a007400085710b1a00cc35c830d080100ce00091f3074e041c869908c803b1a0c00440138046004c018858d003a00040358535006600e47cd8fa11c823c244dd403980d61a0c019c06b006600f403b801f09724dcc0c2803902c100f6000806b006614d478492fb034e00e613c8001002e03541bb4033800214d40198fc11c9a3c244dd8fae806714d406440318be2000403140138046075c962801280473dcc00080310016001480b80010062002c0198023007a001401c8c4100963ff46cc8e5b18863fac68a8cb722721dc4902842d03f21aec96581dd247e4dcc20e841b0a2e0e2c78e81b10426061443d8052804700f40118041000200c400580331882012c7fe8d99188634546fb8cb7227248140b983b10381010600080310016001480b4023804600f600080390062002c01e856f1fda1aec80d921706f100f6086800d0c7a00ca01cc2530002005c2a18988806700048034023800200c400580051ffa401c80b82611bed002e011800a8037043400d402380463f2c01988bf009a090c7f04033803e00cc01c803d1e2a0b6c6b9403d803e4c8c2168e4e8073008c7e540339fc2020c16840298002141a011c0010ae23f742f880592215006e31e800c80330004044851301010036000800d00623f32006c019001a3e64041807a801b000400c8da9001a3db400d8f8f001e0a2c8b18f93002e05d200dc01900363e3200ccda90032018416d800e803703fc00c800f0036008c7cc87ed0a81008e007802305160182011d1751b51006e00480ff001e0454704828b22ea356200ccff7001b0064812858d003606f4006801f20d21ddc696401b8c7e003600c80091efa4bec2c68279001a06f406281de801b000400f814b0116003403b8f8d003600647be80331f3212cc0048f9725b6101c7568437014d0036000801f0296022c7c680191efa00cc7cc858d1c7e43840068f948033000400d814b0a6a0064004802117fe300c0458f8d1f3238fc97d84b3055601dc3798af1080e436c27783db0836))) (q (q (ReplayFast.packedGroup 4 0x434421f91290c6a04f45e083490a3a266200fc001000e0074004801b01fe1fb4068849d003e432c7d48faf04a235fa00fc0071f8602ec6c3401d8002000c0238f6719e6007404e8fd4803b00040038047087e000c5f98bf70012101c20183470692139c288847d06b635d471c875d02b24c442b9401b800e000c04b4015a182001a009c007001e0a2406586f321b62bc44de81b307b613bc23b85170316040c0d140118296001e00e80131f3a008c00f80130012009400680150022006c003805b096a00cc1e440258046004c033401d8002008c03280138046007c009810d001a006c0088005000e18f405f842d0cd1004e0118011000e004c006801d0ae20094131842d00b90096011801f0022023c003401d80260034011801f000a420c011801104c615ec2b8856f05fd004e011801f000a006c0088007244a004c00e89bd21b60d046a6813b248a3bda00ec01300460edc00f40138026006c00384b70022432c2b8856f085a00ba009c011000e0a3400d84b70046007c9128af1137a1bcc86d81df08ee13bc08b921901561c4c09140118036001c0098023003a00240358f7f0022003425280151f11007600d8007004a0074011801f002600b445d90db0de61b844de8af10a2e31646ff80291a4900b6003801b004a12d400e8013136a) (ReplayFast.packedGroup 3 0xa240158f09059a0aec00a811f1425004e0008013001a00240018017021a0f5401a80d9003a011c5618fd4803b00040038013001a043400b800907aa007401a80831e12316c21b800f080e069200ec001000e004c0068009003a00ac25e810b0146005c90080a50bfe0da45618072803b000c1684013800e004c015801b80063d82009c001002633f46828ccb087e450c68180831a0e1dc42038cfb093a0342009c00700020074004833f003e004c7218fad237a033c758836900fa0122009c0070002006c00e801f1f3a0084004833f0046392c60b8c1b00e2004c75c83690092020c02684008047001c10f875b239e)) (q (ReplayFast.packedGroup 2 0x1400040098006003c00340038006002c000c013001200043f6801480030004006800900262c7c75980070036003c009874f051619947db4001800e006c00780090002004400c8eb3043a44a47db40158b16009a008c66500250006003801b06d2000c0078013028606cc33280070002004400d800f06d2) (ReplayFast.packedGroup 1 0x8009000e090c00580070002000c00280c719b5002e0048003000e000400281f9018e33040038009000604dc00040058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27623 : (runProg 6 (evenMask 217) (s27623,get4 s27623 0) p27623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h98 h116 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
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
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s27623 := ⟨⟨⟨⟨⟨⟨Z158,Z4794,Z7664,Z158⟩,⟨Z1328,Z5351,Z1328,Z1328⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6366 u82 82),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2946,Z7123,Z2946,Z2946⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4931,(R (R Z7806 u52 52) u116 116),(R (R Z562 u67 67) u73 73)⟩,⟨Z1476,Z5472,Z1476,Z1476⟩,⟨(R u48 Z2255 48),Z6618,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3135,(R (R (R Z7266 u52 52) u74 74) u116 116),Z3135,Z3135⟩⟩,⟨⟨Z777,Z5078,Z777,Z777⟩,⟨(R u96 Z1604 96),Z5696,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R (R Z6801 u68 68) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,(R Z7398 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5183,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6076 u70 70),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3863,(R Z7515 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z300,Z4816,Z7687,Z300⟩,⟨Z1376,Z5380,Z1376,Z1376⟩,⟨(R Z2158 u34 34),Z6402,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2996 u114 114),Z7164,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z628,Z4959,(R (R Z7836 u52 52) u116 116),Z628⟩,⟨Z1502,Z5502,Z1502,Z1502⟩,⟨Z2302,(R (R Z6664 u52 52) u116 116),Z2302,Z2302⟩,⟨Z3167,(R Z7293 u82 82),Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5100,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1648 96),Z5746,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),(R Z6831 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3569,Z7435,Z3569,Z3569⟩⟩,⟨⟨Z1186,Z5241,Z1186,Z1186⟩,⟨(R u98 Z1962 98),(R (R Z6146 u52 52) u116 116),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2774,(R Z6985 u70 70),Z2774,Z2774⟩,⟨Z4733,(R Z7543 u82 82),Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4854,(R (R Z7718 u52 52) u116 116),(R Z350 u69 69)⟩,⟨Z1402,Z5402,Z1402,Z1402⟩,⟨Z2204,(R (R Z6469 u52 52) u116 116),Z2204,Z2204⟩,⟨Z3035,(R (R Z7207 u74 74) u82 82),Z3035,Z3035⟩⟩,⟨⟨Z678,Z5002,Z678,Z678⟩,⟨(R u32 Z1521 32),Z5589,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R (R Z6730 u68 68) u70 70),Z2327,Z2327⟩,⟨Z3211,Z7335,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5129,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1770,(R Z5887 u74 74),Z1770,Z1770⟩,⟨(R u48 Z2465 48),(R Z6866 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3675,Z7472,Z3675,Z3675⟩⟩,⟨⟨(R u96 Z1229 96),Z5277,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,(R (R (R Z6209 u52 52) u74 74) u116 116),Z2010,Z2010⟩,⟨(R u119 Z2827 119),(R Z7019 u70 70),(R u119 Z2827 119),(R u119 Z2827 119)⟩,⟨Z4753,(R Z7565 u82 82),Z4753,Z4753⟩⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4905,Z7779,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1431 32),Z5435,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,Z6530,Z2231,Z2231⟩,⟨(R Z3099 u116 116),(R Z7236 u74 74),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z741,Z5059,Z741,Z741⟩,⟨(R u96 Z1560 96),Z5631,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2346,(R (R (R Z6773 u52 52) u68 68) u116 116),Z2346,Z2346⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7372,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5153,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1840 u34 34),(R Z6002 u68 68),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2485 112),(R (R (R Z6903 u70 70) u74 74) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3760,(R (R (R Z7495 u52 52) u82 82) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5320,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2041 48),Z6306,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2869 119),(R Z7051 u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z4769,(R (R Z7622 u52 52) u116 116),Z4769,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4800,Z7668,(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1337,Z5356,Z1337,Z1337⟩,⟨Z2110,(R (R (R Z6378 u52 52) u82 82) u116 116),Z2110,Z2110⟩,⟨(R u50 Z2963 50),Z7144,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z568,Z4939,Z7816,Z568⟩,⟨Z1483,Z5476,Z1483,Z1483⟩,⟨(R u112 Z2269 112),(R (R Z6630 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3146,(R Z7271 u74 74),Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5082,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z5707,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z6807 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R Z7403 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z1151,Z5196,Z1151,Z1151⟩,⟨Z1924,(R Z6094 u70 70),Z1924,Z1924⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z6958 u70 70) u82 82),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3875,(R Z7520 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z320,Z4829,Z7704,Z320⟩,⟨Z1385,Z5384,Z1385,Z1385⟩,⟨Z2165,Z6418,Z2165,Z2165⟩,⟨Z3005,(R Z7175 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4969,Z7846,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1507,Z5526,Z1507,Z1507⟩,⟨Z2306,(R (R Z6670 u52 52) u116 116),Z2306,Z2306⟩,⟨Z3182,(R Z7308 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z967,Z5107,Z967,Z967⟩,⟨(R u96 Z1652 96),Z5797,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),(R Z6837 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3591,Z7443,Z3591,Z3591⟩⟩,⟨⟨Z1191,Z5253,Z1191,Z1191⟩,⟨Z1978,Z6166,Z1978,Z1978⟩,⟨(R Z2781 u114 114),(R (R (R Z7003 u52 52) u70 70) u116 116),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z4737,(R Z7547 u82 82),Z4737,Z4737⟩⟩⟩,⟨⟨⟨Z372,Z4870,Z7724,Z372⟩,⟨Z1406,Z5413,Z1406,Z1406⟩,⟨Z2212,Z6482,Z2212,Z2212⟩,⟨Z3045,(R (R Z7212 u74 74) u82 82),Z3045,Z3045⟩⟩,⟨⟨Z694,Z5015,Z694,Z694⟩,⟨(R u32 Z1531 32),Z5600,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,(R (R Z6749 u68 68) u74 74),Z2333,Z2333⟩,⟨(R u119 Z3248 119),Z7342,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5139,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z5958 u68 68),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2473 112),(R (R (R Z6871 u52 52) u68 68) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3710,(R (R Z7478 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u96 Z1238 96),Z5298,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,(R Z6226 u74 74),Z2016,Z2016⟩,⟨(R u119 Z2831 119),(R (R (R Z7025 u52 52) u70 70) u116 116),(R u119 Z2831 119),(R u119 Z2831 119)⟩,⟨Z4757,Z7580,Z4757,Z4757⟩⟩⟩,⟨⟨⟨Z518,Z4910,(R (R Z7785 u52 52) u116 116),Z518⟩,⟨(R u96 Z1445 96),Z5442,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,(R (R Z6578 u52 52) u116 116),Z2236,Z2236⟩,⟨(R Z3104 u116 116),(R Z7241 u74 74),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z749,Z5064,Z749,Z749⟩,⟨(R u32 Z1575 32),Z5642,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6786 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7378,Z3335,Z3335⟩⟩,⟨⟨Z1102,Z5159,Z1102,Z1102⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z6010 u68 68),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u113 Z2515 113),(R Z6921 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3764,(R Z7500 u82 82),Z3764,Z3764⟩⟩,⟨⟨(R Z1302 u81 81),Z5327,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),(R (R Z6326 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2892 u116 116),(R Z7084 u82 82),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z4777,Z7636,Z4777,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z4804,(R (R Z7673 u52 52) u116 116),Z261⟩,⟨(R (R Z1359 u74 74) u82 82),Z5366,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6389 u82 82),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2978,(R (R Z7152 u52 52) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z588,Z4944,(R (R Z7822 u52 52) u116 116),Z588⟩,⟨Z1488,Z5483,Z1488,Z1488⟩,⟨(R u112 Z2279 112),Z6645,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3153,(R (R (R Z7278 u52 52) u74 74) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5089,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),Z5720,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2403 48),(R Z6821 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,(R Z7409 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z1165,Z5208,Z1165,Z1165⟩,⟨(R Z1945 u34 34),Z6110,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2725 113),(R Z6971 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3879,(R (R (R Z7533 u52 52) u82 82) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4833,Z7709,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1394,Z5391,Z1394,Z1394⟩,⟨(R u98 Z2176 98),(R (R Z6428 u52 52) u116 116),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z7196 u52 52) u74 74) u116 116),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4981,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1512,Z5547,Z1512,Z1512⟩,⟨Z2311,Z6702,Z2311,Z2311⟩,⟨Z3193,(R Z7313 u82 82),Z3193,Z3193⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5117,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1656 96),Z5810,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R Z6853 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3617,Z7456,Z3617,Z3617⟩⟩,⟨⟨Z1201,Z5261,Z1201,Z1201⟩,⟨Z1992,(R Z6182 u74 74),Z1992,Z1992⟩,⟨(R u119 Z2815 119),(R Z7008 u70 70),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z4743,(R (R (R Z7552 u52 52) u82 82) u116 116),Z4743,Z4743⟩⟩⟩,⟨⟨⟨Z389,Z4876,Z7732,Z389⟩,⟨Z1411,Z5422,Z1411,Z1411⟩,⟨Z2219,Z6502,Z2219,Z2219⟩,⟨Z3049,(R Z7218 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5030,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1546 96),Z5617,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R (R Z6755 u68 68) u74 74),Z2338,Z2338⟩,⟨Z3260,Z7348,Z3260,Z3260⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5143,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5970 u68 68),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),(R Z6876 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3719,Z7486,Z3719,Z3719⟩⟩,⟨⟨(R u96 Z1245 96),Z5306,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2020 119),Z6246,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2835 119),(R Z7035 u70 70),(R u119 Z2835 119),(R u119 Z2835 119)⟩,⟨Z4761,Z7603,Z4761,Z4761⟩⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4916,Z7795,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1452 96),Z5448,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,Z6594,Z2240,Z2240⟩,⟨Z3115,(R Z7257 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z765,Z5068,Z765,Z765⟩,⟨(R u32 Z1580 32),Z5671,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R Z6792 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z7383 u52 52) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z1119,Z5168,Z1119,Z1119⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R Z6034 u70 70) u74 74),(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6931 u70 70),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3829,(R Z7505 u82 82),Z3829,Z3829⟩⟩,⟨⟨Z1307,Z5335,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6346,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2928 113),(R (R Z7101 u52 52) u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4785,Z7641,Z4785,Z4785⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4808,Z7679,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1370,Z5374,Z1370,Z1370⟩,⟨Z2136,(R Z6394 u82 82),Z2136,Z2136⟩,⟨Z2988,(R (R Z7158 u52 52) u116 116),Z2988,Z2988⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4951,Z7831,(R (R Z617 u68 68) u74 74)⟩,⟨Z1498,Z5489,Z1498,Z1498⟩,⟨(R u112 Z2286 112),Z6650,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3157,(R Z7284 u74 74),Z3157,Z3157⟩⟩,⟨⟨(R u50 Z901 50),Z5094,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1644 96),Z5738,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z6826 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3533,Z7416,Z3533,Z3533⟩⟩,⟨⟨Z1180,Z5216,Z1180,Z1180⟩,⟨Z1953,Z6126,Z1953,Z1953⟩,⟨Z2749,(R (R (R Z6976 u52 52) u70 70) u116 116),Z2749,Z2749⟩,⟨Z3883,(R Z7538 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z346,Z4843,Z7713,Z346⟩,⟨Z1398,Z5396,Z1398,Z1398⟩,⟨Z2191,Z6450,Z2191,Z2191⟩,⟨Z3028,(R (R Z7202 u74 74) u82 82),Z3028,Z3028⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4990,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1516,Z5574,Z1516,Z1516⟩,⟨Z2315,(R (R (R Z6717 u68 68) u70 70) u82 82),Z2315,Z2315⟩,⟨Z3206,(R Z7318 u82 82),Z3206,Z3206⟩⟩,⟨⟨Z991,Z5121,Z991,Z991⟩,⟨(R u98 (R u66 Z1753 66) 98),Z5846,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u48 Z2458 48),(R Z6858 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3654,(R (R Z7462 u52 52) u116 116),Z3654,Z3654⟩⟩,⟨⟨(R u32 Z1212 32),Z5265,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,(R Z6198 u74 74),Z2004,Z2004⟩,⟨(R u119 Z2820 119),(R Z7013 u70 70),(R u119 Z2820 119),(R u119 Z2820 119)⟩,⟨Z4749,(R Z7558 u82 82),Z4749,Z4749⟩⟩⟩,⟨⟨⟨Z472,Z4887,Z7773,Z472⟩,⟨(R u32 Z1424 32),Z5431,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2227,(R (R Z6511 u52 52) u116 116),Z2227,Z2227⟩,⟨Z3075,(R Z7231 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z737,Z5042,Z737,Z737⟩,⟨(R u96 Z1556 96),Z5624,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,(R (R Z6762 u68 68) u74 74),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7364 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5147,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1818,(R Z5986 u68 68),Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z6892 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3738,(R Z7490 u82 82),Z3738,Z3738⟩⟩,⟨⟨Z1255,Z5316,Z1255,Z1255⟩,⟨Z2025,Z6274,Z2025,Z2025⟩,⟨(R u119 Z2839 119),(R Z7046 u74 74),(R u119 Z2839 119),(R u119 Z2839 119)⟩,⟨Z4765,Z7616,Z4765,Z4765⟩⟩⟩,⟨⟨⟨Z557,Z4923,Z7801,Z557⟩,⟨Z1466,Z5457,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R (R Z6605 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7262 u74 74),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z772,Z5072,Z772,Z772⟩,⟨(R u96 Z1600 96),Z5679,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R (R Z6797 u68 68) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,Z7389,Z3433,Z3433⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5178,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1899,(R Z6058 u70 70),Z1899,Z1899⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6948 u70 70) u82 82),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3859,(R Z7510 u82 82),Z3859,Z3859⟩⟩,⟨⟨Z1315,Z5343,Z1315,Z1315⟩,⟨(R u112 Z2074 112),(R Z6353 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),Z7113,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4790,Z7655,Z4790,Z4790⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4797,Z7665,Z159⟩,⟨Z1329,Z5353,Z1329,Z1329⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6367 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u50 Z2957 50),Z7125,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4932,(R (R Z7807 u52 52) u116 116),(R (R Z564 u67 67) u73 73)⟩,⟨Z1477,Z5473,Z1477,Z1477⟩,⟨(R u48 Z2259 48),Z6622,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3139,(R Z7267 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5079,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),Z5701,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R (R Z6803 u68 68) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R Z7399 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5184,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6081 u70 70),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R (R Z6954 u70 70) u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3864,(R (R (R Z7516 u52 52) u82 82) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z308,Z4817,Z7698,Z308⟩,⟨Z1379,Z5381,Z1379,Z1379⟩,⟨Z2159,Z6404,Z2159,Z2159⟩,⟨(R Z2997 u114 114),Z7166,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z634,Z4960,(R (R Z7840 u52 52) u116 116),Z634⟩,⟨Z1503,Z5512,Z1503,Z1503⟩,⟨Z2303,(R (R Z6665 u52 52) u116 116),Z2303,Z2303⟩,⟨Z3179,(R (R Z7301 u52 52) u116 116),Z3179,Z3179⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5101,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1649 96),Z5770,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R Z6832 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3572,Z7437,Z3572,Z3572⟩⟩,⟨⟨(R u119 Z1187 119),Z5242,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u98 Z1967 98),(R (R Z6148 u52 52) u116 116),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2775,(R (R (R Z6986 u52 52) u70 70) u116 116),Z2775,Z2775⟩,⟨Z4734,(R Z7544 u82 82),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4861,(R (R Z7720 u52 52) u116 116),(R (R Z352 u67 67) u69 69)⟩,⟨Z1403,Z5404,Z1403,Z1403⟩,⟨Z2205,(R (R Z6471 u52 52) u116 116),Z2205,Z2205⟩,⟨Z3037,(R (R Z7208 u74 74) u82 82),Z3037,Z3037⟩⟩,⟨⟨Z679,Z5007,Z679,Z679⟩,⟨(R u32 Z1522 32),Z5592,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,(R (R (R Z6742 u52 52) u68 68) u116 116),Z2328,Z2328⟩,⟨Z3234,(R (R Z7337 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5132,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5907,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2466 48),(R Z6867 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3680,(R (R Z7474 u52 52) u116 116),Z3680,Z3680⟩⟩,⟨⟨(R u96 Z1232 96),Z5280,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2013 119),(R Z6214 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2828 119),(R Z7021 u70 70),(R u119 Z2828 119),(R u119 Z2828 119)⟩,⟨Z4754,(R Z7566 u82 82),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4906,Z7781,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1432 32),Z5436,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,Z6570,Z2232,Z2232⟩,⟨(R Z3100 u116 116),(R Z7237 u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z742,Z5060,Z742,Z742⟩,⟨(R u96 Z1561 96),Z5633,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2347,(R Z6774 u68 68),Z2347,Z2347⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7374,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1095,Z5155,Z1095,Z1095⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6003 u68 68),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2487 112),(R (R Z6908 u70 70) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3761,(R Z7496 u82 82),Z3761,Z3761⟩⟩,⟨⟨Z1281,Z5321,Z1281,Z1281⟩,⟨(R u48 Z2045 48),Z6314,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2870 119),(R (R Z7062 u52 52) u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z4773,Z7625,Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4801,Z7670,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1340,Z5357,Z1340,Z1340⟩,⟨Z2115,(R (R (R Z6379 u52 52) u82 82) u116 116),Z2115,Z2115⟩,⟨(R u50 Z2964 50),(R (R Z7146 u52 52) u116 116),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z569,Z4940,(R (R Z7818 u52 52) u116 116),Z569⟩,⟨Z1484,Z5480,Z1484,Z1484⟩,⟨(R u112 Z2273 112),(R (R Z6632 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3147,(R (R (R Z7272 u52 52) u74 74) u116 116),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5083,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1627 32),Z5713,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z6812 u52 52) u68 68) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R Z7404 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z1159,Z5201,Z1159,Z1159⟩,⟨Z1928,(R Z6098 u70 70),Z1928,Z1928⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6960 u70 70),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3876,(R Z7521 u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4830,Z7705,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1388,Z5385,Z1388,Z1388⟩,⟨(R u98 Z2167 98),Z6422,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3006,(R (R (R Z7182 u52 52) u74 74) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4971,Z7847,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1509,Z5529,Z1509,Z1509⟩,⟨Z2307,(R (R Z6672 u52 52) u116 116),Z2307,Z2307⟩,⟨Z3184,(R Z7309 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5114,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1653 96),Z5801,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R Z6838 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3614,Z7453,Z3614,Z3614⟩⟩,⟨⟨(R u119 Z1192 119),Z5258,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1984,(R Z6174 u74 74),Z1984,Z1984⟩,⟨(R Z2782 u114 114),(R Z7004 u70 70),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z4738,(R Z7549 u82 82),Z4738,Z4738⟩⟩⟩,⟨⟨⟨Z377,Z4871,Z7725,Z377⟩,⟨Z1407,Z5418,Z1407,Z1407⟩,⟨Z2214,Z6486,Z2214,Z2214⟩,⟨Z3046,(R (R Z7213 u74 74) u82 82),Z3046,Z3046⟩⟩,⟨⟨Z695,Z5017,Z695,Z695⟩,⟨(R u32 Z1533 32),Z5603,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,(R (R (R Z6750 u68 68) u74 74) u82 82),Z2334,Z2334⟩,⟨Z3250,Z7345,Z3250,Z3250⟩⟩,⟨⟨Z1042,Z5140,Z1042,Z1042⟩,⟨Z1796,(R Z5959 u68 68),Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3713,Z7480,Z3713,Z3713⟩⟩,⟨⟨(R u96 Z1241 96),Z5303,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2017 119),(R Z6230 u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2832 119),(R (R (R Z7026 u52 52) u70 70) u116 116),(R u119 Z2832 119),(R u119 Z2832 119)⟩,⟨Z4758,(R (R Z7582 u52 52) u116 116),Z4758,Z4758⟩⟩⟩,⟨⟨⟨Z519,Z4911,(R (R Z7786 u52 52) u116 116),Z519⟩,⟨(R u96 Z1446 96),Z5443,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,(R (R Z6579 u52 52) u116 116),Z2237,Z2237⟩,⟨Z3105,(R (R (R Z7242 u52 52) u74 74) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z761,Z5065,Z761,Z761⟩,⟨(R u32 Z1576 32),Z5646,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z6787 u52 52) u68 68) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7380,Z3337,Z3337⟩⟩,⟨⟨Z1104,Z5160,Z1104,Z1104⟩,⟨Z1871,(R Z6022 u68 68),Z1871,Z1871⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6923 u70 70),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3776,(R Z7501 u82 82),Z3776,Z3776⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5330,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z6330,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),(R (R (R Z7089 u52 52) u82 82) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4778,(R (R Z7637 u52 52) u116 116),Z4778,Z4778⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z4805,(R (R Z7675 u52 52) u116 116),Z262⟩,⟨Z1360,Z5368,Z1360,Z1360⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6391 u82 82),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2979,Z7155,Z2979,Z2979⟩⟩,⟨⟨Z590,Z4945,Z7824,Z590⟩,⟨Z1489,Z5486,Z1489,Z1489⟩,⟨(R u112 Z2280 112),Z6646,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3154,(R (R (R Z7280 u52 52) u74 74) u116 116),Z3154,Z3154⟩⟩,⟨⟨Z894,Z5091,Z894,Z894⟩,⟨(R u32 Z1633 32),Z5724,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),(R Z6822 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3467,(R Z7410 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z1173 u55 55),Z5211,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1948,(R Z6114 u82 82),Z1948,Z1948⟩,⟨(R u113 Z2726 113),(R Z6973 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3880,(R Z7534 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z334,Z4837,Z7710,Z334⟩,⟨Z1395,Z5392,Z1395,Z1395⟩,⟨(R u98 Z2179 98),Z6438,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7199 u74 74),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4982,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1513,Z5552,Z1513,Z1513⟩,⟨Z2312,Z6706,Z2312,Z2312⟩,⟨Z3194,(R (R (R Z7314 u52 52) u82 82) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5118,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1657 96),Z5818,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R Z6855 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3618,Z7458,Z3618,Z3618⟩⟩,⟨⟨(R u32 Z1203 32),Z5262,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1995,(R Z6186 u74 74),Z1995,Z1995⟩,⟨(R u119 Z2816 119),(R Z7009 u70 70),(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z4744,(R (R (R Z7554 u52 52) u82 82) u116 116),Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4878,Z7769,(R Z403 u70 70)⟩,⟨Z1413,Z5423,Z1413,Z1413⟩,⟨Z2224,Z6506,Z2224,Z2224⟩,⟨Z3050,(R (R (R Z7221 u52 52) u74 74) u116 116),Z3050,Z3050⟩⟩,⟨⟨Z724,Z5032,Z724,Z724⟩,⟨(R u96 Z1547 96),Z5618,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,(R (R Z6757 u68 68) u74 74),Z2339,Z2339⟩,⟨Z3264,Z7350,Z3264,Z3264⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5144,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z5974 u68 68) u82 82),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),(R Z6881 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3724,Z7487,Z3724,Z3724⟩⟩,⟨⟨(R u96 Z1247 96),Z5313,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,Z6262,Z2021,Z2021⟩,⟨(R u119 Z2836 119),(R Z7036 u70 70),(R u119 Z2836 119),(R u119 Z2836 119)⟩,⟨Z4762,Z7605,Z4762,Z4762⟩⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4917,Z7796,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1456 96),Z5449,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z6598,Z2241,Z2241⟩,⟨Z3121,(R Z7258 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z767,Z5069,Z767,Z767⟩,⟨(R u32 Z1581 32),Z5673,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),(R (R Z6793 u68 68) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R (R Z7385 u52 52) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z1121,Z5171,Z1121,Z1121⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6045 u70 70) u82 82),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R Z6933 u70 70),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩,⟨Z3830,(R (R (R Z7506 u52 52) u82 82) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z1310,Z5339,Z1310,Z1310⟩,⟨(R u112 Z2070 112),(R Z6349 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),Z7107,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4786,Z7642,Z4786,Z4786⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4810,Z7680,(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1371,Z5375,Z1371,Z1371⟩,⟨Z2140,(R Z6395 u82 82),Z2140,Z2140⟩,⟨Z2991,(R (R Z7160 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z618,Z4953,Z7832,Z618⟩,⟨Z1499,Z5493,Z1499,Z1499⟩,⟨(R u112 Z2287 112),Z6652,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,(R Z7286 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5095,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u96 Z1645 96),Z5743,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),(R Z6827 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3543,(R (R Z7417 u52 52) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u119 Z1181 119),Z5217,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u98 Z1955 98),Z6134,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u50 Z2752 50),(R Z6977 u70 70),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3884,(R Z7539 u82 82),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4850,Z7715,(R (R Z347 u67 67) u69 69)⟩,⟨Z1399,Z5397,Z1399,Z1399⟩,⟨Z2200,Z6458,Z2200,Z2200⟩,⟨Z3029,(R (R Z7203 u74 74) u82 82),Z3029,Z3029⟩⟩,⟨⟨Z671,Z4992,Z671,Z671⟩,⟨Z1517,Z5576,Z1517,Z1517⟩,⟨Z2318,(R (R Z6722 u68 68) u70 70),Z2318,Z2318⟩,⟨Z3207,(R Z7319 u82 82),Z3207,Z3207⟩⟩,⟨⟨Z992,Z5122,Z992,Z992⟩,⟨(R u98 (R u66 Z1756 66) 98),Z5848,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u48 Z2461 48),(R Z6860 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3656,(R (R Z7468 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u32 Z1215 32),Z5266,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2006 119),(R Z6202 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2821 119),(R Z7014 u70 70),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z4750,(R Z7559 u82 82),Z4750,Z4750⟩⟩⟩,⟨⟨⟨Z475,Z4888,Z7775,Z475⟩,⟨(R u32 Z1425 32),Z5432,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,(R (R Z6512 u52 52) u116 116),Z2228,Z2228⟩,⟨(R Z3078 u52 52),(R (R (R Z7232 u52 52) u74 74) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z738,Z5043,Z738,Z738⟩,⟨(R u96 Z1557 96),Z5625,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,(R (R Z6763 u68 68) u74 74),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7365,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1090 u81 81),Z5149,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1825,(R Z5994 u68 68),Z1825,Z1825⟩,⟨(R u112 Z2482 112),(R Z6894 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3741,(R Z7492 u82 82),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5317,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2032 48),Z6290,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2864 u55 55),(R (R (R Z7047 u52 52) u74 74) u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z4766,(R (R Z7618 u52 52) u116 116),Z4766,Z4766⟩⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z4924,Z7802,(R (R Z559 u67 67) u73 73)⟩,⟨Z1471,Z5458,Z1471,Z1471⟩,⟨(R u48 Z2249 48),(R (R Z6606 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7263 u74 74),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z773,Z5073,Z773,Z773⟩,⟨(R u96 Z1601 96),Z5686,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R (R Z6798 u68 68) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,Z7390,Z3434,Z3434⟩⟩,⟨⟨(R Z1143 u82 82),Z5179,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1905,(R Z6066 u70 70),Z1905,Z1905⟩,⟨(R u113 Z2615 113),(R (R Z6950 u70 70) u82 82),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3860,(R Z7511 u82 82),Z3860,Z3860⟩⟩,⟨⟨Z1316,Z5344,Z1316,Z1316⟩,⟨(R u112 Z2076 112),(R Z6354 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2937 113),Z7115,(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z4791,Z7657,Z4791,Z4791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4798,Z7666,Z160⟩,⟨Z1330,Z5354,Z1330,Z1330⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6370 u82 82),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2958,Z7127,Z2958,Z2958⟩⟩,⟨⟨Z565,Z4937,Z7809,Z565⟩,⟨Z1480,Z5474,Z1480,Z1480⟩,⟨(R u48 Z2260 48),Z6624,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R Z7269 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5080,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z5704,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R (R Z6804 u68 68) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,(R Z7400 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z1148,Z5185,Z1148,Z1148⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6082 u70 70),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),(R (R Z6956 u70 70) u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3873,(R Z7517 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z309,Z4819,(R (R Z7699 u52 52) u116 116),Z309⟩,⟨Z1380,Z5382,Z1380,Z1380⟩,⟨(R Z2162 u34 34),Z6406,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2998 u114 114),Z7170,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4961,(R (R Z7841 u52 52) u116 116),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1504,Z5516,Z1504,Z1504⟩,⟨Z2304,(R (R Z6667 u52 52) u116 116),Z2304,Z2304⟩,⟨Z3180,Z7302,Z3180,Z3180⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5104,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1650 96),Z5772,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6833 u52 52) u68 68) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3575,(R (R Z7438 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z1188,Z5247,Z1188,Z1188⟩,⟨(R Z1974 u70 70),Z6158,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2776,(R Z6990 u70 70),Z2776,Z2776⟩,⟨Z4735,(R Z7545 u82 82),Z4735,Z4735⟩⟩⟩,⟨⟨⟨Z353,Z4867,(R (R Z7721 u52 52) u116 116),Z353⟩,⟨Z1404,Z5406,Z1404,Z1404⟩,⟨Z2207,(R (R Z6472 u52 52) u116 116),Z2207,Z2207⟩,⟨Z3038,(R (R (R (R Z7209 u52 52) u74 74) u82 82) u116 116),Z3038,Z3038⟩⟩,⟨⟨Z680,Z5013,Z680,Z680⟩,⟨(R u32 Z1523 32),Z5597,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2330,(R Z6746 u68 68),Z2330,Z2330⟩,⟨(R Z3235 u55 55),Z7338,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5133,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5951,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),(R Z6868 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3684,(R (R Z7476 u52 52) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u96 Z1235 96),Z5287,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,(R Z6222 u74 74),Z2014,Z2014⟩,⟨(R u119 Z2829 119),(R (R (R Z7022 u52 52) u70 70) u116 116),(R u119 Z2829 119),(R u119 Z2829 119)⟩,⟨Z4755,(R (R Z7572 u52 52) u116 116),Z4755,Z4755⟩⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4908,(R (R Z7782 u52 52) u116 116),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),Z5437,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2233,Z6574,Z2233,Z2233⟩,⟨Z3101,(R Z7239 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z747,Z5061,Z747,Z747⟩,⟨(R u32 Z1573 32),Z5637,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R Z6777 u68 68),Z2348,Z2348⟩,⟨Z3331,Z7375,Z3331,Z3331⟩⟩,⟨⟨Z1098,Z5157,Z1098,Z1098⟩,⟨(R u98 Z1845 98),(R (R (R Z6006 u52 52) u68 68) u116 116),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z6911 u52 52) u70 70) u74 74) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3762,(R Z7498 u82 82),Z3762,Z3762⟩⟩,⟨⟨Z1293,Z5322,Z1293,Z1293⟩,⟨(R u48 Z2048 48),Z6318,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2876 119),(R Z7068 u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z4775,Z7634,Z4775,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4802,Z7671,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R (R Z1354 u74 74) u82 82),Z5364,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2121,(R (R (R Z6380 u52 52) u82 82) u116 116),Z2121,Z2121⟩,⟨(R u50 Z2966 50),Z7147,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z579,Z4942,(R (R Z7820 u52 52) u116 116),Z579⟩,⟨Z1485,Z5481,Z1485,Z1485⟩,⟨(R u112 Z2274 112),Z6634,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3151,(R Z7275 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5086,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5717,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R Z6813 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,(R (R (R Z7405 u52 52) u82 82) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z1160,Z5202,Z1160,Z1160⟩,⟨Z1933,(R Z6102 u74 74),Z1933,Z1933⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6962 u70 70),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3877,(R Z7531 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4831,(R (R Z7706 u52 52) u116 116),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1389,Z5389,Z1389,Z1389⟩,⟨Z2168,Z6424,Z2168,Z2168⟩,⟨Z3009,(R Z7187 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z647,Z4979,Z7848,Z647⟩,⟨Z1510,Z5531,Z1510,Z1510⟩,⟨Z2308,Z6682,Z2308,Z2308⟩,⟨Z3189,(R Z7311 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R Z984 u81 81),Z5115,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1654 96),Z5802,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6850 u52 52) u68 68) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3615,Z7454,Z3615,Z3615⟩⟩,⟨⟨(R u119 Z1193 119),Z5259,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1988,(R (R Z6178 u74 74) u82 82),Z1988,Z1988⟩,⟨(R Z2783 u114 114),(R Z7006 u70 70),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z4741,(R Z7550 u82 82),Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z378,Z4873,Z7726,Z378⟩,⟨Z1408,Z5420,Z1408,Z1408⟩,⟨Z2217,Z6498,Z2217,Z2217⟩,⟨Z3047,(R (R Z7214 u74 74) u82 82),Z3047,Z3047⟩⟩,⟨⟨Z697,Z5019,Z697,Z697⟩,⟨(R u32 Z1534 32),Z5607,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,(R (R Z6752 u68 68) u74 74),Z2335,Z2335⟩,⟨(R u119 Z3251 119),Z7346,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1044,Z5141,Z1044,Z1044⟩,⟨Z1799,(R (R Z5962 u68 68) u74 74),Z1799,Z1799⟩,⟨(R u112 Z2475 112),(R (R (R Z6873 u52 52) u68 68) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3715,Z7481,Z3715,Z3715⟩⟩,⟨⟨(R u96 Z1242 96),Z5304,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,Z6234,Z2018,Z2018⟩,⟨(R u119 Z2833 119),(R Z7028 u70 70),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z4759,(R (R Z7599 u52 52) u116 116),Z4759,Z4759⟩⟩⟩,⟨⟨⟨Z522,Z4912,Z7788,Z522⟩,⟨(R u96 Z1450 96),Z5446,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,(R (R Z6580 u52 52) u116 116),Z2238,Z2238⟩,⟨Z3108,(R Z7243 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z763,Z5066,Z763,Z763⟩,⟨(R u32 Z1578 32),Z5658,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z6790 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,Z7381,Z3339,Z3339⟩⟩,⟨⟨Z1105,Z5164,Z1105,Z1105⟩,⟨Z1873,(R Z6026 u68 68),Z1873,Z1873⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6924 u70 70),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3778,(R Z7503 u82 82),Z3778,Z3778⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5332,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6338,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),(R Z7093 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4779,Z7638,Z4779,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z4806,(R (R Z7676 u52 52) u116 116),Z263⟩,⟨Z1362,Z5372,Z1362,Z1362⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6392 u82 82),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2984,Z7156,Z2984,Z2984⟩⟩,⟨⟨Z591,Z4946,Z7825,Z591⟩,⟨Z1490,Z5487,Z1490,Z1490⟩,⟨(R u112 Z2281 112),Z6647,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3155,(R (R (R Z7281 u52 52) u74 74) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u50 Z896 50),Z5092,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1642 32),Z5725,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z6823 u52 52) u68 68) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,Z7411,Z3528,Z3528⟩⟩,⟨⟨Z1175,Z5213,Z1175,Z1175⟩,⟨(R Z1950 u34 34),Z6118,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2734,(R Z6974 u70 70),Z2734,Z2734⟩,⟨Z3881,(R Z7536 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z335,Z4839,Z7711,Z335⟩,⟨Z1396,Z5393,Z1396,Z1396⟩,⟨(R Z2185 u74 74),Z6442,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7200 u74 74),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z668 u69 69),Z4985,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1514,Z5558,Z1514,Z1514⟩,⟨Z2313,Z6710,Z2313,Z2313⟩,⟨Z3202,(R Z7315 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z989,Z5119,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5822,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R Z6856 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3619,Z7459,Z3619,Z3619⟩⟩,⟨⟨(R u32 Z1206 32),Z5263,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2001 u55 55),(R Z6188 u74 74),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2818 119),(R (R (R Z7010 u52 52) u70 70) u116 116),(R u119 Z2818 119),(R u119 Z2818 119)⟩,⟨Z4745,(R (R (R Z7555 u52 52) u82 82) u116 116),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4883,(R (R Z7770 u52 52) u116 116),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1414 32),Z5424,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2225,(R (R Z6509 u52 52) u116 116),Z2225,Z2225⟩,⟨Z3051,(R Z7224 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z735,Z5038,Z735,Z735⟩,⟨(R u96 Z1548 96),Z5619,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,(R (R (R (R Z6758 u52 52) u68 68) u74 74) u116 116),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7351,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1070,Z5145,Z1070,Z1070⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z5978 u68 68),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),(R Z6882 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3733,Z7488,Z3733,Z3733⟩⟩,⟨⟨Z1250,Z5314,Z1250,Z1250⟩,⟨(R u119 Z2022 119),(R (R Z6270 u52 52) u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2837 119),(R Z7041 u74 74),(R u119 Z2837 119),(R u119 Z2837 119)⟩,⟨Z4763,(R (R Z7606 u52 52) u116 116),Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4920,(R (R Z7797 u52 52) u116 116),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),Z5453,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z7259 u52 52) u74 74) u116 116),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z768,Z5070,Z768,Z768⟩,⟨(R u32 Z1582 32),Z5674,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),(R (R Z6794 u68 68) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R (R Z7386 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z1125,Z5173,Z1125,Z1125⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6050 u70 70),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6946 u70 70) u82 82),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3831,(R Z7507 u82 82),Z3831,Z3831⟩⟩,⟨⟨Z1312,Z5340,Z1312,Z1312⟩,⟨(R u112 Z2071 112),(R Z6350 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z7111,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4787,Z7653,Z4787,Z4787⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4812,Z7685,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1374,Z5376,Z1374,Z1374⟩,⟨Z2143,(R Z6398 u82 82),Z2143,Z2143⟩,⟨(R Z2993 u114 114),(R (R Z7161 u52 52) u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z621,Z4956,(R (R Z7834 u52 52) u116 116),Z621⟩,⟨Z1500,Z5494,Z1500,Z1500⟩,⟨Z2295,(R (R Z6656 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3163,(R Z7290 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z936,Z5096,Z936,Z936⟩,⟨(R u96 Z1646 96),Z5744,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),(R Z6828 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3564,(R (R Z7428 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u119 Z1184 119),Z5230,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u98 Z1956 98),Z6138,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2762,(R Z6979 u70 70),Z2762,Z2762⟩,⟨Z3885,(R (R (R Z7540 u52 52) u82 82) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4851,Z7716,(R (R Z348 u67 67) u69 69)⟩,⟨Z1400,Z5398,Z1400,Z1400⟩,⟨Z2201,Z6462,Z2201,Z2201⟩,⟨Z3031,(R (R Z7204 u74 74) u82 82),Z3031,Z3031⟩⟩,⟨⟨Z676,Z4995,Z676,Z676⟩,⟨Z1518,Z5585,Z1518,Z1518⟩,⟨Z2319,(R (R Z6724 u68 68) u70 70),Z2319,Z2319⟩,⟨Z3208,Z7325,Z3208,Z3208⟩⟩,⟨⟨Z995,Z5126,Z995,Z995⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z5879 u70 70),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2462 48),(R Z6861 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3658,Z7469,Z3658,Z3658⟩⟩,⟨⟨(R u32 Z1218 32),Z5267,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,(R Z6206 u74 74),Z2007,Z2007⟩,⟨(R u119 Z2822 119),(R (R (R Z7016 u52 52) u70 70) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z4751,(R Z7560 u82 82),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z478,Z4897,(R (R Z7776 u52 52) u116 116),Z478⟩,⟨(R u32 Z1426 32),Z5433,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z6524,Z2229,Z2229⟩,⟨Z3081,(R Z7233 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z739,Z5052,Z739,Z739⟩,⟨(R u96 Z1558 96),Z5626,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,(R (R Z6765 u68 68) u82 82),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7369,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5150,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1827,(R Z5998 u68 68),Z1827,Z1827⟩,⟨(R u112 Z2483 112),(R (R (R Z6895 u52 52) u70 70) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3758,(R Z7493 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5318,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2035 48),(R Z6294 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7048 u74 74),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,⟨Z4767,(R (R Z7620 u52 52) u116 116),Z4767,Z4767⟩⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z4926,(R (R Z7803 u52 52) u116 116),(R (R Z560 u67 67) u73 73)⟩,⟨Z1474,Z5459,Z1474,Z1474⟩,⟨(R u48 Z2253 48),(R (R Z6607 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3133,(R Z7264 u74 74),Z3133,Z3133⟩⟩,⟨⟨Z774,Z5075,Z774,Z774⟩,⟨(R u96 Z1602 96),Z5692,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R (R Z6799 u68 68) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7395,Z3436,Z3436⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5181,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1911,(R Z6070 u70 70),Z1911,Z1911⟩,⟨(R u113 Z2616 113),(R (R Z6951 u70 70) u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3861,(R Z7513 u82 82),Z3861,Z3861⟩⟩,⟨⟨Z1317,Z5345,Z1317,Z1317⟩,⟨Z2083,(R Z6358 u82 82),Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z7117,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4792,(R (R Z7661 u52 52) u116 116),Z4792,Z4792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4799,(R (R Z7667 u52 52) u116 116),Z161⟩,⟨Z1333,Z5355,Z1333,Z1333⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R Z6377 u52 52) u82 82) u116 116),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2959,(R (R Z7139 u52 52) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z567,Z4938,Z7811,Z567⟩,⟨Z1482,Z5475,Z1482,Z1482⟩,⟨(R u48 Z2261 48),Z6626,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3144,(R Z7270 u74 74),Z3144,Z3144⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5081,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z5706,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R (R Z6805 u68 68) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R Z7402 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z1149,Z5186,Z1149,Z1149⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6090 u70 70),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2714 113),(R (R Z6957 u70 70) u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3874,(R Z7519 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z310,Z4828,Z7702,Z310⟩,⟨Z1382,Z5383,Z1382,Z1382⟩,⟨(R u98 Z2164 98),Z6414,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2999,(R (R Z7174 u74 74) u82 82),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4964,(R (R Z7842 u52 52) u116 116),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1505,Z5520,Z1505,Z1505⟩,⟨Z2305,(R (R Z6668 u52 52) u116 116),Z2305,Z2305⟩,⟨Z3181,Z7305,Z3181,Z3181⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5106,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1651 96),Z5796,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),(R Z6836 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3589,Z7441,Z3589,Z3589⟩⟩,⟨⟨(R u119 Z1190 119),Z5252,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨Z2780,(R Z7002 u70 70),Z2780,Z2780⟩,⟨Z4736,(R (R (R Z7546 u52 52) u82 82) u116 116),Z4736,Z4736⟩⟩⟩,⟨⟨⟨Z354,Z4868,(R (R Z7722 u52 52) u116 116),Z354⟩,⟨Z1405,Z5411,Z1405,Z1405⟩,⟨Z2209,Z6474,Z2209,Z2209⟩,⟨Z3044,(R (R Z7210 u74 74) u82 82),Z3044,Z3044⟩⟩,⟨⟨Z681,Z5014,Z681,Z681⟩,⟨(R u32 Z1530 32),Z5599,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2332,(R (R Z6748 u68 68) u74 74),Z2332,Z2332⟩,⟨(R Z3236 u55 55),Z7340,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5137,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z5954 u68 68) u70 70),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2472 112),(R (R (R Z6869 u52 52) u68 68) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3708,(R (R Z7477 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u96 Z1236 96),Z5293,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2015 119),(R Z6224 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2830 119),(R (R (R Z7024 u52 52) u70 70) u116 116),(R u119 Z2830 119),(R u119 Z2830 119)⟩,⟨Z4756,Z7579,Z4756,Z4756⟩⟩⟩,⟨⟨⟨Z512,Z4909,(R (R Z7784 u52 52) u116 116),Z512⟩,⟨(R u96 Z1444 96),Z5438,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,(R (R Z6577 u52 52) u116 116),Z2235,Z2235⟩,⟨(R Z3103 u116 116),(R Z7240 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z748,Z5062,Z748,Z748⟩,⟨(R u32 Z1574 32),Z5638,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6781 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,(R (R Z7377 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z1101,Z5158,Z1101,Z1101⟩,⟨(R u98 Z1846 98),(R (R (R Z6007 u52 52) u68 68) u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2512 113),(R (R Z6918 u70 70) u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3763,(R Z7499 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5326,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z6322,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2882,(R (R Z7076 u52 52) u116 116),Z2882,Z2882⟩,⟨Z4776,Z7635,Z4776,Z4776⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4803,Z7672,(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R Z1355 u82 82),Z5365,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2130 u97 97),(R Z6381 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2973,Z7149,Z2973,Z2973⟩⟩,⟨⟨Z580,Z4943,(R (R Z7821 u52 52) u116 116),Z580⟩,⟨Z1486,Z5482,Z1486,Z1486⟩,⟨(R u112 Z2275 112),Z6642,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3152,(R Z7277 u74 74),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5088,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5718,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z6820 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3463,(R Z7408 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z1162,Z5203,Z1162,Z1162⟩,⟨Z1934,Z6106,Z1934,Z1934⟩,⟨(R u113 Z2724 113),(R Z6963 u70 70),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3878,(R Z7532 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4832,Z7707,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1390,Z5390,Z1390,Z1390⟩,⟨(R u98 Z2170 98),(R (R Z6426 u52 52) u116 116),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3018,(R (R Z7188 u74 74) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z660,Z4980,Z7852,Z660⟩,⟨Z1511,Z5537,Z1511,Z1511⟩,⟨Z2310,Z6686,Z2310,Z2310⟩,⟨Z3191,(R Z7312 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5116,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z5806,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),(R Z6851 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3616,(R (R Z7455 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z1195,Z5260,Z1195,Z1195⟩,⟨Z1990,(R (R Z6180 u74 74) u82 82),Z1990,Z1990⟩,⟨(R Z2785 u114 114),(R Z7007 u70 70),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z4742,(R Z7551 u82 82),Z4742,Z4742⟩⟩⟩,⟨⟨⟨Z379,Z4875,Z7731,Z379⟩,⟨Z1409,Z5421,Z1409,Z1409⟩,⟨Z2218,Z6500,Z2218,Z2218⟩,⟨Z3048,(R Z7215 u74 74),Z3048,Z3048⟩⟩,⟨⟨(R Z721 u70 70),Z5027,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1535 32),Z5610,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,(R (R Z6753 u68 68) u74 74),Z2337,Z2337⟩,⟨(R u119 Z3252 119),(R (R Z7347 u52 52) u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5142,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1808,(R Z5966 u68 68),Z1808,Z1808⟩,⟨(R u112 Z2476 112),(R Z6875 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3716,Z7482,Z3716,Z3716⟩⟩,⟨⟨(R u96 Z1244 96),Z5305,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2019 119),Z6242,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2834 119),(R Z7034 u70 70),(R u119 Z2834 119),(R u119 Z2834 119)⟩,⟨Z4760,Z7600,Z4760,Z4760⟩⟩⟩,⟨⟨⟨Z531,Z4915,Z7790,Z531⟩,⟨(R u96 Z1451 96),Z5447,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2239,Z6582,Z2239,Z2239⟩,⟨Z3109,(R Z7247 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z764,Z5067,Z764,Z764⟩,⟨(R u32 Z1579 32),Z5662,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),(R Z6791 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,Z7382,Z3394,Z3394⟩⟩,⟨⟨Z1114,Z5167,Z1114,Z1114⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6030 u70 70),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6930 u70 70),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3826,(R Z7504 u82 82),Z3826,Z3826⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5333,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6342,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),(R Z7094 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4784,Z7640,Z4784,Z4784⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z4807,(R (R Z7677 u52 52) u116 116),Z267⟩,⟨Z1364,Z5373,Z1364,Z1364⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6393 u82 82),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2985,Z7157,Z2985,Z2985⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4948,Z7826,(R (R Z613 u68 68) u74 74)⟩,⟨Z1497,Z5488,Z1497,Z1497⟩,⟨(R u112 Z2285 112),Z6648,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3156,(R (R (R Z7282 u52 52) u74 74) u116 116),Z3156,Z3156⟩⟩,⟨⟨(R u50 Z898 50),Z5093,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1643 96),Z5733,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),(R Z6824 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3531,Z7414,Z3531,Z3531⟩⟩,⟨⟨Z1177,Z5214,Z1177,Z1177⟩,⟨(R u98 Z1951 98),Z6122,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u50 Z2745 50),(R Z6975 u70 70),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3882,(R Z7537 u82 82),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z336,Z4840,(R (R Z7712 u52 52) u116 116),Z336⟩,⟨Z1397,Z5395,Z1397,Z1397⟩,⟨Z2189,Z6446,Z2189,Z2189⟩,⟨Z3026,(R Z7201 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4986,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1515,Z5571,Z1515,Z1515⟩,⟨Z2314,Z6712,Z2314,Z2314⟩,⟨Z3205,(R Z7317 u82 82),Z3205,Z3205⟩⟩,⟨⟨Z990,Z5120,Z990,Z990⟩,⟨(R u98 Z1749 98),Z5831,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2457 48),(R (R (R Z6857 u52 52) u68 68) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3620,Z7460,Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1209 32),Z5264,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2002 u55 55),(R Z6190 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2819 119),(R Z7011 u70 70),(R u119 Z2819 119),(R u119 Z2819 119)⟩,⟨Z4746,(R (R (R Z7556 u52 52) u82 82) u116 116),Z4746,Z4746⟩⟩⟩,⟨⟨⟨Z471,Z4885,Z7771,Z471⟩,⟨(R u32 Z1419 32),Z5430,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,(R (R Z6510 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3052,(R Z7230 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z736,Z5041,Z736,Z736⟩,⟨(R u96 Z1549 96),Z5620,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,(R (R Z6761 u68 68) u74 74),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7352,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1083,Z5146,Z1083,Z1083⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z5982 u68 68),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),(R Z6883 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3735,(R Z7489 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z1254,Z5315,Z1254,Z1254⟩,⟨(R u119 Z2023 119),(R (R Z6272 u52 52) u116 116),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2838 119),(R Z7042 u74 74),(R u119 Z2838 119),(R u119 Z2838 119)⟩,⟨Z4764,(R (R Z7612 u52 52) u116 116),Z4764,Z4764⟩⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4921,Z7800,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),Z5456,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6603,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7260 u74 74),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z771,Z5071,Z771,Z771⟩,⟨(R u96 Z1599 96),Z5675,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R (R Z6795 u68 68) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R (R Z7387 u52 52) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z1130,Z5177,Z1130,Z1130⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6054 u70 70),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6947 u70 70) u82 82),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3832,(R Z7509 u82 82),Z3832,Z3832⟩⟩,⟨⟨Z1313,Z5342,Z1313,Z1313⟩,⟨(R u112 Z2073 112),(R Z6351 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2934 113),(R (R Z7112 u52 52) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4789,(R (R Z7654 u52 52) u116 116),Z4789,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4813,Z7686,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1375,Z5378,Z1375,Z1375⟩,⟨Z2146,(R Z6400 u82 82),Z2146,Z2146⟩,⟨(R Z2994 u114 114),(R (R Z7162 u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z622,Z4957,(R (R Z7835 u52 52) u116 116),Z622⟩,⟨Z1501,Z5498,Z1501,Z1501⟩,⟨Z2300,(R (R Z6662 u52 52) u116 116),Z2300,Z2300⟩,⟨Z3165,(R Z7292 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z941,Z5097,Z941,Z941⟩,⟨(R u96 Z1647 96),Z5745,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),(R Z6830 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3566,Z7431,Z3566,Z3566⟩⟩,⟨⟨Z1185,Z5235,Z1185,Z1185⟩,⟨Z1958,Z6142,Z1958,Z1958⟩,⟨Z2768,(R Z6983 u70 70),Z2768,Z2768⟩,⟨Z3886,(R Z7541 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4852,Z7717,(R (R Z349 u67 67) u69 69)⟩,⟨Z1401,Z5401,Z1401,Z1401⟩,⟨Z2203,Z6466,Z2203,Z2203⟩,⟨Z3032,(R (R Z7206 u74 74) u82 82),Z3032,Z3032⟩⟩,⟨⟨Z677,Z5001,Z677,Z677⟩,⟨(R u32 Z1520 32),Z5587,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,(R (R (R (R Z6725 u52 52) u68 68) u70 70) u116 116),Z2326,Z2326⟩,⟨Z3210,(R (R Z7326 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5127,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1765,Z5883,Z1765,Z1765⟩,⟨(R u48 Z2463 48),(R (R (R Z6863 u52 52) u68 68) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3672,Z7471,Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1221 32),Z5272,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2009 119),(R Z6207 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2823 119),(R Z7017 u70 70),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z4752,(R Z7564 u82 82),Z4752,Z4752⟩⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4904,Z7777,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1430 32),Z5434,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,Z6526,Z2230,Z2230⟩,⟨Z3094,(R Z7235 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z740,Z5058,Z740,Z740⟩,⟨(R u96 Z1559 96),Z5627,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,(R Z6768 u68 68),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7371 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5151,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6001 u68 68),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u112 Z2484 112),(R Z6896 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3759,(R Z7494 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5319,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2039 48),Z6298,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2866 u52 52),(R Z7050 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z4768,(R (R Z7621 u52 52) u116 116),Z4768,Z4768⟩⟩⟩,⟨⟨⟨(R Z561 u73 73),Z4929,(R (R Z7805 u52 52) u116 116),(R Z561 u73 73)⟩,⟨Z1475,Z5463,Z1475,Z1475⟩,⟨(R u48 Z2254 48),(R (R Z6608 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3134,(R Z7265 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z775,Z5077,Z775,Z775⟩,⟨(R u96 Z1603 96),Z5693,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R (R (R (R Z6800 u52 52) u68 68) u82 82) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7397,Z3437,Z3437⟩⟩,⟨⟨(R Z1145 u70 70),Z5182,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1918 u97 97),(R Z6074 u70 70),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2617 113),(R (R Z6952 u70 70) u82 82),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3862,(R Z7514 u82 82),Z3862,Z3862⟩⟩,⟨⟨Z1327,Z5346,Z1327,Z1327⟩,⟨Z2084,(R Z6365 u82 82),Z2084,Z2084⟩,⟨Z2942,(R (R Z7122 u52 52) u116 116),Z2942,Z2942⟩,⟨Z4793,Z7662,Z4793,Z4793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27623 ok27623)
