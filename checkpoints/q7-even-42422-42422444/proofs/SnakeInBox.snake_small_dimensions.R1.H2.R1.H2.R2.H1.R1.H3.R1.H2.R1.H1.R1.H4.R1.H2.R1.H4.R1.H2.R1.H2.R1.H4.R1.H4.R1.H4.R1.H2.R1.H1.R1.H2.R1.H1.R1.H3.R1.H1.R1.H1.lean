import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s11395 : Store4 := (node (node (node (node (node (lf 90117) (lf 114912724082885) (lf 107761266884616) (lf 90117)) (node (lf 927837191354310794) (lf 14564368585) (lf 97866601611286) (lf 927837191354310794)) (node (lf 1491118) (lf 136355549839528) (lf 1491118) (lf 1491118)) (node (lf 12685107381) (lf 3244301) (lf 12685107381) (lf 12685107381))) (node (node (lf 13221601413) (lf 13893197967) (lf 134149546344456) (lf 13221601413)) (node (lf 47832447000599) (lf 138003407855819) (lf 1458226) (lf 47832447000599)) (node (lf 104465417232526) (lf 132506990543024) (lf 104465417232526) (lf 104465417232526)) (node (lf 17114325151) (lf 3178821) (lf 17114325151) (lf 17114325151))) (node (node (lf 1812045835) (lf 185823505580115) (lf 97865930522636) (lf 1812045835)) (node (lf 50029859676187) (lf 14967038159) (lf 129756465823826) (lf 50029859676187)) (node (lf 102816619602099) (lf 16309215415) (lf 102816619602099) (lf 102816619602099)) (node (lf 1026937276696404100) (lf 3408225) (lf 1026937276696404100) (lf 1026937276696404100))) (node (node (lf 112710479126669) (lf 1761367) (lf 7231799294908138962958) (lf 112710479126669)) (node (lf 87421577519247) (lf 1990891) (lf 9224434976534976888868) (lf 87421577519247)) (node (lf 12282388631) (lf 2072701) (lf 12282388631) (lf 12282388631)) (node (lf 1486237360290627659) (lf 8043591149838238384156) (lf 1486237360290627659) (lf 1486237360290627659)))) (node (node (node (lf 1204363) (lf 112713566560397) (lf 137448081276936) (lf 1204363)) (node (lf 936845489248256140) (lf 1794139) (lf 129752439291926) (lf 936845489248256140)) (node (lf 1384613) (lf 16846266603) (lf 1384613) (lf 1384613)) (node (lf 16980091061) (lf 3195163) (lf 16980091061) (lf 16980091061))) (node (node (lf 1543577607) (lf 14027448525) (lf 9224173752363426136072) (lf 1543577607)) (node (lf 10256777044239291965446) (lf 8389369885) (lf 1933420) (lf 10256777044239291965446)) (node (lf 16174686383) (lf 1990867) (lf 16174686383) (lf 16174686383)) (node (lf 1548473) (lf 3342661) (lf 1548473) (lf 1548473))) (node (node (lf 5033385995) (lf 1089988771796639890) (lf 7231925394598193938444) (lf 5033385995)) (node (lf 10404369013426501156891) (lf 14966972575) (lf 97866601611286) (lf 10404369013426501156891)) (node (lf 1089973376620322962) (lf 139654621479094) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1753288) (lf 3342709) (lf 1753288) (lf 1753288))) (node (node (lf 7527046280383705464964) (lf 1777879) (lf 90169483231246) (lf 7527046280383705464964)) (node (lf 999903581552427150) (lf 1876165) (lf 111063828348996) (lf 999903581552427150)) (node (lf 1499287) (lf 1139548160517701820) (lf 1499287) (lf 1499287)) (node (lf 120410416455883) (lf 7822230229749414133804) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 2483101701) (lf 130306960629957) (lf 9002704737087451774984) (lf 2483101701)) (node (lf 12013723795) (lf 67626072629275) (lf 97866870046746) (lf 12013723795)) (node (lf 1417261) (lf 1941613) (lf 1417261) (lf 1417261)) (node (lf 12819325103) (lf 3178789) (lf 12819325103) (lf 12819325103))) (node (node (lf 110510650499205) (lf 14027432137) (lf 78074720927756) (lf 110510650499205)) (node (lf 963870386419859607) (lf 14832853149) (lf 115460666966066) (lf 963870386419859607)) (node (lf 11879653521) (lf 2007157) (lf 11879653521) (lf 11879653521)) (node (lf 1613893) (lf 3293515) (lf 1613893) (lf 1613893))) (node (node (lf 10403045515) (lf 134705007206611) (lf 90169483231246) (lf 10403045515)) (node (lf 8043618171440365453450) (lf 1827033) (lf 107762474844186) (lf 8043618171440365453450)) (node (lf 846777897163571364) (lf 16712114393) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564270277) (lf 3244411) (lf 14564270277) (lf 14564270277))) (node (node (lf 1171471) (lf 1761491) (lf 134149948997646) (lf 1171471)) (node (lf 1315079681447600132) (lf 16443547845) (lf 134153975529546) (lf 1315079681447600132)) (node (lf 12416524441) (lf 3195139) (lf 12416524441) (lf 12416524441)) (node (lf 1053955576194228362) (lf 8855364999165921312826) (lf 1053955576194228362) (lf 1053955576194228362)))) (node (node (node (lf 9463472261) (lf 5302214671) (lf 97865662087176) (lf 9463472261)) (node (lf 14161436819) (lf 138003542139035) (lf 107763145932836) (lf 14161436819)) (node (lf 1062952877763625100) (lf 1040497) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12819292319) (lf 3277107) (lf 12819292319) (lf 12819292319))) (node (node (lf 900812294652502148) (lf 16174948497) (lf 129751768203276) (lf 900812294652502148)) (node (lf 972878684850667656) (lf 16980353229) (lf 115461874925636) (lf 972878684850667656)) (node (lf 1378133375436881971) (lf 9298276040563618513076) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1459212463857246212) (lf 3277139) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 81000834017446539126980612) (lf 1098999269854716114) (lf 115458251046926) (lf 81000834017446539126980612)) (node (lf 121506572230797) (lf 1777873) (lf 129753378816036) (lf 121506572230797)) (node (lf 1098981675520925860) (lf 140204713140459) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1646729) (lf 6862900447727854010392) (lf 1646729) (lf 1646729))) (node (node (lf 113811198828687) (lf 14564384981) (lf 8707809036785230168078) (lf 113811198828687)) (node (lf 1026919682362613892) (lf 15369576617) (lf 9224434997425697816650) (lf 1026919682362613892)) (node (lf 138001528610971) (lf 3318163) (lf 138001528610971) (lf 138001528610971)) (node (lf 59928551710789) (lf 82472499068936) (lf 59928551710789) (lf 59928551710789))))) (node (node (node (node (lf 141837671120900) (lf 114912724082829) (lf 111059801817096) (lf 141837671120900)) (node (lf 1187857) (lf 16711885001) (lf 107762206408726) (lf 1187857)) (node (lf 1384489) (lf 131956697792680) (lf 1384489) (lf 1384489)) (node (lf 12685107373) (lf 3211535) (lf 12685107373) (lf 12685107373))) (node (node (lf 13221798021) (lf 14966972559) (lf 137448081276936) (lf 13221798021)) (node (lf 30238650327047) (lf 9224371956933029675162) (lf 1605700) (lf 30238650327047)) (node (lf 11879702701) (lf 2007283) (lf 11879702701) (lf 11879702701)) (node (lf 1564861) (lf 3227973) (lf 1564861) (lf 1564861))) (node (node (lf 5033271307) (lf 185823505596499) (lf 115458116829196) (lf 5033271307)) (node (lf 50031738724379) (lf 17114587351) (lf 134154512400466) (lf 50031738724379)) (node (lf 100617462112403) (lf 139654621708502) (lf 100617462112403) (lf 100617462112403)) (node (lf 1026937276964839556) (lf 3285391) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 112711552966797) (lf 48934106587159) (lf 8707556835206096961550) (lf 112711552966797)) (node (lf 999886538786652302) (lf 16242262244) (lf 107764085456946) (lf 999886538786652302)) (node (lf 1499315) (lf 68727732084845) (lf 1499315) (lf 1499315)) (node (lf 1486230763086635018) (lf 6862999530218191224862) (lf 1486230763086635018) (lf 1486230763086635018)))) (node (node (node (lf 9799024772) (lf 130306960629963) (lf 6567716504954852261896) (lf 9799024772)) (node (lf 936845489248256136) (lf 67626072694859) (lf 134150485868566) (lf 936845489248256136)) (node (lf 1450153) (lf 15906726091) (lf 1450153) (lf 1450153)) (node (lf 12684992669) (lf 3244315) (lf 12684992669) (lf 12684992669))) (node (node (lf 1543626759) (lf 14027448521) (lf 7453367386077380771848) (lf 1543626759)) (node (lf 118209782161559) (lf 14832853205) (lf 1998964) (lf 118209782161559)) (node (lf 11879686313) (lf 1990835) (lf 11879686313) (lf 11879686313)) (node (lf 1548465) (lf 3162443) (lf 1548465) (lf 1548465))) (node (node (lf 9597722763) (lf 1089990970954113170) (lf 9224173754562449391628) (lf 9597722763)) (node (lf 10404369013426501148682) (lf 17114587295) (lf 107762206408726) (lf 10404369013426501148682)) (node (lf 1482805) (lf 139654218825910) (lf 1482805) (lf 1482805)) (node (lf 1753294) (lf 3252619) (lf 1753294) (lf 1753294))) (node (node (lf 7527046286980976582794) (lf 14564384919) (lf 97866064740366) (lf 7527046286980976582794)) (node (lf 1351717) (lf 1876133) (lf 137452107808836) (lf 1351717)) (node (lf 12416639157) (lf 2089087) (lf 12416639157) (lf 12416639157)) (node (lf 129207314800843) (lf 7896044232040197341236) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 4630585349) (lf 130306960629901) (lf 90169080578056) (lf 4630585349)) (node (lf 14161207443) (lf 138003542139091) (lf 129752707727386) (lf 14161207443)) (node (lf 59926403915789) (lf 68727060930605) (lf 59926403915789) (lf 59926403915789)) (node (lf 12819325087) (lf 3309861) (lf 12819325087) (lf 12819325087))) (node (node (lf 92919001325701) (lf 14027432081) (lf 90169349013516) (lf 92919001325701)) (node (lf 963870386419851410) (lf 14832804045) (lf 129754318340146) (lf 963870386419851410)) (node (lf 16174686377) (lf 1675407238955171892) (lf 16174686377) (lf 16174686377)) (node (lf 1459212463857270853) (lf 3342667) (lf 1459212463857270853) (lf 1459212463857270853))) (node (node (lf 13624270987) (lf 134704738771141) (lf 1163278) (lf 13624270987)) (node (lf 1286173) (lf 1827025) (lf 111061009776666) (lf 1286173)) (node (lf 1098981675520925874) (lf 13946306041455445753914) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1646789) (lf 3277179) (lf 1646789) (lf 1646789))) (node (node (lf 81605370723245044522893318) (lf 14430134423) (lf 137448483930126) (lf 81605370723245044522893318)) (node (lf 99517145063557) (lf 16175112393) (lf 137452510462026) (lf 99517145063557)) (node (lf 1531963) (lf 3227907) (lf 1531963) (lf 1531963)) (node (lf 1053962173263995018) (lf 8043735281518988918842) (lf 1053962173263995018) (lf 1053962173263995018)))) (node (node (node (lf 11074084997) (lf 14027448523) (lf 107761266884616) (lf 11074084997)) (node (lf 945853788618670227) (lf 138003676356819) (lf 115459727441956) (lf 945853788618670227)) (node (lf 1433647) (lf 925743) (lf 1433647) (lf 1433647)) (node (lf 17114325175) (lf 3309875) (lf 17114325175) (lf 17114325175))) (node (node (lf 900812294652559497) (lf 1728595) (lf 134149814779916) (lf 900812294652559497)) (node (lf 118759605084296) (lf 14967070935) (lf 137452107808836) (lf 118759605084296)) (node (lf 168228903354419) (lf 9150688575524852891828) (lf 168228903354419) (lf 168228903354419)) (node (lf 112713432342661) (lf 3293523) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 86321394720901) (lf 1098997070630109380) (lf 129751902421006) (lf 86321394720901)) (node (lf 121508719730843) (lf 122060556402896) (lf 134151425392676) (lf 121508719730843)) (node (lf 1499191) (lf 140204578791643) (lf 1499191) (lf 1499191)) (node (lf 14027399365) (lf 6862999526919656341528) (lf 14027399365) (lf 14027399365))) (node (node (lf 783713206245908618) (lf 14564384969) (lf 84672461881366) (lf 783713206245908618)) (node (lf 12282355881) (lf 16174882985) (lf 9224471026222716846154) (lf 12282355881)) (node (lf 1126003273486450842) (lf 3326211) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 42336231399437) (lf 90169080578056) (lf 42336231399437) (lf 42336231399437))))) (node (node (node (node (lf 1138821) (lf 121509793849541) (lf 129751499767816) (lf 1138821)) (node (lf 9346855575561) (lf 14564270233) (lf 111060741341206) (lf 9346855575561)) (node (lf 11879653541) (lf 136354744303784) (lf 11879653541) (lf 11879653541)) (node (lf 12685058221) (lf 3244303) (lf 12685058221) (lf 12685058221))) (node (node (lf 882795696314450053) (lf 999913480378728590) (lf 7231925392399170682888) (lf 882795696314450053)) (node (lf 47832447049751) (lf 9224362949183415074970) (lf 1654858) (lf 47832447049751)) (node (lf 11879702697) (lf 16846332147) (lf 11879702697) (lf 11879702697)) (node (lf 1564857) (lf 3260741) (lf 1564857) (lf 1564857))) (node (node (lf 1812062219) (lf 120410953392339) (lf 134149814779916) (lf 1812062219)) (node (lf 50031738740763) (lf 14967038111) (lf 134156257230956) (lf 50031738740763)) (node (lf 1089973376620331187) (lf 139654621708470) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14430101705) (lf 3277173) (lf 14430101705) (lf 14430101705))) (node (node (lf 6346382602072256233604) (lf 52232641470487) (lf 9002704740385986658318) (lf 6346382602072256233604)) (node (lf 999903581552459926) (lf 1941733) (lf 129754318340146) (lf 999903581552459926)) (node (lf 12819292311) (lf 139105067245789) (lf 12819292311) (lf 12819292311)) (node (lf 1486237360156401674) (lf 8043591150937750011934) (lf 1486237360156401674) (lf 1486237360156401674)))) (node (node (node (lf 1089541) (lf 121509793849485) (lf 7231799291609604079624) (lf 1089541)) (node (lf 936845489248239752) (lf 50033349713947) (lf 90170288537626) (lf 936845489248239752)) (node (lf 1515689) (lf 16846250187) (lf 1515689) (lf 1515689)) (node (lf 9298010295745849426076) (lf 3326235) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 1122313) (lf 16174948559) (lf 9224254817156718952456) (lf 1122313)) (node (lf 118209782210711) (lf 14832853197) (lf 2048122) (lf 118209782210711)) (node (lf 11879686289) (lf 16846315731) (lf 11879686289) (lf 11879686289)) (node (lf 1515697) (lf 3244363) (lf 1515697) (lf 1515697))) (node (node (lf 10403029131) (lf 1744981) (lf 82472901722126) (lf 10403029131)) (node (lf 120407060603027) (lf 1585318752055656528) (lf 129752439291926) (lf 120407060603027)) (node (lf 64324987412517) (lf 2040053) (lf 64324987412517) (lf 64324987412517)) (node (lf 1646665) (lf 3187075) (lf 1646665) (lf 1646665))) (node (node (lf 7527046286980775231620) (lf 14967038163) (lf 111060204470286) (lf 7527046286980775231620)) (node (lf 1315075283132653572) (lf 16443613413) (lf 115462277578826) (lf 1315075283132653572)) (node (lf 12416639129) (lf 140204511576254) (lf 12416639129) (lf 12416639129)) (node (lf 1053962173398221003) (lf 8043618184630142189620) (lf 1053962173398221003) (lf 1053962173398221003)))) (node (node (node (lf 4630618117) (lf 8707854109071898132676) (lf 9002749773083725561864) (lf 4630618117)) (node (lf 12013756563) (lf 138003542139083) (lf 1343524) (lf 12013756563)) (node (lf 1062952877965025444) (lf 68726792233005) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 17114325179) (lf 3326245) (lf 17114325179) (lf 17114325179))) (node (node (lf 110512261243017) (lf 16174948553) (lf 1146892) (lf 110512261243017)) (node (lf 118757524684936) (lf 16980353237) (lf 134152364916786) (lf 118757524684936)) (node (lf 16174686353) (lf 139104664330421) (lf 16174686353) (lf 16174686353)) (node (lf 1459208065542299652) (lf 3162451) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 13624369291) (lf 134705007206597) (lf 97866064740366) (lf 13624369291)) (node (lf 1279072875734867980) (lf 1810649) (lf 107763145932836) (lf 1279072875734867980)) (node (lf 1098979476296319140) (lf 1702428837122097210) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1712329) (lf 3342715) (lf 1712329) (lf 1712329))) (node (node (lf 113810124972175) (lf 1827031) (lf 8707664921597154050062) (lf 113810124972175)) (node (lf 1026919682631073957) (lf 16711983305) (lf 137453047332946) (lf 1026919682631073957)) (node (lf 67623924949019) (lf 3260675) (lf 67623924949019) (lf 67623924949019)) (node (lf 1053962173398212746) (lf 6051162634893771505672) (lf 1053962173398212746) (lf 1053962173398212746)))) (node (node (node (lf 13221568645) (lf 14027448463) (lf 115457848393736) (lf 13221568645)) (node (lf 1237015) (lf 138003676356811) (lf 129753378816036) (lf 1237015)) (node (lf 11879702671) (lf 1040463) (lf 11879702671) (lf 11879702671)) (node (lf 12819226783) (lf 3326259) (lf 12819226783) (lf 12819226783))) (node (node (lf 1138699) (lf 1522266157846528083) (lf 84671790792716) (lf 1138699)) (node (lf 1269787) (lf 14967070927) (lf 134153975529546) (lf 1269787)) (node (lf 168229171789875) (lf 16711868599) (lf 168229171789875) (lf 168229171789875)) (node (lf 1026937276964864197) (lf 3342675) (lf 1026937276964864197) (lf 1026937276964864197))) (node (node (lf 95117487743109) (lf 1098999269653364932) (lf 134149948997646) (lf 95117487743109)) (node (lf 120958896808090) (lf 1925349) (lf 137449960325156) (lf 120958896808090)) (node (lf 12416639127) (lf 140204578791611) (lf 12416639127) (lf 12416639127)) (node (lf 13490495625) (lf 6641539521041959993372) (lf 13490495625) (lf 13490495625))) (node (node (lf 927828394321764490) (lf 16711885015) (lf 90170020102166) (lf 927828394321764490)) (node (lf 1425576) (lf 16711753897) (lf 1425576) (lf 1425576)) (node (lf 1126004372998078618) (lf 3350935) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 59928551710733) (lf 1114120) (lf 59928551710733) (lf 59928551710733))))) (node (node (node (node (lf 1204357) (lf 130305886871749) (lf 134149546344456) (lf 1204357)) (node (lf 97316511015053) (lf 16711884953) (lf 115458787917846) (lf 97316511015053)) (node (lf 11342749833) (lf 136355549610152) (lf 11342749833) (lf 11342749833)) (node (lf 12685058205) (lf 3211543) (lf 12685058205) (lf 12685058205))) (node (node (lf 1006706695) (lf 5436448841) (lf 8707664918298619166728) (lf 1006706695)) (node (lf 47832446984199) (lf 9224371956382669815962) (lf 1720402) (lf 47832446984199)) (node (lf 11879702673) (lf 2056435) (lf 11879702673) (lf 11879702673)) (node (lf 1564849) (lf 3293509) (lf 1564849) (lf 1564849))) (node (node (lf 5033287691) (lf 1089990970954121427) (lf 137448349712396) (lf 5033287691)) (node (lf 10404224882845128286218) (lf 17114587343) (lf 137455329034356) (lf 10404224882845128286218)) (node (lf 1089971177462849682) (lf 136355683942582) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1687752) (lf 3309941) (lf 1687752) (lf 1687752))) (node (node (lf 7526974222789667537028) (lf 14564384979) (lf 9224065669270903930894) (lf 7526974222789667537028)) (node (lf 999903581552459918) (lf 2007269) (lf 134152364916786) (lf 999903581552459918)) (node (lf 1564855) (lf 139105067245757) (lf 1564855) (lf 1564855)) (node (lf 1486237360290619402) (lf 9372026940224896368670) (lf 1486237360290619402) (lf 1486237360290619402)))) (node (node (node (lf 872488965) (lf 130306155323533) (lf 9002686722688942260232) (lf 872488965)) (node (lf 10403111059) (lf 67626072694811) (lf 1261594) (lf 10403111059)) (node (lf 1384585) (lf 137454793089226) (lf 1384585) (lf 1384585)) (node (lf 12819325111) (lf 3391773) (lf 12819325111) (lf 12819325111))) (node (node (lf 79791760605864921497911300) (lf 14027448465) (lf 9003074032256896827400) (lf 79791760605864921497911300)) (node (lf 819742003801809042) (lf 16980353243) (lf 111062620389426) (lf 819742003801809042)) (node (lf 16174686381) (lf 16309182643) (lf 16174686381) (lf 16174686381)) (node (lf 104466222612656) (lf 3260747) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 13624254603) (lf 64327135158341) (lf 84671925010446) (lf 13624254603)) (node (lf 8043492070650799079562) (lf 1827037) (lf 137449020801046) (lf 8043492070650799079562)) (node (lf 134702859460773) (lf 2039993) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027399365) (lf 3219847) (lf 14027399365) (lf 14027399365))) (node (node (lf 7527046286980976582788) (lf 14967038163) (lf 115458251046926) (lf 7527046286980976582788)) (node (lf 1315079681179164676) (lf 15906676933) (lf 129755928952906) (lf 1315079681179164676)) (node (lf 12416622761) (lf 3162371) (lf 12416622761) (lf 12416622761)) (node (lf 981897982156300426) (lf 8855392017465150701620) (lf 981897982156300426) (lf 981897982156300426)))) (node (node (node (lf 4630814725) (lf 1695823) (lf 9224110701968642834440) (lf 4630814725)) (node (lf 14161240211) (lf 121510733373595) (lf 97867541135396) (lf 14161240211)) (node (lf 1062946280693858444) (lf 132507057873069) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12819292335) (lf 3227955) (lf 12819292335) (lf 12819292335))) (node (node (lf 900812294115631236) (lf 14027399313) (lf 97865930522636) (lf 900812294115631236)) (node (lf 118759605084310) (lf 14832803997) (lf 111063828348996) (lf 118759605084310)) (node (lf 1466419) (lf 9298276040563618513108) (lf 1466419) (lf 1466419)) (node (lf 1459212463588810756) (lf 3227987) (lf 1459212463588810756) (lf 1459212463588810756))) (node (node (lf 1155085) (lf 990910679573217476) (lf 111060204470286) (lf 1155085)) (node (lf 103914386186381) (lf 1810641) (lf 111061680865316) (lf 103914386186381)) (node (lf 1098981675319574692) (lf 1702429936633724986) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777865) (lf 3416479) (lf 1777865) (lf 1777865))) (node (node (lf 113811198713999) (lf 1761431) (lf 7748542316153569624078) (lf 113811198713999)) (node (lf 1026915284316102788) (lf 16711983273) (lf 9224254840246463135794) (lf 1026915284316102788)) (node (lf 138001394393243) (lf 3293443) (lf 138001394393243) (lf 138001394393243)) (node (lf 1679437) (lf 7231763262812585050120) (lf 1679437) (lf 1679437)))) (node (node (node (lf 11074117765) (lf 14966972619) (lf 129751499767816) (lf 11074117765)) (node (lf 47830836387863) (lf 122610245001371) (lf 134151425392676) (lf 47830836387863)) (node (lf 12819226767) (lf 1040431) (lf 12819226767) (lf 12819226767)) (node (lf 17114325167) (lf 3350935) (lf 17114325167) (lf 17114325167))) (node (node (lf 1006739467) (lf 185823237144659) (lf 9002704739286475030540) (lf 1006739467)) (node (lf 32437673631771) (lf 17114587355) (lf 137452510462026) (lf 32437673631771)) (node (lf 168229171806259) (lf 17114751159) (lf 168229171806259) (lf 168229171806259)) (node (lf 1026932878649892996) (lf 3318163) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 112709673787525) (lf 1098999269854716100) (lf 6567716508253387145230) (lf 112709673787525)) (node (lf 17044242358287) (lf 1990885) (lf 9224281854147646013476) (lf 17044242358287)) (node (lf 1515703) (lf 9298289549712696230074) (lf 1515703) (lf 1515703)) (node (lf 1663051) (lf 6862999529118679597084) (lf 1663051) (lf 1663051))) (node (node (lf 927837190414786698) (lf 14564384921) (lf 1228822) (lf 927837190414786698)) (node (lf 1491112) (lf 136355549839560) (lf 1491112) (lf 1491112)) (node (lf 8389107765) (lf 3211529) (lf 8389107765) (lf 8389107765)) (node (lf 59928551661581) (lf 97865662087176) (lf 59928551661581) (lf 59928551661581))))))
set_option maxRecDepth 524288 in
private def p11395 : Prog := (q (q (ReplayFast.packedGroup 6 0xdea2dbc4570ac6116a2bbc2ab05b5141e0ec81c888cf0a34024850685ab15dc0db425d8516119a12dc25d05aa096a2dac13f06ae056c1b5834a8b67083416d45b1829a14260ba828f0a11022602782dd03e2022403545a585a20a8a2cec24f08b90cbe144832e879f07c41dcc38703e90cbe0fb81f2862f0ee412042a7879e072a0b6c04f02d90a1618585a482f7013c2ce4123824605ea0bec30d02f906661758316815b06640564035850a00d20eec32f03b905860b085b102de0a9a2d8c16101220a9c0a4818102b10a9e0488146854b0a9c16782a4835b05a40804141835a06ac0a04089845e022c00c8088857f0afc1b643e184ee072205fc0bf07c10de60a68379047d16be02781f286bf0c9c1af45ad80560f322d5c32904e2092a2c3c2e7069a0bfa0e1c2e7069a0c020b6c2090042161c0f981c3037d02de08780ff00720c140b680b68b530a0416d45a7838e072c0e682610a210b1624f824f093102b605682c501c90956022837a84a7094c12a82da8b4b081c0f945a3839208ac0e545a1830a0542290c593051e1482156c1f3045207d210ac06b00ca0ab410a459f804e08641e6459d841207ba2cdc27103951416120850506a916660e982e90605165e1a683388b2b0b9c1a6830486bb0d741b64141828205420b7c16f02d603fa2c9c28f048504660ec81c6822f045c0d581188b070a3c1204281850209e40e4456d859e0b5c1124511847e14440db451d80a608840f842cb861a1472083c1650201006e083801b05d6157c07c8583034303fc0cb816b0ad9039e0d082cb01cd1646157836881e703cc07e4387838e072c15d83868a7703dc0c280f88a2b0b1c1b643ef845e022a0b8c171015d0e0e145838287d3043c07e43cf83e2071c1c3c27b0a750e0e0f38515048504ae0958183035d0c5e0848304850f144412041a9858a038a0bec2a103e502de14380b682f70c5c190412d84ee072a054c06d00ce04b4045407380560e0c1c38073079e02a2086c10d02be03fa0abc17b034605f20aac1570352055210ac02104290c4e1f7831307d1163e14682408b1b01240f3458b802e06d2285c28f0a151626029808087130114015838880bf017c0464587809e08240f843c580920f122c1c01b0b05161600b81b88b07041c07b45818a2208fa176c2ed05c5152e2a583a4847b143c1d3824f036e159411e400f807e003a2bfc1b1002e01ba2bec129064115ee090812501fd15e60ce80e6806b00d40b880ba824f049c0464577839a07222abc15b0aad15d60ad80fe8ae7042407f4571805615622b7c0e5010115b60c28123035d156e0138558866b0c9419a835e8893093c19941fd83fa07e422441b383660e8c1ca81e3042e156c0e5456b845a071a2b4c289048106ce0d981cd0392156e130855a8acf08fc2b2c1cd04c207222afc10901f9077604c8148838307740e0452782521552139c2730a4e0724115855e86e7004c01483728ac707e40dc455f8392157c0eb82928ab30dcc2ac839500b101be1fd8013093101ae037800500d5158617c80fc853707540e34003800606e202cc05903c50a4e149829b05b5157e196824a8abb0e840da455b847e0edc1da83950742078c02c81b28ab3000c0da4557829604ea2aac22d0641154e0f385150481154608580fc88c3009c2304535864a14d2280c1cb0392085c0e6850103c5153e0e781c68a9b074c0e341c1803a07022a5c50d048515260e981c88a8f07040df82790a8b0acc16d454385d20b8a27ec4fd03c5000e1d0800282f3009c1bb417782ee05e22a0c233011505e60bc81ae820b041407e453f83ce0f3e13083cb842e072a1e2c28d038e072410b826103ce14541cf437f842e0e540f3408580520dda02cc1cd042e071a007c027010a003c1b9837f00b10f0e0fe81e2873f0a34121437b873e0dea1cec39f07390e361cf838c87030f0c1e2437f87960e021b7c3cf06fd000e1b7800286f70dec001437186e2000a1c2c045070903ee07d830086eb0dd400143d387860f4a29ec0490522079a281c3570a0a090a1c2c0df005601cc0018503070904d611c8135011514ee11882ad05b502ae055816d04fd0eb617781be818f000c1d680c68a73013c0f7427f84fe02da29bc3230a6b0b9c171452f803a14ba299c32305c5142e0ba850a8a63014c005452f83ba06fa1dfc1b9077e03ba00cc019001514b6027800a8a57015400543bf87260e9e1df83a68a53090c1dcc00307720f0c1ba452784e6072a292c09700a2002a166c2c705b5035616680d487af0ac41e0c2bd05b5070e15e83c105560ab40e143c18456074416d438f864e0d0a166c2cd071e0f5c1e04387879e0e1a291c2410a43032c1db838b87960e2a28fc17509c5070617481c08a3b0c9c171451b86120b94171451986120b8a28bc1e50a2b0e541db4505876e0f461e583d087770cac171437987760ccc1bc83c6879b14140f3437386e6000a1d6c5030715012e02583cc86ef000c1bc83768713037c065807307120e0e1e78382872b0f2c1d6437d86fa0e52289c0210412070a288c3a10769142609e85090481143e1df83ba8a1b0f0c1dc450b848604fc284c3bb077e0e6a1e6c02100150e461e6839087330f0c1cc450783ca141600183ad0a070f2c1b9450189fa06d21d8c3bf076113fe0fc81e489fb0eac1d0c3cd0741) (q (ReplayFast.packedGroup 6 0xe1e04a848e853b05342084019803210c20d9c2eb03650a5616e823380120ee2001c233000507960fc81e483e307d414e829507d906ce0f881f903660e1c00b84a1012a07942474387892e100404a848c807300e428341f183e2005c24a41f1836607c41c383e30b4e1294110848f04aa114a1c3c2e7042907c604a84a083670bac0f881f9062a093c0d980010ac612541d38386887f032c052813e80e7046c03941e583ca0f141d581cd0ab90f6e0ec83c487af011c2b841f185d607c20fac1f507b607ca0f8c3d703e1104616e832f072107c609b81f087c70ef41d483e287af125412782d5802e018c1308387074e0b521c3c14d07210cbe00483a70a1e1614197824083e308ec04e81f1054f02f404d42558056095214fc34703ff066c28a41f185ba002418b830705ce0a7c0f883b908c907c614f807105ce0b740048311000e16fc0eb8411054e07a40f8821b07ae02a421f800f83fe003a0f4c1e9070d0a9e00481f503e6087c0fb8191001e10fa14fc2e705ba002418885bf0772101c22e81d708ae0a5c14f82db04360a9a22bc00903ea07cc0fb83db001e10ea0ebc1d708ab09a40e4400f8226003a1dcc51d04420ee2228c4850912062c199847a87df012414684fe83cb01240f242f985f202641f7440185ce0ba424f8499066707e419943ef85f2024c24043e588fe024c25343df8906024c25c43dd88fe023c24743d585d60b9424e43bf85d60efa18bc2eb062d0efe23e809309350ec6260809309110e96260809709250e8e287839086ff0b94277435f85ca0b9c262433380920a3428b824f0b1d0c5e173849e862b0b9c255430785ce12f2158c2b101260b9c24542f9890e024425842f785920392162c2e509650ac617384c284ff093c0c5426d80820dea101c1b10405097612784c4846707dc1de856903e508be0a684aa842b093c255420385ce0b120d5c1750a41062e245809109690336240808f0921022e2c0858480c7093c18a4061800e00242d781f100c608bc04580a903560334030406982d203fa031c0070012080c03480670316018a101c007001216bc0668066830b0e741ea4161877a09020a1c28d00920c5a09ac011080103be03b806681bb0674072406381ba018c077406181ba0184077c2b10b5d031613c8256803303bc17280188113084c16d4019803205f416f8089049a09c41244089803206c41018185030e06ac0d1817d0182052c16f833304da00e42bf808908a2048407e810305f20efc0e381f705ee0892044c191011101ae1bf81ca80330b94062801880b30e9c1d880590b1500660a18019009a00f4228801708da01ac0e481cb039a085c0db83a3072a078c0f383e503f20a34231406b88a2050c00c804d08da098400b83dd07be06dc2b183e5039a0f1423140398232043c07e80ff067a0c1a00cc0390286114400b816f05ba0064062815502b206ac0c38189030a060403581c90b46073404581b7042a0e941af80d10a1a11bc120846d051a0972035c2df030205240c281870356031400c8261067a0f7c09a81f705f201ac1f781c6807305bc004800702b200e428382328073001c004816f05be05540b0815904fe08cc087803887c7159c0db414388a205bc0a180c502b2068c0d583e3024215840e443ed809e064416d821b03e10fae0fc855887cb11e40fc8476826b005c1ef83dd03ee06dc03581cd02690f8e13081ab030e061404481f707bf16141eec3a50a1a08fc23743db843e0642032c0650a8201b201cc00703b200e2119c187030a08cc0d58187030a022c032420382de05620a1c16f000e013c0aa8159028606ac0c3818501fe01b4032810f0406022a0bec09902a903be0be80ee87970f2c2c6417d836205f406242f7845e01aa168c2df01fe040408582f70242099e0cf8344846701b41198064831f063c0d74191840616ca0b8c10f01fd03162ce84588187063c0c840c185be05c205fc0c1017e0f7406183e4817f031405f40c187be0fb406083e282e3099c140824882bb05740b880fe8323064408042cf859e0b4412f409f87d60f8c04f83da889f019c0c5806886670924227824a860f0714199830681df03bc0d8817c860f07142aa8306889f0aac12f438184ce075c0e4417d85be09c40e481cb0b460bd40eb83470686059c1638515044a013c0be820d0542097c1234135826a0c1a1b5c19f06d90cce094830686270dac1a242f381321702077c0ef08b104ae1be839d06f103be077845c81e3005c2b181f90752170c1df40ef825611440d8825b089e1154172801708ae0ea41d2837d073a14341c080ef01e208fc19981030222098407f81c902b60bcc09d831308e9115e00b85b688ab053422a444f85ca005c16f845708b6158c1d2850d04820a342de844e825704ac22e42ad829a0de2095c451009e0b7409583a50a1a090411f828904c207cc0fa82ad0392083410f85c583ae0b6a095c2e5009e005c16e8585036e07dc0e685af03e2072410d826108b604ac18a845482570b7c0b1810d04d205140a3810101fe0f5c0c88007025601b22e1c39d0b85079614681e487230e4c1cd83798b8603ba18ac14d002e08fc1bc83b507220e8407883150b09170e0818575027517060b181468b7f141c0ec8119021e086c07e80ff0afa0cf418345bd82c602540a345bb8b720ef41cf45b98092) (ReplayFast.packedGroup 6 0x241bd83e304ba03ee08883ce81df020401480410226000c171832301f603bc252812d808e114a077c4a50006010417183230102027409b809b022600a407d81d701b3010c145800305c60c8c10a85a70482085c11183b7076a0e541d081e1036e07dc0e681c90682001c00484350202036407740fb81f60dec25e811b849e0f8a089c00305c60c9c25641118436087c16d820b052e07ca07dc28b01af0dec06b404181020104035c017002601aa075c40303b2141c0878305067a03fa06bc529076614fa020c04101020274001800701a702dc1fe40ad806e000c00380b7080901ae04e8003000e02dc07383fa808302040b780fb061602b40eb809d026e026c07582e1000606c408684a5051601ac0218047086a114c218804101ae019410a822f01a502b607d8003015a12b2035c0290a520dcc130806a81f700dc25440d7800e00242d080d702a103c60ec840881db093c2d840d387460902040c08107ba02f40ff40c7869a0332058c28b0486140c1db8395063a079a056c3270a31025614580470b3d023e14582170aa50206047803480e704042bd81a3034a030c0cf8145068a0d340ac4065869a09fc19c82b504ad01661628536806f00dc02c80990941016602c8081094e00dc048800305c605bc00b83110546129419580090772027405e846b079e011401580df042e087c1b88073070a038c08d831b063e042c0324081894e0b8402c803702de005c15184a5061a12b4048808102c603fc08082b1024a0484229819f04aa0d2c1de80b081030c3417080bd02de005c1888003010211ac12a83bd0b06093c09684e681231284048847e81030c44001808080b308f401bc003006e0b8c19481b5041e0162032c55502020cfc1f3405981e201c201bc2e1036a03c40b7801700e200dc13881c9039601640e684a503d608841238453049a0b5201bc0f100e20b840da809509da0c3427a8175017a05bc00b83110006001c0048037083a00a4040846f008a037c1bb837100e6031c1c981030216034c07681110226019422140818012088415881c703960cf4056829d010215f407d409581e201c40da83110006001c04a803708390c0e11081ca836b0f94078c0f103690b560db8255075106d600182e306460c9c0b78303036a0b5418a824f029a0d8c19783c708910c5600182e3064612aa16ac2d509790c0e26382d5849e0b520dac28b036904b618682c5025a026a16ac2d502dd0b4e0c881c685470a340da40f181e205bc00b83110006129418684ad0546169c16284ab029a0d8c09583c908910a8e18682e10622000c004824d042a0b1413f834d066e06241b48591054503c600181b5051607e40b782d3011603c4130814b029a12b425582e1069a0e3c1ac833885a70c0c00181b505160c4410a84ad03ae06441a682d3038a0b1c1c74303836a0a2c0e381cb04f609d4169c24d05c2000c10a84ad069a075419b836505b506d60fc816f002e0b4c10b81e107560ebc1d0850d036a159412142d3838e072c0e682610a96162a162c2e103220d340e2829f853e0d0a0c8c34d0b0e0c14099855480c3064403042b1820203fc1108431023e071c1b682fd068902a615b80a8855b0d340ad831285470ae40f7429d85ae0b4c11882a303dd0a56191827f869a0cea11ec387094108e6191834d0685083e05e809d03ff04dc04d41e9800e039a01bc1d9021e03f41818037047215f20d9c1d5064106860c882db03170a5c0f740b783b202da0b7c003000e039c24a415382de06ba07cc0f90a76054a073c55f021203e40d080f68147032c051813e819b0d1c1a181ff03950256009802907d500d601a81ad00f204b4164857880b307e40248500803305d426e40038032016400180cd0122025423d400380b2006417c80bd01ce024417282e704fe114414a844d008a000c01385bf07f1039e02c82c5017a016400c82f905ce062c19984af052a039c02c801905f20b9c13f818b066612bc14a831108be0114001802703d101e6096803500f206b2073c2df04ee00d40b480e6800706cc00b82dd00120dec00141e98b7e102a0d9c05900320bac23e8091092d016600c805907b902260cf851480b302240d981e9002e053402c828d047a0e420f4c089036607a419983d483d300641df41b381120c5c00b81b303ca0d7a0d9c0190561039e073834a816309842c94089894a01641758495002e0c54127829c80b300641f2403582d209dc1f080ff006a02c200cc2eb00321252020c20f0111006600c809903d1006625081b3062a016419880eb055a0114020804900320a541bf42ad862a0164156802905ca00e420f42ad829a005c22e41f586fa0e7415641b380b206cc17283a480e3129c04b848e80b30c5403880eb066207a404b848f00b201040248019052a129202cc14d002e07d40fc8059072107d603881f5094907a60d984a680e30f5c015814d002e06cc038804508b901c60388311029a005c16e8009094e025c22e803f09a610f41c081e888bb0ddc1c8445985b60a4c128824688af13f42c541f5852a114a0f4c5bf03ea07a4030407381fe03f40ad807287d701241f542238446087416d443184ea088c0e543d7802e07e41eb41b385ca06ca208c0a70275035e06b806c87db0a341f64401851a01241bd83ed877a0ecc1e5c39f04c20f2a0d9c1b30951))) (q (q (ReplayFast.packedGroup 6 0x46413c82b30582044416d4143869a0b9c191829f038a0642083c1fb08ad03a60838165033a02ba067c0cf01d20342060c2df0182092a09fc27d039104ee15e8224826f086402385ac82670ba40de412d86a20b6a074c19301d104a6289809b02f5048e141822b05b5034e0a684c6811305a413b81cb0392040407f82fd01a602241a4411387f60ffc0a68406822308a40ed81be820b0b040df82290a8d03d6186811e8183072c15e85a3049203042bb40ed840e0bbc07640f18556095c13885a30782072a076c1d3037903ae00e853081cf0cb412340df84e2152206ac32d0a35034e1938346818b010c1e1402f818a00ba038c2eb00e1033610383ac8197074c1f040c9864e146a062c36f06e102f607f8125020102e615b8258816305ac0c740ad823a0412053c2ab0b4a096203dc07b05ee01fa052c197025206ba051c10905d603d4091855e81430aac12280c481370aac13c82bb05b5022e1608224810307542b582fe80d708240df404d809a0682031c32d08b10166115829c809f0b9c089404586520bca01ec32506120bb2009c1d90609003e17580e680030004193803d05ce003c00b80130a36011402c8412801f00f41738001064e003c02780630a36011420f4063869a0b9c024802900d616ec0a1839b04c209341a3855704fd013e173828d03f20fbc0698467075e09341cc850d04fe0e7c0a5841080830d34173810f01fa070c0278304807b0004193800f0082003400b80130a3600e40318415007a039a020c001001e0104014840080830c9c28d80390082018e199841e80830794217403d85d60f6c20a4001801e0204031800d00020b9c01e808a8003003c031800d0102000426383330082022e07384dc8003003c031801300020f140ec84068103005c031c063078a0fb40ec85b90052108a031c28d009205d41f6838d073a028c2dc403d85ce0a3401e404185d60b94270400182ea01241278001016100f6020824d05ce05d4053400f807a003c2524059869a157c08481990386013e0ea857c808b04640ec8190802b04ac1f1400f861a0b2c17582e705ca00e408f81d705a2056c00780150406016200ac0150026011402783f480b30f8c12a8468801f0c3408f8039002e01641f1824f00c6013c0074063861a047c0f8800e80b30e7412a813b029a11c2022c30d002a0112007c35f08e211140078420808b004c0f883f480830d341918175051e160c28483b7077a052c1e8839d022604fc1b0815b06260d4a01ec041007a0b9417382eb00b213ec26f84f900c60984022405985ce0bac16e84c7008a093c130808a808b0b7c0e482f50199010601e82e7017a04dc11d8041054a055c022824f060d01160ba828f047606c412d83f2808305d414782e505ce0bac16e80bd013a04dc01c811f03ae043404080b902ae01042ce804501be06ac06583d9071602841cb813e80830004045403d814a09341278041007a13ec191834d0a6609fc04d810d01d606240b381af021603f409481c2807b131c191834d0a6609fc04d830b01d6052c0c482d300b20da40ad8591057204ec0f7839b007a01ac0784041814a093c126828f02ea010425e80a7864609fc04d814b06c204f40c283548083093c05382610606141c05b8041001a005c00980e7082901060ba828f08e201140208420814f05d4147824f017a04dc121850b0a060edc1de815b06320f441ce8355027a0c7418f836102960e24089815708e208840e383f105f603fa052c0ed014a000425f40a584c20004052800d002e004c28380e7082d029613081cb07c6088412a847280030994131828f02ea160c2848505076e0ed41de817f07160e841ce813f014e029405685230192000415481b9036e089c06a40ed81da04b40848111097d04b609982e1097e08fc1db83d1051e05d42858357055a04b2099c53709e604b628484d7029a13c2076c0ed021212b4088c5750a1503b611f83bd073a04b418580ed069a0b4c0e68111003204fc0ad80ea81db0c2c076801909ba0a3c28284d906c6136a076c23f077a005c0888255039a03b40e3822108e503b607684710442071a096c537011708fc1db83d10116006426e828f06ae0c7418f838908d2047e02983b8811708fc1de8017011609540fb811f0a3a11ca08fc0ed0a3a11c2089c3230b2d044600b851081f70c2c27240f789b20c2c26b40ef82ce047c08040eb85c204041a2834705860daa06cc30502660c82069c2870ac5031e1858536815b0054136409b86460d3419b4091847602440638037000612a404d84a4812303640248091013a000c00380ad01a50366016823c818f0244016809d054e08f205bc323018d02b6146801300520dcc2dc8395077a0f2a04dc30b077502460168090811f011c1bb4085802e093c0fa83e2810306a4071821f039501c608480f680cb0c8c032402d8102027409b82a7005a01c2035c013010901860fd8558808300a41b983750a520e2c1cc843e805b020403581d70082020404e8137013600b403080fb01590186089800305c60c8c030808f025a03aa047c00305c60c8c089806103ae03640754061813a000c00380eb00c2093c05b840680c3023c2d3402d83ae020404e81370136000c02082e3064600b401480ef0222018407dc00901f50186119803704ba116c2d3803f043e018421c4111806e) (ReplayFast.packedGroup 6 0xc42c481ef00b6017407882af021a018c010817a803308840e3830300a614c421880670442071c181827b013a00640268024801b0034005401d80660072034c32301420522003c063014208e2001c22100a6000c003808c80cf05040dd818b0261007607081690166057405d4003803a000c0754061804e018202ac05500ca05040e981530a9a049c10f80cb027e0b6c0668101052e04cc05c80ce80cb026c142815901d9018e086817e806705a40d6806900c602f401980e901c20482031c16900d200cc057402b87ee00ac0d3406186f60ef41d981d30a921534130821700c1010e021843480c308fc0f1824d03ee04ca024c017008e156a022c027011d00e60eb810d00120c8c05b834d00ca0d140408151030e02c409881810556034201bc14b033100be00484a6802b005c10a8014802707640e48171067a004a00cc50703b2046401c8170802b08bc00a4009812601141388303094a059404c8271039202a40b5859b065200bc14f810b069e0bf407c804504e2166c194802f02ca02640b58525042e123c00484c902ea133a004c009008a09c40b58525091e141c0b280df0b360ca4017810b070202d404c8217009201bc0e481cd086203bc0728019006e0a4404b83cc806f018427b401982aa055c0ba8037013e030c00c8107032100de06984dc80130114138830302d614940b281c90b360ca4017829f05fa0d3c05482e3061e10c40948009042603bc01d80fd035e01dc227402f82ca06140b2823b024a00bc06a8117008a09c40b58525091e01240b283810862168c031809902aa037c283806f0252039c15a82b7049a0ca405482e30392073400480ef007604340d7818d02e605140ad806700da00a403a8139084a00dc0cf407587360e9c0db841a80db059404c859b042e0dec1bb83b3073612a40f1813903f9019e022827102d6149424780490a0e059406f806f070210c42d1806301aa02642cd82170226048c014837b07660314254402f808a09c40b58525091e01240b283810862168c031809902aa037c06a850700de166c073816d02520adc14981c9039a0024033806d010601d40438077022a060c05f811300fe00a4017810301f901ae06d80d08077047403580fc8073043c1f480ab0075004e01c801281ef0c2c08f40618852112c0148060807701dc01d409780521062022c18901be011404b409d84360a6a04bc13b012e05942718037000603ec04e40938126059204bc09702760594001809301ee00dc19482e30616122207bc23b07bd027619482e2812f053404b84d502ca000c01b832901ee0b8a04bc13b012e0594001803706520b8c18584a8812f04bc09d809d02ca000c04b819504e20ca42cd810505c607ac0ab824704a20adc268817d045e02fa09dc13b025f04bc0b28003065a05341718309034105be0b784a280df04d4037413b81be04ea0bac2910a7a05d41d7839907a616d20c4c16b001d05360a6819a80ff037c0c484cb0312035403f84cc829b0e040ef80df04e2166c0e485a30ada0534073823904bd04960d182f880d70494035419b81be066a09dc271065204ea0cdc32903be09c409dc59b0b46042c09d819b0449069e230840c834b08742a741a382a60f7c01b802d01aa0ec2048c09109450686274803709dd067e0648426833b074c1e2412f865a0c341718003025d04d600b8134833709bc1678246825f0a842d5412d823a1542009c10f0025042e13880b680ff00dc0b24005800a01fa080c34d06460ba42a4812d0102043413a810b0202094c0c0412d8a9a152416081d305e203f42cc83050a4e08b40968253042206f2080c12f035e099c080407b8656058c03d419983ae01920bfc18102a2063a0b2c32902c905b61148544827b05d409e414d84560b32073c29301cd04161948105053d00860aa818c800f001c010852c828f0b5c16c8259039e06f4114854e826309d40a6412783a60ba406c408d80fa023409381a70add0336102817e81370c2c07682070282026c14281ed000a071406641298b4617140e440c389d6147c26840c1864a0d9c19c40a9800609c4060407b8186051a018c031046e0232035c1a700f5001e001800700120824289806b025214e42978281039e088410f80a905b504a6001816d03d604a2001c2e9000501ee098807a8327064c1f6419783a211520cac1a901c60b240e54193802200a42dc403985ca00e2001c003094505261a68239068e066c15f40c3818605220c8c43d088205d4223417b823a04bc0bd40b382d202ca032c2e700c904fe141813e820f010c083405f8462017a035c02100d5063e17382948313024c139416b865205aa0c2c2eb03d106061a6832305ce0cdc0c4829482a7001c03f40d981b20bfa0a6c26905b5048e0918436808b01140b18152825f059c0af81ae824710ec0a68432820b09c410f8123039103760d7812f038501fe0e9810480fb01f406e807e82f300440bc405f8062017a011c023001d05fe10082da82a7030c0ee41418436153a061c181018602f40a940b1828202c2082c2e9039204140e3411b86f6046a0bdc0ef017a06ba0b7c00d001e15fa05dc0af04d602ea094c1cb0a9e04a20b5c00702cb09c4125824902b3072c2d182bd055616a20a2c2e103960d2c163819506b902c60c080b082230c140d98300803b007428381c10a5e)) (q (ReplayFast.packedGroup 4 0x128c004802d013a00540018435016e018c063813100d2050c106853880070ff40048057007e00940bc852b073600dc001400d811200aa002c00502020032002c009000e0504174800503a615242a680cb00aa019406c821f01c609f406681010266055405380b902ae08bc05f848e801b002417485490a9a051c045400789421254006802f0026006422984a3094a0ff400a8007007a12a200cc013005e114c25283fd008e0044030400d801a002418684a7094614d400a400d861a0c9c2a1400783f20122001c4ad027a123a000c003019200bc0068091003201ec250807b092a01e40068003002a11fc0038001091d0066251800d805e054c0d280030862065c16d80ef01ea04b4002810d035e0034247819d0949003614c817700d5002e02184a4800f03bc028812d021a01041a682e7001606bc0bb80c100de0d9c0c3800d01a20d6c003400d849a04b4086804f02ee052c19a812b05120582001c4a7001a0244001400d82a6000a005c0ef025a04340c081ae800700bc03d84950006004c005848f006a12941fe819308fd002e250805100160074077843106da000c009800d092a129425683fd08fe0a2c01480d70086012c251801505ce00e2001c53100a6088418181c704f600640ab8059006a10c40778131007601f4072800300be) (ReplayFast.packedGroup 3 0x48001094e0224011801b05d6042400780030ae611fc0b784a307fa007c2558029086a046c01f800b08a603dc18180ad067a0442001c009000204240e180ff0b2a14dc11a815f02ce028c0a780dd014a03cc03840018002000c195816300e5000e24a84a108a6001400b8003000e00340088013012a00ba009c003094900460138017005e021425f8047008a0dec1c9839b07c60de4126814b031e131a006c01700260034201802f008e0864145808501120e0c09b8261016e103a006c013081100160028003005e004c003800d002212ec04a84b6801b10ac21680470516003409a80d68007004c0178005000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11395 : (runProg 5 (evenMask 217) (s11395,get4 s11395 0) p11395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u16 := (R (R (R (R Z6185 u10 10) u21 21) u74 74) u85 85)
  have u80 := (R (R (R (R Z6186 u10 10) u21 21) u74 74) u85 85)
  have u64 := (R (R (R (R Z6187 u10 10) u21 21) u74 74) u85 85)
  have u128 := (R (R (R (R Z6188 u10 10) u21 21) u74 74) u85 85)
  have u55 := (R (R (R (R (R Z7234 u10 10) u21 21) u74 74) u85 85) u119 119)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u83 := (R (R (R (R (R Z7215 u10 10) u19 19) u21 21) u74 74) u85 85)
  have u99 := (R (R (R (R (R Z7229 u10 10) u21 21) u35 35) u74 74) u85 85)
  have u123 := (R (R (R (R (R Z7236 u10 10) u21 21) u59 59) u74 74) u85 85)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s11395 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1951,(R (R Z6754 u10 10) u74 74),(R u1 Z4 1)⟩,⟨(R Z352 u67 67),(R u112 Z2279 112),(R (R Z7177 u10 10) u74 74),(R Z352 u67 67)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u116 (R Z2676 u115 115) 116),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1546 96),Z3375,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u99 Z2016 99),(R (R Z6826 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z522,Z2338,(R (R (R (R Z7227 u10 10) u21 21) u74 74) u85 85),Z522⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z2890 u119 119) u128 128),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u96 Z1608 96),Z3632,(R u96 Z1608 96),(R u96 Z1608 96)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6971 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z622,(R u112 Z2432 112),(R (R Z7273 u10 10) u74 74),Z622⟩,⟨Z1281,(R u123 Z3041 123),Z1281,Z1281⟩,⟨(R Z1762 u97 97),Z3759,(R Z1762 u97 97),(R Z1762 u97 97)⟩⟩,⟨⟨Z288,Z2189,Z7058,Z288⟩,⟨Z761,(R u113 Z2515 113),Z7560,Z761⟩,⟨(R u83 Z1400 83),Z3158,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5122,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1957,(R (R Z6763 u10 10) u74 74),(R u65 Z28 65)⟩,⟨(R Z403 u80 80),Z2295,(R (R Z7183 u10 10) u74 74),(R Z403 u80 80)⟩,⟨(R u116 (R u83 Z1019 83) 116),(R u113 Z2712 113),(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R u96 Z1558 96),Z3443,(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u112 Z2058 112),Z6838,(R u1 Z90 1)⟩,⟨(R Z538 u9 9),(R u48 Z2364 48),(R (R (R (R Z7233 u10 10) u21 21) u74 74) u85 85),(R Z538 u9 9)⟩,⟨(R u96 Z1236 96),(R u123 (R u113 Z2933 113) 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u96 Z1648 96),Z3641,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u1 Z212 1),(R Z2133 u97 97),Z6982,(R u1 Z212 1)⟩,⟨(R Z641 u9 9),(R u112 Z2436 112),(R (R Z7332 u21 21) u85 85),(R Z641 u9 9)⟩,⟨(R Z1306 u81 81),(R u123 (R Z3050 u115 115) 123),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z3849,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨Z296,(R u123 (R u99 Z2223 99) 123),(R (R Z7083 u21 21) u85 85),Z296⟩,⟨(R Z775 u80 80),(R u116 (R u113 Z2551 113) 116),(R (R Z7644 u21 21) u85 85),(R Z775 u80 80)⟩,⟨(R u123 (R u83 Z1406 83) 123),(R Z3208 u128 128),(R u123 (R u83 Z1406 83) 123),(R u123 (R u83 Z1406 83) 123)⟩,⟨Z1899,Z5436,Z1899,Z1899⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1967,Z6790,(R u1 Z38 1)⟩,⟨(R u65 Z446 65),Z2315,(R (R Z7191 u10 10) u74 74),(R u65 Z446 65)⟩,⟨Z1095,Z2734,Z1095,Z1095⟩,⟨(R u96 Z1600 96),Z3488,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨Z180,(R u112 Z2067 112),(R (R Z6889 u21 21) u85 85),Z180⟩,⟨(R Z563 u67 67),(R u112 Z2378 112),(R (R Z7241 u10 10) u74 74),(R Z563 u67 67)⟩,⟨(R u96 Z1244 96),Z2946,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1712,Z3668,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z231 65),Z2168,(R (R Z7039 u10 10) u74 74),(R u65 Z231 65)⟩,⟨Z669,(R u112 Z2473 112),(R (R Z7424 u21 21) u85 85),Z669⟩,⟨(R Z1354 u74 74),(R u116 Z3092 116),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u99 Z1846 99),Z3869,(R u99 Z1846 99),(R u99 Z1846 99)⟩⟩,⟨⟨Z300,(R u123 (R u99 Z2229 99) 123),(R (R Z7115 u21 21) u85 85),Z300⟩,⟨(R (R Z908 u17 17) u50 50),(R u113 Z2556 113),(R (R Z7664 u21 21) u85 85),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1456 96),Z3319,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z1920 u97 97),Z5728,(R Z1920 u97 97),(R Z1920 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u55 Z1993 55),(R (R Z6818 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R u65 Z452 65),Z2331,(R (R Z7205 u10 10) u74 74),(R u65 Z452 65)⟩,⟨(R Z1146 u85 85),(R u55 (R u51 Z2792 51) 55),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u96 Z1604 96),Z3559,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨(R Z191 u67 67),(R u112 Z2076 112),(R (R Z6912 u10 10) u74 74),(R Z191 u67 67)⟩,⟨(R Z616 u80 80),(R u112 Z2388 112),(R (R Z7250 u10 10) u74 74),(R Z616 u80 80)⟩,⟨(R (R Z1275 u9 9) u17 17),Z2994,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3703,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨Z270,(R Z2185 u74 74),(R (R Z7046 u10 10) u74 74),Z270⟩,⟨Z706,(R u112 Z2481 112),(R (R Z7507 u21 21) u85 85),Z706⟩,⟨(R Z1359 u74 74),Z3133,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z4926,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩⟩,⟨⟨Z346,(R u112 Z2269 112),Z7153,Z346⟩,⟨(R Z933 u81 81),(R u116 Z2670 116),Z7811,(R Z933 u81 81)⟩,⟨Z1508,Z3326,Z1508,Z1508⟩,⟨Z1930,(R (R Z6748 u10 10) u74 74),Z1930,Z1930⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z1954,(R (R Z6756 u10 10) u74 74),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z353,(R u112 Z2285 112),(R (R Z7178 u10 10) u74 74),Z353⟩,⟨Z989,(R u116 (R Z2677 u115 115) 116),Z989,Z989⟩,⟨(R u96 Z1547 96),Z3384,(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u99 Z2021 99),(R (R Z6828 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z529,Z2344,(R (R (R (R Z7228 u10 10) u21 21) u74 74) u85 85),Z529⟩,⟨(R u96 Z1229 96),(R u123 (R u113 Z2921 113) 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u96 Z1643 96),Z3635,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6975 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z628,(R u112 Z2433 112),(R (R Z7275 u10 10) u74 74),Z628⟩,⟨Z1283,(R u123 (R Z3046 u115 115) 123),Z1283,Z1283⟩,⟨(R Z1763 u97 97),Z3823,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨Z293,Z2193,Z7077,Z293⟩,⟨(R Z772 u80 80),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7633 u21 21) u85 85),(R Z772 u80 80)⟩,⟨(R u123 (R u83 Z1401 83) 123),Z3163,(R u123 (R u83 Z1401 83) 123),(R u123 (R u83 Z1401 83) 123)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5236,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z1958,Z6768,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z404 u80 80),Z2312,(R (R Z7185 u10 10) u74 74),(R Z404 u80 80)⟩,⟨(R u116 (R u83 Z1022 83) 116),(R u113 Z2713 113),(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨(R u96 Z1559 96),Z3445,(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩,⟨⟨(R u1 Z99 1),(R u112 Z2061 112),Z6840,(R u1 Z99 1)⟩,⟨Z548,(R u112 Z2375 112),(R (R (R (R Z7235 u10 10) u21 21) u74 74) u85 85),Z548⟩,⟨(R u96 Z1238 96),(R u123 (R u113 Z2934 113) 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u96 Z1649 96),Z3661,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R u65 Z221 65),(R Z2135 u97 97),Z6991,(R u65 Z221 65)⟩,⟨(R Z644 u9 9),(R u112 Z2437 112),(R (R Z7333 u21 21) u85 85),(R Z644 u9 9)⟩,⟨Z1307,(R u123 (R Z3051 u115 115) 123),Z1307,Z1307⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z3854,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨Z297,(R u123 Z2225 123),(R (R Z7107 u21 21) u85 85),Z297⟩,⟨Z883,(R u116 (R u113 Z2552 113) 116),(R (R Z7651 u21 21) u85 85),Z883⟩,⟨(R u96 Z1440 96),Z3211,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1911,Z5602,Z1911,Z1911⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1970,(R (R Z6794 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R u65 Z447 65),Z2327,(R (R Z7197 u10 10) u74 74),(R u65 Z447 65)⟩,⟨Z1114,Z2749,Z1114,Z1114⟩,⟨(R u96 Z1601 96),Z3495,(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩,⟨⟨Z181,(R u112 Z2071 112),(R (R Z6903 u10 10) u74 74),Z181⟩,⟨(R Z564 u67 67),(R u112 Z2385 112),(R (R Z7243 u10 10) u74 74),(R Z564 u67 67)⟩,⟨(R u96 Z1245 96),(R (R Z2971 u50 50) u57 57),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3670,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨(R u65 Z233 65),Z2176,(R (R (R (R Z7041 u10 10) u21 21) u74 74) u85 85),(R u65 Z233 65)⟩,⟨Z671,(R u112 Z2474 112),(R (R Z7426 u21 21) u85 85),Z671⟩,⟨(R Z1356 u74 74),(R Z3128 u57 57),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z3870,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩⟩,⟨⟨Z326,(R u99 Z2230 99),(R (R Z7117 u21 21) u85 85),Z326⟩,⟨Z923,(R u116 Z2666 116),(R (R Z7666 u21 21) u85 85),Z923⟩,⟨Z1466,Z3321,Z1466,Z1466⟩,⟨(R Z1922 u97 97),Z5733,(R Z1922 u97 97),(R Z1922 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u99 Z2004 99),(R (R Z6819 u21 21) u85 85),(R u65 Z64 65)⟩,⟨(R Z455 u74 74),Z2333,(R (R Z7208 u10 10) u74 74),(R Z455 u74 74)⟩,⟨Z1148,(R u55 (R u51 Z2794 51) 55),Z1148,Z1148⟩,⟨(R u96 Z1605 96),Z3560,(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩,⟨⟨(R Z192 u67 67),Z2083,(R (R Z6914 u10 10) u74 74),(R Z192 u67 67)⟩,⟨(R (R Z617 u74 74) u80 80),(R u112 Z2428 112),(R (R Z7256 u10 10) u74 74),(R (R Z617 u74 74) u80 80)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2996,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1751,Z3704,Z1751,Z1751⟩⟩,⟨⟨Z284,(R Z2186 u74 74),(R (R Z7048 u10 10) u74 74),Z284⟩,⟨Z707,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7509 u21 21) u85 85),Z707⟩,⟨Z1360,Z3145,Z1360,Z1360⟩,⟨(R u116 Z1856 116),Z4980,(R u116 Z1856 116),(R u116 Z1856 116)⟩⟩,⟨⟨(R Z347 u67 67),(R u112 Z2273 112),(R (R Z7173 u10 10) u74 74),(R Z347 u67 67)⟩,⟨(R u83 Z967 83),(R u116 Z2673 116),Z7816,(R u83 Z967 83)⟩,⟨(R Z1517 u85 85),Z3327,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z1931,(R (R Z6750 u10 10) u74 74),Z1931,Z1931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1955,(R (R Z6759 u10 10) u74 74),(R u65 Z20 65)⟩,⟨Z354,(R u112 Z2286 112),(R (R Z7180 u10 10) u74 74),Z354⟩,⟨(R u83 Z1016 83),(R u116 (R Z2678 u115 115) 116),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R u96 Z1556 96),Z3385,(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩,⟨⟨(R Z87 u74 74),(R Z2027 u119 119),Z6829,(R Z87 u74 74)⟩,⟨Z531,Z2346,(R (R (R (R Z7230 u10 10) u21 21) u74 74) u85 85),Z531⟩,⟨(R u96 Z1232 96),(R u113 Z2924 113),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u96 Z1644 96),Z3637,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u1 Z205 1),Z2110,(R (R Z6979 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z634,(R u112 Z2434 112),(R (R Z7284 u10 10) u74 74),Z634⟩,⟨(R Z1302 u81 81),(R u123 (R Z3047 u115 115) 123),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u99 Z1796 99),Z3847,(R u99 Z1796 99),(R u99 Z1796 99)⟩⟩,⟨⟨Z294,Z2202,Z7079,Z294⟩,⟨(R Z773 u80 80),(R u116 (R u113 Z2549 113) 116),(R (R Z7638 u21 21) u85 85),(R Z773 u80 80)⟩,⟨(R u83 Z1403 83),Z3190,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5242,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨Z35,Z1959,Z6769,Z35⟩,⟨(R Z405 u80 80),Z2313,(R (R Z7188 u10 10) u74 74),(R Z405 u80 80)⟩,⟨(R u116 (R u83 Z1024 83) 116),(R u113 Z2724 113),(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1570,Z3449,Z1570,Z1570⟩⟩,⟨⟨Z141,(R u112 Z2064 112),Z6847,Z141⟩,⟨Z557,(R u112 Z2376 112),(R (R (R (R Z7237 u10 10) u21 21) u74 74) u85 85),Z557⟩,⟨(R u96 Z1241 96),(R u113 Z2936 113),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u96 Z1652 96),Z3665,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R u65 Z225 65),Z2136,(R (R Z7037 u10 10) u74 74),(R u65 Z225 65)⟩,⟨Z651,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7338 u21 21) u85 85),Z651⟩,⟨Z1316,(R u123 (R u116 Z3080 116) 123),Z1316,Z1316⟩,⟨Z1818,Z3866,Z1818,Z1818⟩⟩,⟨⟨Z298,(R u99 Z2226 99),(R (R Z7110 u21 21) u85 85),Z298⟩,⟨(R (R Z906 u17 17) u50 50),(R u113 Z2553 113),(R (R Z7660 u21 21) u85 85),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1445 96),(R (R Z3261 u119 119) u128 128),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z1918 u97 97),Z5603,(R Z1918 u97 97),(R Z1918 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1971,Z6803,(R u1 Z42 1)⟩,⟨(R u65 Z449 65),Z2329,(R (R (R (R Z7203 u10 10) u21 21) u74 74) u85 85),(R u65 Z449 65)⟩,⟨(R Z1143 u85 85),Z2754,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u96 Z1602 96),Z3496,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨Z187,(R u112 Z2073 112),(R (R (R (R Z6905 u10 10) u21 21) u74 74) u85 85),Z187⟩,⟨(R (R Z613 u74 74) u80 80),(R u112 Z2386 112),(R (R Z7245 u10 10) u74 74),(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1247 96),Z2991,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3697,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨(R u65 Z238 65),Z2179,(R (R Z7042 u10 10) u74 74),(R u65 Z238 65)⟩,⟨(R (R Z697 u10 10) u16 16),(R u112 Z2477 112),(R (R Z7502 u21 21) u85 85),(R (R Z697 u10 10) u16 16)⟩,⟨(R Z1357 u74 74),(R (R Z3130 u53 53) u57 57),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z3872,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩⟩,⟨⟨Z335,(R u123 (R u99 Z2232 99) 123),Z7123,Z335⟩,⟨(R Z931 u81 81),(R u116 Z2668 116),(R (R Z7672 u21 21) u85 85),(R Z931 u81 81)⟩,⟨Z1485,Z3323,Z1485,Z1485⟩,⟨(R Z1923 u97 97),Z6717,(R Z1923 u97 97),(R Z1923 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u99 Z2010 99),(R (R Z6822 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z512,Z2335,(R (R Z7210 u10 10) u74 74),Z512⟩,⟨(R u83 Z1180 83),(R u55 (R u51 Z2804 51) 55),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u96 Z1606 96),Z3561,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨Z194,(R (R Z2105 u9 9) u33 33),(R (R Z6934 u21 21) u85 85),Z194⟩,⟨Z618,(R u112 Z2429 112),(R (R Z7269 u10 10) u74 74),Z618⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u123 Z3035 123),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z1759 u97 97),Z3706,(R Z1759 u97 97),(R Z1759 u97 97)⟩⟩,⟨⟨Z285,(R Z2187 u74 74),(R (R Z7050 u10 10) u74 74),Z285⟩,⟨(R (R Z720 u74 74) u80 80),(R u113 Z2507 113),(R (R Z7511 u21 21) u85 85),(R (R Z720 u74 74) u80 80)⟩,⟨(R u83 Z1394 83),Z3146,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u116 Z1860 116),Z5060,(R u116 Z1860 116),(R u116 Z1860 116)⟩⟩,⟨⟨(R Z348 u67 67),(R u112 Z2274 112),(R (R Z7174 u10 10) u74 74),(R Z348 u67 67)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u116 Z2674 116),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1518 u85 85),Z3328,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z1934,(R (R (R (R Z6752 u10 10) u21 21) u74 74) u85 85),Z1934,Z1934⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1956,(R (R Z6761 u10 10) u74 74),(R u65 Z21 65)⟩,⟨Z382,(R u112 Z2287 112),(R (R Z7181 u10 10) u74 74),Z382⟩,⟨(R u83 Z1018 83),(R u116 (R Z2679 u115 115) 116),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u96 Z1557 96),Z3424,(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩,⟨⟨(R u1 Z89 1),(R u48 Z2041 48),Z6834,(R u1 Z89 1)⟩,⟨Z532,Z2347,(R (R (R (R Z7231 u10 10) u21 21) u74 74) u85 85),Z532⟩,⟨(R u96 Z1235 96),(R u123 (R u113 Z2930 113) 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u96 Z1645 96),Z3639,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨(R u1 Z207 1),(R Z2130 u97 97),(R (R Z6981 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R Z639 u9 9),(R u112 Z2435 112),(R (R Z7291 u10 10) u74 74),(R Z639 u9 9)⟩,⟨(R Z1304 u81 81),(R u123 (R Z3049 u115 115) 123),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z3848,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨Z295,(R u99 Z2217 99),Z7081,Z295⟩,⟨(R Z774 u80 80),(R u116 (R u113 Z2550 113) 116),(R (R Z7640 u21 21) u85 85),(R Z774 u80 80)⟩,⟨(R u123 (R u83 Z1404 83) 123),Z3191,(R u123 (R u83 Z1404 83) 123),(R u123 (R u83 Z1404 83) 123)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5309,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1966,Z6776,(R u1 Z36 1)⟩,⟨(R u65 Z443 65),Z2314,(R (R (R (R Z7190 u10 10) u21 21) u74 74) u85 85),(R u65 Z443 65)⟩,⟨(R u116 (R u83 Z1025 83) 116),(R (R Z2731 u85 85) u119 119),(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨(R u96 Z1599 96),Z3452,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨Z164,(R u112 Z2065 112),Z6875,Z164⟩,⟨(R Z559 u67 67),(R u112 Z2377 112),(R (R Z7240 u10 10) u74 74),(R Z559 u67 67)⟩,⟨(R u96 Z1242 96),(R u113 Z2939 113),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3666,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z2144,(R (R Z7038 u10 10) u74 74),(R u65 Z227 65)⟩,⟨Z666,(R u112 Z2472 112),(R (R Z7342 u21 21) u85 85),Z666⟩,⟨Z1351,(R u123 (R u116 Z3087 116) 123),Z1351,Z1351⟩,⟨(R u99 Z1845 99),Z3868,(R u99 Z1845 99),(R u99 Z1845 99)⟩⟩,⟨⟨Z299,(R u123 Z2227 123),(R (R Z7111 u21 21) u85 85),Z299⟩,⟨(R (R Z907 u17 17) u50 50),(R u113 Z2554 113),(R (R Z7662 u21 21) u85 85),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1450 96),Z3317,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z1919 u97 97),Z5634,(R Z1919 u97 97),(R Z1919 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1977,Z6805,(R u1 Z45 1)⟩,⟨(R u65 Z450 65),Z2330,(R (R Z7204 u10 10) u74 74),(R u65 Z450 65)⟩,⟨(R Z1144 u85 85),Z2764,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u96 Z1603 96),Z3557,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨(R Z190 u67 67),(R u112 Z2074 112),(R (R Z6906 u10 10) u74 74),(R Z190 u67 67)⟩,⟨(R (R Z614 u74 74) u80 80),(R u112 Z2387 112),(R (R Z7249 u10 10) u74 74),(R (R Z614 u74 74) u80 80)⟩,⟨Z1254,Z2993,Z1254,Z1254⟩,⟨(R (R Z1736 u33 33) u50 50),Z3701,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩⟩,⟨⟨Z247,(R Z2184 u74 74),(R (R Z7045 u10 10) u74 74),Z247⟩,⟨Z705,(R u112 Z2478 112),(R (R Z7504 u21 21) u85 85),Z705⟩,⟨(R Z1358 u74 74),(R (R Z3131 u53 53) u57 57),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z3875,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩⟩,⟨⟨Z336,(R u123 (R u99 Z2235 99) 123),Z7145,Z336⟩,⟨(R Z932 u81 81),(R u116 Z2669 116),Z7696,(R Z932 u81 81)⟩,⟨Z1502,Z3325,Z1502,Z1502⟩,⟨Z1924,Z6738,Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u99 Z2014 99),(R (R Z6824 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z519,Z2336,(R (R Z7212 u10 10) u74 74),Z519⟩,⟨(R u83 Z1191 83),(R u55 (R u51 Z2805 51) 55),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u96 Z1607 96),Z3613,(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z2107 u9 9) u33 33) u57 57),Z6943,(R u1 Z195 1)⟩,⟨Z621,(R u112 Z2430 112),(R (R Z7271 u10 10) u74 74),Z621⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u123 Z3038 123),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z1761 u97 97),Z3756,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨Z286,(R Z2188 u74 74),Z7057,Z286⟩,⟨Z735,(R u113 Z2508 113),Z7545,Z735⟩,⟨(R u123 (R u83 Z1395 83) 123),Z3156,(R u123 (R u83 Z1395 83) 123),(R u123 (R u83 Z1395 83) 123)⟩,⟨Z1871,Z5116,Z1871,Z1871⟩⟩,⟨⟨(R Z349 u67 67),(R u112 Z2275 112),(R (R (R (R Z7176 u10 10) u21 21) u74 74) u85 85),(R Z349 u67 67)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u116 (R Z2675 u115 115) 116),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u32 Z1532 32),Z3352,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z1943,(R (R Z6753 u10 10) u74 74),Z1943,Z1943⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11395 ok11395)
