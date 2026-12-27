import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 7822203197156533583896) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734143692805) (lf 6567788564747913576460) (lf 46734143692805) (lf 46734143692805)) (node (lf 139104933028021) (lf 7748542328248197529636) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 24740152582155) (lf 878296495940796446) (lf 24740152582155) (lf 24740152582155)) (node (lf 1450033) (lf 7527028273677414498334) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 135249460641806) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980590780) (lf 13288439878) (lf 16980590780) (lf 16980590780))) (node (node (lf 96766755192972) (lf 1116991674574110772) (lf 96766755192972) (lf 96766755192972)) (node (lf 34638307581975) (lf 9529729038) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 130851950936086) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424537) (lf 909834884116725828) (lf 3424537) (lf 3424537))) (node (node (lf 87421711769739) (lf 1144052854756982908) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548349) (lf 91268592222216) (lf 1548349) (lf 1548349)) (node (lf 133056612024482) (lf 7453286331179692605466) (lf 133056612024482) (lf 133056612024482)) (lf 3195211))) (node (node (node (lf 1006706695) (lf 819744752043212816) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 9297978751853001097240) (lf 26940786663433) (lf 26940786663433)) (node (lf 963883583378350274) (lf 7453286323483111211020) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136905775308983) (lf 97867675353126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 95118293082253) (lf 1144003926154002462) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 9371873817837565493278) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 891790798793261070) (lf 7583965263) (lf 7583965263)) (node (lf 17114783935) (lf 15972810860) (lf 17114783935) (lf 17114783935))) (node (node (lf 14228553880) (lf 900822190994817082) (lf 14228553880) (lf 14228553880)) (node (lf 105015642742935) (lf 16375513121) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 8781532967083465801750) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473695) (lf 9002956972751445442630) (lf 3473695) (lf 3473695))) (node (node (lf 51131384569883) (lf 6198808653873847435288) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685058205) (lf 137448081276936) (lf 12685058205) (lf 12685058205)) (node (lf 16040943819) (lf 7748542322750639390746) (lf 16040943819) (lf 16040943819)) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 774708756306296856) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342749833) (lf 7896161310237346398232) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 6567716508253387145230) (lf 1663051) (lf 1663051)) (node (lf 2056315) (lf 9002902911963730853926) (lf 2056315) (lf 2056315))) (node (node (lf 25840603750407) (lf 819749701120606252) (lf 25840603750407) (lf 25840603750407)) (node (lf 1089973376620322978) (lf 9371756729744811786280) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1089990970819895490) (lf 84672461881366) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 3326211) (lf 9224254840246463135794) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279848181766) (lf 1135017068199903304) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120639541) (lf 6051171642093026263048) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 1107967979624955926) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3457325)) (node (node (lf 10551816850933027127310) (lf 7526983234382605828120) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12819325111) (lf 1098953083654602760) (lf 12819325111) (lf 12819325111)) (node (lf 1648386740299874350) (lf 747687705345048612) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3211631))) (node (node (node (lf 900812294652559497) (lf 734173611149213724) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 26941189316623) (lf 6715371533333206204444) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710733) (lf 9002749776382260445198) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204578660539) (lf 115460666966066) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 927828394321764490) (lf 954858789453594670) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622757) (lf 8043744278822639026216) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003847) (lf 6567788570245471715350) (lf 65426781003847) (lf 65426781003847)) (node (lf 3162383) (lf 1071954575231909938) (lf 3162383) (lf 3162383))) (node (node (lf 12416393353) (lf 1135023665269669972) (lf 12416393353) (lf 12416393353)) (node (lf 67623924949019) (lf 7231799291609604079624) (lf 67623924949019) (lf 67623924949019)) (node (lf 2089175) (lf 7748380193164053757978) (lf 2089175) (lf 2089175)) (lf 3375425)) (node (node (lf 1466531) (lf 7600815246673852039192) (lf 1466531) (lf 1466531)) (node (lf 96718788214909369626001440) (lf 7231817308207136849932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577896691) (lf 7748434241857140441124) (lf 16577896691) (lf 16577896691)) (lf 3408249)))) (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 1324083581899038726) (lf 9371729699350954491928) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 5704818693) (lf 9224119711366920847372) (lf 5704818693) (lf 5704818693)) (node (lf 1135043461982863540) (lf 9076707901557701165092) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 42334217707533) (lf 837759151492251678) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 8043537107742221467678) (lf 3288703017) (lf 3288703017)) (node (lf 13893198023) (lf 7453286324582622838798) (lf 13893198023) (lf 13893198023)) (node (lf 115457138711704186634747966) (lf 137452242026566) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3422740499) (lf 900819991971561526) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 11006148641) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 7231925400095752077334) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 1098986069003436100) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603019) (lf 6641512492847125954576) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107771) (lf 747672312182259720) (lf 8389107771) (lf 8389107771)) (node (lf 958533) (lf 9002812833374113513498) (lf 958533) (lf 958533)) (lf 3342667))) (node (node (node (lf 1543626759) (lf 927831143100301328) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824421) (lf 7896044216647034552344) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 7453367388276404027404) (lf 1646665) (lf 1646665)) (node (lf 1144050661371592886) (lf 115459861659686) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 774704907479523466) (lf 819747502097350696) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466419) (lf 6641611585233067819048) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 9076707889463073259534) (lf 7583965257) (lf 7583965257)) (node (lf 1056889) (lf 134156391448686) (lf 1056889) (lf 1056889))) (node (node (lf 30238650343447) (lf 981886984287633466) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 16778272890) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191374874) (lf 7748524306153106620438) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3211559) (lf 1071967769371443274) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280076) (lf 7600761203478323494936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9076599799773481287688) (lf 16980091037) (lf 16980091037)) (node (lf 68727060930637) (lf 9224281848650087874586) (lf 68727060930637) (lf 68727060930637)) (lf 3473751))) (node (node (node (lf 79791760605864921497911300) (lf 878301993096364056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 9298140881439586730008) (lf 1417261) (lf 1417261)) (node (lf 1486237360156401674) (lf 9002686725987477143566) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 69827243499579) (lf 909818391442309158) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 81605370723237347941498886) (lf 927836092177694764) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325524299827) (lf 8043600163634562908200) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 693636813235109910) (lf 64327135158341) (lf 64327135158341)) (node (lf 3482023) (lf 8781541989675883348018) (lf 3482023) (lf 3482023))) (node (node (lf 118209782161559) (lf 1080976071694614604) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 7231763262812585050120) (lf 12416639157) (lf 12416639157)) (node (lf 6241869853) (lf 9224480004834669281302) (lf 6241869853) (lf 6241869853)) (lf 3227955)) (node (node (lf 105014032031887) (lf 8043492068447412797464) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292335) (lf 6051171644292049518604) (lf 12819292335) (lf 12819292335)) (node (lf 140203773255855) (lf 9224119724561060380708) (lf 140203773255855) (lf 140203773255855)) (lf 3342703))) (node (node (node (lf 5033271307) (lf 819744752848519196) (lf 5033271307) (lf 5033271307)) (node (lf 97318524477583) (lf 9150341751067296202780) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 7453232281387094294542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9372081034555501002938) (lf 135251876560946) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1187857) (lf 1116988376039227438) (lf 1187857) (lf 1187857)) (node (lf 16443154597) (lf 8043618181331607306286) (lf 16443154597) (lf 16443154597)) (node (lf 12618104419557713788998) (lf 7748380190965030502422) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293455) (lf 9003083062545895768114) (lf 3293455) (lf 3293455))) (node (node (lf 50029859676187) (lf 1080981569252753494) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399648923) (lf 9076473698983914684424) (lf 103916399648923) (lf 103916399648923)) (node (lf 2089119) (lf 97866870046746) (lf 2089119) (lf 2089119)) (lf 3506497)) (node (node (lf 29139809902597) (lf 8855193843688383250456) (lf 29139809902597) (lf 29139809902597)) (node (lf 1548473) (lf 90169349013516) (lf 1548473) (lf 1548473)) (node (lf 16846348531) (lf 9076599815166644076580) (lf 16846348531) (lf 16846348531)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 878285499884830736) (lf 1597579) (lf 1597579)) (node (lf 819750800968704162) (lf 7896017195049270280216) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 116561924366530) (lf 111060070252556) (lf 116561924366530) (lf 116561924366530)) (node (lf 2023543) (lf 9224317882944665042980) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 918823944785068062) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 7600842271570151194654) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 9076599803072016171022) (lf 13893197967) (lf 13893197967)) (node (lf 140204578889967) (lf 134153975529546) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 5570453523) (lf 954863187500105782) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 11946434610) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 801723204292198422) (lf 5973385241) (lf 5973385241)) (node (lf 3375389) (lf 9224444001326417690692) (lf 3375389) (lf 3375389))) (node (node (lf 120409073901723) (lf 8043465042451602014224) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 107761266884616) (lf 4094009373) (lf 4094009373)) (node (lf 16712081577) (lf 882790196608270362) (lf 16712081577) (lf 16712081577)) (lf 3359055))) (node (node (node (lf 4764917767) (lf 1080953530431176720) (lf 4764917767) (lf 4764917767)) (node (lf 97318121824393) (lf 9150485864056349065240) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135164195684672269221896) (lf 9002920912068589207564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 113643749955258445950812216) (lf 137450094542886) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 918828892453732493) (lf 927833893154439208) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1378133375302656018) (lf 9150368779262130241576) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 50033618231379) (lf 9076743918260092289038) (lf 50033618231379) (lf 50033618231379)) (node (lf 3195139) (lf 137455329034356) (lf 3195139) (lf 3195139))) (node (node (lf 47830836371475) (lf 1135009371618508858) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 6567671468958578475016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569883) (lf 909809595349286934) (lf 14698569883) (lf 14698569883)) (node (lf 3326247) (lf 9076870052035007725642) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 9371648634557661675544) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341791) (lf 9224254817156718952456) (lf 4228341791) (lf 4228341791)) (node (lf 68726792233005) (lf 1125984577426128922) (lf 68726792233005) (lf 68726792233005)) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 927831143637172248) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390243469) (lf 6346391615862070296604) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 84671925010446) (lf 129207314784459) (lf 129207314784459)) (node (lf 1702428837122097210) (lf 9224317884044176670758) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 96216999387275) (lf 1135001675037114412) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363716799950966136868) (lf 7600896320263237877800) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14295916741) (lf 6567779563046216957974) (lf 14295916741) (lf 14295916741)) (node (lf 3178761) (lf 909824988512075826) (lf 3178761) (lf 3178761))) (node (node (lf 963870386419859607) (lf 981897979403911246) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622761) (lf 639585921125171208) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 7453223280784909303834) (lf 8389369933) (lf 8389369933)) (lf 3391797)) (node (node (lf 12819095695) (lf 9371657641756916432920) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 7231799293808627335180) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788145326) (lf 111061680865316) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3482023))) (node (node (node (lf 9597722763) (lf 927831143905607708) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 9298077833243826683932) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713499443340) (lf 9076545759876487626766) (lf 112713499443340) (lf 112713499443340)) (node (lf 2072701) (lf 115461874925636) (lf 2072701) (lf 2072701))) (node (node (lf 82208726765350394861289480) (lf 837768497676632116) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339772796951) (lf 7527172402059630149686) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650899) (lf 9076545764274534137878) (lf 16577650899) (lf 16577650899)) (node (lf 3162391) (lf 9224480020227832070194) (lf 3162391) (lf 3162391))) (node (node (lf 50029859659787) (lf 1080983768276009050) (lf 50029859659787) (lf 50029859659787)) (node (lf 138001528610995) (lf 7453178234893030866952) (lf 138001528610995) (lf 138001528610995)) (node (lf 761889) (lf 115459056353306) (lf 761889) (lf 761889)) (lf 3211591)) (node (node (lf 3557072901) (lf 6420241640352802766872) (lf 3557072901) (lf 3557072901)) (node (lf 1614019) (lf 7453223273088327909388) (lf 1614019) (lf 1614019)) (node (lf 16846315699) (lf 9076680879959936892964) (lf 16846315699) (lf 16846315699)) (lf 3277179)))) (node (node (node (node (lf 4630585349) (lf 756694357259911184) (lf 4630585349) (lf 4630585349)) (node (lf 100067236438178) (lf 7822239225953552613400) (lf 100067236438178) (lf 100067236438178)) (node (lf 1468220762757857351) (lf 134149814779916) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826975031351) (lf 9076870031144286797860) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112709673787531) (lf 981874339568369694) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702673) (lf 6863008537417445982238) (lf 11879702673) (lf 11879702673)) (node (lf 16040714383) (lf 8781532962685419290638) (lf 16040714383) (lf 16040714383)) (node (lf 140204578824383) (lf 130855977467986) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14295670941) (lf 1080963977066709046) (lf 14295670941) (lf 14295670941)) (node (lf 135802505322675) (lf 14093533217) (lf 135802505322675) (lf 135802505322675)) (node (lf 51133398278171) (lf 9224173760060007530518) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490077) (lf 9002920943954426413126) (lf 3490077) (lf 3490077))) (node (node (lf 981886983952629915) (lf 7895909104260166680592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 9127690248) (lf 12685107373) (lf 12685107373)) (node (lf 16644964520) (lf 7453376403172240179226) (lf 16644964520) (lf 16644964520)) (lf 3227987))) (node (node (node (lf 22541129293829) (lf 734173610880778264) (lf 22541129293829) (lf 22541129293829)) (node (lf 97318121808009) (lf 7896134288639582126104) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 1125976880844734476) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905775554745) (lf 9002812839971183280166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 43433863553039) (lf 1116985077504344104) (lf 43433863553039) (lf 43433863553039)) (node (lf 837769598330101922) (lf 7822230227550390878248) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 1522266157846519826) (lf 9003083042754686468110) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 3260675) (lf 882803390747803698) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 927851485340483656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 9002641686692668473352) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855819) (lf 8781596017478249103382) (lf 138003407855819) (lf 138003407855819)) (node (lf 3506473) (lf 1099009158747635820) (lf 3506473) (lf 3506473))) (node (node (lf 17044242358287) (lf 6641539518842936737816) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341879) (lf 909801898767892488) (lf 8523341879) (lf 8523341879)) (node (lf 69826572574767) (lf 6567788577942053109796) (lf 69826572574767) (lf 69826572574767)) (lf 3473761))) (node (node (node (lf 92369178460297) (lf 981874339165716504) (lf 92369178460297) (lf 92369178460297)) (node (lf 96768634421388) (lf 9297870667660967264284) (lf 96768634421388) (lf 96768634421388)) (node (lf 8634058124478159274122) (lf 7231862345302922264590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204713140443) (lf 9224480013630762303526) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 113811198713999) (lf 837765199141748782) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460787) (lf 9150485872852442087464) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 738672809508896790) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 945853785531105330) (lf 3178765) (lf 3178765))) (node (node (lf 10330573028833030774806) (lf 963886879429279828) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 6051207670890045292552) (lf 16711622825) (lf 16711622825)) (node (lf 1794255) (lf 9076536759274302636058) (lf 1794255) (lf 1794255)) (lf 3359035)) (node (node (lf 270361) (lf 6715371531134182948888) (lf 270361) (lf 270361)) (node (lf 516129) (lf 6051225687487578062860) (lf 516129) (lf 516129)) (node (lf 13577380161132323012656) (lf 134151425392676) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3252619))) (node (node (node (lf 13624270987) (lf 1134996726765027356) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731410598) (lf 6641584558137745408030) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 44535523139655) (lf 115458251046926) (lf 44535523139655) (lf 44535523139655)) (node (lf 114852675792886373586534460) (lf 135253084520516) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 79724190736521) (lf 954862087988478004) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307680279) (lf 675616918576742412) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116164759) (lf 108861718052886) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293463) (lf 9002902928456405270596) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 1135039058432458864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004373065261234) (lf 7231862342004387381256) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1990891) (lf 135250265948186) (lf 1990891) (lf 1990891)) (lf 3342663)) (node (node (lf 94569275629730) (lf 6715398552731947221016) (lf 94569275629730) (lf 94569275629730)) (node (lf 1613893) (lf 9002749775282748817420) (lf 1613893) (lf 1613893)) (node (lf 68727597867061) (lf 891802893421166628) (lf 68727597867061) (lf 68727597867061)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 25841275035655) (lf 7895990173451506008088) (lf 25841275035655) (lf 25841275035655)) (node (lf 4899512325) (lf 7231871351402665394188) (lf 4899512325) (lf 4899512325)) (node (lf 136905641074869) (lf 909817291930681380) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 24740152582149) (lf 783715955963707422) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288719405) (lf 7600815249972386922526) (lf 3288719405) (lf 3288719405)) (node (lf 12322920481182758551622) (lf 137448483930126) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980541628) (lf 130855172161606) (lf 16980541628) (lf 16980541628))) (node (node (lf 96766755192968) (lf 1135006073083625524) (lf 96766755192968) (lf 96766755192968)) (node (lf 65425170161687) (lf 10066599958) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108003719927611542) (lf 134150485868566) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3473689) (lf 9224281871739832057924) (lf 3473689) (lf 3473689))) (node (node (lf 102815008792731) (lf 5756068777307456864272) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124085) (lf 6567788562548890320904) (lf 4094124085) (lf 4094124085)) (node (lf 958573) (lf 7748434236359582302234) (lf 958573) (lf 958573)) (lf 3244363))) (node (node (node (lf 1543577607) (lf 837759150552727568) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174537) (lf 9371765728147973521432) (lf 31338833174537) (lf 31338833174537)) (node (lf 113263121064130) (lf 801717706734059532) (lf 113263121064130) (lf 113263121064130)) (node (lf 1144050661371822294) (lf 107763280150566) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 112710479126669) (lf 774711505823563816) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653521) (lf 8043735266125826129950) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 909805197302775822) (lf 5436465169) (lf 5436465169)) (node (lf 1148555360443678910) (lf 16375513196) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14228553884) (lf 918836589504331834) (lf 14228553884) (lf 14228553884)) (node (lf 135802505322663) (lf 16375619700) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626072694811) (lf 9002893895968383074326) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490079) (lf 9224317901636362715206) (lf 3490079) (lf 3490079))) (node (node (lf 10478020867438799962124) (lf 6420169582758764707864) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091061) (lf 7231925392399170682888) (lf 16980091061) (lf 16980091061)) (node (lf 16846250187) (lf 909811794372542490) (lf 16846250187) (lf 16846250187)) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 783715955561054232) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653513) (lf 8043744270026546003992) (lf 11879653513) (lf 11879653513)) (node (lf 50033081294923) (lf 7231799294908138962958) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827377979483) (lf 9076689888258703278118) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 43433863667727) (lf 837764099630121004) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 7600878305864728363048) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 6567734527049943171094) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3350935) (lf 7453376416366379712562) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 1144024267454660680) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825541145) (lf 6124958618387998687240) (lf 3825541145) (lf 3825541145)) (node (lf 6241869909) (lf 1125982378402873366) (lf 6241869909) (lf 6241869909)) (lf 3506477)) (node (node (lf 10551816850933027094542) (lf 7600770210677578252312) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819325103) (lf 1125974681821478920) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735759) (lf 8781397866791225835556) (lf 140203907735759) (lf 140203907735759)) (lf 3244399))) (node (node (node (lf 1138699) (lf 774708756574732316) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 7379454319987958022172) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 6567788565847425204238) (lf 44535388872717) (lf 44535388872717)) (node (lf 138004481663163) (lf 11946262578) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 927837190414786698) (lf 963865988708352046) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16443187381) (lf 9150548923247225389096) (lf 16443187381) (lf 16443187381)) (node (lf 47834326425623) (lf 7231871356900223533078) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 1098976173398786098) (lf 3211535) (lf 3211535))) (node (node (lf 101165338640520) (lf 1144030864524427348) (lf 101165338640520) (lf 101165338640520)) (node (lf 11585104751533025091634) (lf 7305586267904576503816) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1761439) (lf 8781397861293667696666) (lf 1761439) (lf 1761439)) (lf 3408193)) (node (node (lf 1351717) (lf 7822176175558769311768) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 7748326142271943819276) (lf 1564861) (lf 1564861)) (node (lf 16846332147) (lf 801730900873592868) (lf 16846332147) (lf 16846332147)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 1324087979945549830) (lf 6715425574329711493144) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 117111747322053) (lf 97865930522636) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117027414004367540) (lf 9224281854147646013476) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 42334217805837) (lf 878304192522305566) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 9150341752166807830558) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 801718806245687310) (lf 131405532717255) (lf 131405532717255)) (node (lf 14093889002893577470014) (lf 115462277578826) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 5570224147) (lf 918834390481076278) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 11006910500) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 7305712376390724501526) (lf 5973401625) (lf 5973401625)) (node (lf 3244315) (lf 1107993268392394820) (lf 3244315) (lf 3244315))) (node (node (lf 120409073885339) (lf 7600743184681767469072) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 9002758780282980319240) (lf 4094074925) (lf 4094074925)) (node (lf 958501) (lf 9076599809669085937690) (lf 958501) (lf 958501)) (lf 3375437))) (node (node (node (lf 2617368583) (lf 954852740864573456) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335525) (lf 7600959361861928157208) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 9002893890470824935436) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144050111280234678) (lf 11140956198) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 918820095555379338) (lf 837761900606865448) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 32439284441139) (lf 6715398561528040243240) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 945833994321805326) (lf 5436416017) (lf 5436416017)) (node (lf 1056881) (lf 135255903092846) (lf 1056881) (lf 1056881))) (node (node (lf 47830836387863) (lf 981891933633462330) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 5534653800828964536328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388745191309338) (lf 891795196839772182) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3227943) (lf 1098989367538319434) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020239958028) (lf 7895909108658213191704) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564735) (lf 7305793433487435923464) (lf 1564735) (lf 1564735)) (node (lf 68727060930605) (lf 945840591391571994) (lf 68727060930605) (lf 68727060930605)) (lf 3359067))) (node (node (node (lf 79791760605869319544422404) (lf 837759151089598488) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 9371927857734559154200) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486237360290619402) (lf 9076473702282449567758) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1702429936701104218) (lf 8781559997477323096102) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 81605370723245044590043142) (lf 963864889196724268) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 64324987412517) (lf 9150404808059149271080) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200349672429731908) (lf 9076491721079005593622) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3514795) (lf 9002902918560800620594) (lf 3514795) (lf 3514795))) (node (node (lf 118209782210711) (lf 1135019267223158860) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 7305550239107557474312) (lf 12416639145) (lf 12416639145)) (node (lf 6241820749) (lf 90170288537626) (lf 6241820749) (lf 6241820749)) (lf 3277107)) (node (node (lf 10671579279) (lf 8855148807692109463576) (lf 10671579279) (lf 10671579279)) (node (lf 12819292319) (lf 78074720927756) (lf 12819292319) (lf 12819292319)) (node (lf 1144046262788374734) (lf 97867541135396) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3375473))) (node (node (node (lf 1812062219) (lf 837759151358033948) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221927) (lf 9371702679952213475356) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 7748380186566983991310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372081034554964132026) (lf 137450899849266) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 9346855575561) (lf 1135002774548742190) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 7896026217641687826484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788950) (lf 747680008763654166) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3440913) (lf 9076870038840868192306) (lf 3440913) (lf 3440913))) (node (node (lf 50031738724379) (lf 1117010366271782998) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393267) (lf 9224047651573859532808) (lf 138001394393267) (lf 138001394393267)) (node (lf 1144034166482518174) (lf 107762474844186) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3522881)) (node (node (lf 3557105701) (lf 9150341748868272947224) (lf 3557105701) (lf 3557105701)) (node (lf 1548465) (lf 6567779557548658819084) (lf 1548465) (lf 1548465)) (node (lf 16577880275) (lf 9224173767756588924964) (lf 16577880275) (lf 16577880275)) (lf 3195259)))) (node (node (node (node (lf 13020446858) (lf 734172510832263184) (lf 13020446858) (lf 13020446858)) (node (lf 819750800968704162) (lf 6863008534118911098904) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1630279) (lf 115458116829196) (lf 1630279) (lf 1630279)) (node (lf 69827109511255) (lf 1071946878650515492) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 81000834017453136398098436) (lf 927831144039825438) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7583703057) (lf 6715425577628246376478) (lf 7583703057) (lf 7583703057)) (node (lf 16040714439) (lf 7305793436785970806798) (lf 16040714439) (lf 16040714439)) (node (lf 17114816759) (lf 135253487173706) (lf 17114816759) (lf 17114816759))) (node (node (lf 12147990681) (lf 963870386754863158) (lf 12147990681) (lf 12147990681)) (node (lf 135802102669463) (lf 13153894433) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 8781451902290172985366) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 9224480030123436720196) (lf 3391773) (lf 3391773))) (node (node (lf 120409073868939) (lf 5829873768000938803216) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107757) (lf 108860778528776) (lf 8389107757) (lf 8389107757)) (node (lf 16174882985) (lf 8781532969282489057306) (lf 16174882985) (lf 16174882985)) (lf 3408207))) (node (node (node (lf 4765048839) (lf 1144003925214478352) (lf 4765048839) (lf 4765048839)) (node (lf 11879653543) (lf 9298059816646293913624) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095304) (lf 9076707888363561631756) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13872528070710259286072) (lf 7231925408891845099558) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1171471) (lf 963862690173468712) (lf 1171471) (lf 1171471)) (node (lf 1378133375436873746) (lf 6715425583125804515368) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1522266157846528083) (lf 1071934784022609934) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3219847) (lf 137455463252086) (lf 3219847) (lf 3219847))) (node (node (lf 30238650327047) (lf 1144016570873266234) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 7231754255613330292744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16846119115) (lf 9002920917566147346454) (lf 16846119115) (lf 16846119115)) (node (lf 3408169) (lf 9076897073632771997770) (lf 3408169) (lf 3408169))) (node (node (lf 12684861581) (lf 6198817661073102192664) (lf 12684861581) (lf 12684861581)) (node (lf 8523341883) (lf 891787500258377736) (lf 8523341883) (lf 8523341883)) (node (lf 13429788193594314162220) (lf 9076897047244492931098) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 927848735823216664) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 6641539521041959993372) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226456770) (lf 6567734522651896659982) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1702429936633724986) (lf 9224443984833743274022) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 113809185431691) (lf 1144008874291871788) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622771) (lf 7822257249148155150376) (lf 12416622771) (lf 12416622771)) (node (lf 16443416787) (lf 7231862349700968775702) (lf 16443416787) (lf 16443416787)) (node (lf 3211529) (lf 8781560004074392862770) (lf 3211529) (lf 3211529))) (node (node (lf 117659959230615) (lf 1080977171206242382) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416622745) (lf 8781289765007005958152) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 7748371185964799000602) (lf 6241755165) (lf 6241755165)) (lf 3424565)) (node (node (lf 855771350710796430) (lf 6346436649659320827928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 7453160222693544607756) (lf 17114325151) (lf 17114325151)) (node (lf 1144045712696787118) (lf 115459727441956) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3506545))) (node (node (node (lf 10403029131) (lf 963859940924637212) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758972044) (lf 97866064740366) (lf 13758972044) (lf 13758972044)) (node (lf 68727732084845) (lf 13154222148) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82209907429036952849072140) (lf 900818892459933748) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 9371927876426256826426) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134423) (lf 9224119716864478986262) (lf 14430134423) (lf 14430134423)) (node (lf 3211543) (lf 7453376426261984362564) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 1117012565295038554) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610971) (lf 6125057697579801018376) (lf 138001528610971) (lf 138001528610971)) (node (lf 1056857) (lf 10335649818) (lf 1056857) (lf 1056857)) (lf 3227975)) (node (node (lf 99517413531813) (lf 7379472332187444281368) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 7748371178268217606156) (lf 1630403) (lf 1630403)) (node (lf 16309182643) (lf 9224254832549881741348) (lf 16309182643) (lf 16309182643)) (lf 3309947)))) (node (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 7896026202248525037592) (lf 1384489) (lf 1384489)) (node (lf 1468216364308684806) (lf 135249326424076) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1684412239320891446) (lf 9076897052742051069988) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 95118293049483) (lf 1080953531370700830) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686383) (lf 9150422816960100646942) (lf 16174686383) (lf 16174686383)) (node (lf 1071970524325265550) (lf 9002893891570336563214) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114816703) (lf 134154512400466) (lf 17114816703) (lf 17114816703))) (node (node (lf 12080873624) (lf 1116992774085738550) (lf 12080873624) (lf 12080873624)) (node (lf 100617327796375) (lf 884769) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 7305793441184017317910) (lf 67626206978123) (lf 67626206978123)) (node (lf 3359007) (lf 9076707920249398837318) (lf 3359007) (lf 3359007))) (node (node (lf 981886983818403978) (lf 7895918111459421437968) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107357) (lf 130851011411976) (lf 12685107357) (lf 12685107357)) (node (lf 16107765928) (lf 7748524308352129875994) (lf 16107765928) (lf 16107765928)) (lf 3277139))) (node (node (node (lf 40133315338245) (lf 878288798956634136) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879653541) (lf 8043708241229526974488) (lf 11879653541) (lf 11879653541)) (node (lf 13490512009) (lf 9076897039547911536652) (lf 13490512009) (lf 13490512009)) (node (lf 16712130745) (lf 9076680881059448520742) (lf 16712130745) (lf 16712130745))) (node (node (lf 25840603750411) (lf 1144006675268616232) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929061901273753084066) (lf 7896017203845363302440) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120410953392339) (lf 9076870019049658892302) (lf 120410953392339) (lf 120410953392339)) (node (lf 3285391) (lf 8781532982476628590642) (lf 3285391) (lf 3285391))) (node (node (lf 84023517438318590189256710) (lf 954873083104755784) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639543) (lf 9224002615577585745928) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 9076743922658138800150) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 1108016358136594540) (lf 3522857) (lf 3522857))) (node (node (lf 34636696838159) (lf 6715326495137909162008) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 8781559980984648679432) (lf 4228243487) (lf 4228243487)) (node (lf 62129856700463) (lf 7231871364596804927524) (lf 62129856700463) (lf 62129856700463)) (lf 3490145))) (node (node (node (lf 109961364504713) (lf 1080953530968047640) (lf 109961364504713) (lf 109961364504713)) (node (lf 103365905588364) (lf 9371657643955939688476) (lf 103365905588364) (lf 103365905588364)) (node (lf 1679437) (lf 7748371179367729233934) (lf 1679437) (lf 1679437)) (node (lf 140204713140411) (lf 107764085456946) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 96217938911371) (lf 900815593925050414) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170917) (lf 7822347321140702724136) (lf 12148170917) (lf 12148170917)) (node (lf 48934106587207) (lf 8781388851895389683734) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195149) (lf 9002956961756329164850) (lf 3195149) (lf 3195149))) (node (node (lf 84628054252200188107210760) (lf 981901277938794580) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 6124994647185017716744) (lf 16711622809) (lf 16711622809)) (node (lf 2089179) (lf 9224110711864247484442) (lf 2089179) (lf 2089179)) (lf 3391803)) (node (node (lf 270353) (lf 6862945483724127797272) (lf 270353) (lf 270353)) (node (lf 1056831) (lf 6125012663782550487052) (lf 1056831) (lf 1056831)) (node (lf 13577380161132188794928) (lf 135250937036836) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3277175))) (node (node (node (lf 13624369291) (lf 1144003926019784732) (lf 13624369291) (lf 13624369291)) (node (lf 1071953480082833550) (lf 6715371534432717832222) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028197556295) (lf 9530343438) (lf 61028197556295) (lf 61028197556295)) (node (lf 139105067245757) (lf 137452107808836) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 97316511015049) (lf 963869287243235380) (lf 97316511015049) (lf 97316511015049)) (node (lf 30239992635415) (lf 693631317086257164) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650887) (lf 111060741341206) (lf 16577650887) (lf 16577650887)) (node (lf 3326231) (lf 9076689904751377694788) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 1144046257687216240) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261210) (lf 738665112927502344) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1925283) (lf 137449289236506) (lf 1925283) (lf 1925283)) (lf 3424585)) (node (node (lf 98967322140834) (lf 6862972505321892069400) (lf 98967322140834) (lf 98967322140834)) (node (lf 46734412161093) (lf 9076536751577721241612) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528305913909) (lf 9002902910864219226148) (lf 66528305913909) (lf 66528305913909)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 10846928735012546469894) (lf 8043564126041450856472) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5704884293) (lf 747674511205515276) (lf 5704884293) (lf 5704884293)) (node (lf 139104664330421) (lf 8781559996377811468324) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 24740957921293) (lf 810737553727979550) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719401) (lf 7822176178857304195102) (lf 3288719401) (lf 3288719401)) (node (lf 12322920481182758551566) (lf 7231925395697705566222) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2089087) (lf 134153707094086) (lf 2089087) (lf 2089087))) (node (node (lf 96766755176584) (lf 1144013272338382900) (lf 96766755176584) (lf 96766755176584)) (node (lf 65424633159703) (lf 1107967980363235350) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 135249997512726) (lf 5973401685) (lf 5973401685)) (node (lf 3490073) (lf 9224317900536851087428) (lf 3490073) (lf 3490073))) (node (node (lf 120407194837147) (lf 5829855753602429288464) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124077) (lf 7231871349203642138632) (lf 4094124077) (lf 4094124077)) (node (lf 892997) (lf 801725403315453978) (lf 892997) (lf 892997)) (lf 3260747))) (node (node (node (lf 2617319431) (lf 900809545336029200) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218145828) (lf 7379535382582227583000) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 117661167575234) (lf 9002812825677532119052) (lf 117661167575234) (lf 117661167575234)) (node (lf 1144050661371822262) (lf 108862791794726) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 112711552868493) (lf 783718705078321192) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 9298140884738121613342) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 8781559984283183562766) (lf 5436448841) (lf 5436448841)) (node (lf 1056895) (lf 16509747308) (lf 1056895) (lf 1056895))) (node (node (lf 116560313417880) (lf 927843788759089210) (lf 116560313417880) (lf 116560313417880)) (node (lf 135802505322647) (lf 16509747233) (lf 135802505322647) (lf 135802505322647)) (node (lf 67626072629275) (lf 9076680872263355498518) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522847) (lf 1107994367904022598) (lf 3522847) (lf 3522847))) (node (node (lf 10478164982626875817996) (lf 6862891440528599253016) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 7748434226463977652232) (lf 12684992669) (lf 12684992669)) (node (lf 137454927306954) (lf 9002920919765170602010) (lf 137454927306954) (lf 137454927306954)) (lf 3359063))) (node (node (node (lf 79790579942186610048679940) (lf 810737553325326360) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416524425) (lf 9150548914451132366872) (lf 12416524425) (lf 12416524425)) (node (lf 12175256455500821782538) (lf 675618016679084046) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69827377979451) (lf 9224263840848648126502) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 81604190059559036492267526) (lf 900814494413422636) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638579237) (lf 7822239234749645635624) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 7231817313704694988822) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 7748524321546269409330) (lf 3416479) (lf 3416479))) (node (node (lf 100615985504407) (lf 954875282128011340) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639529) (lf 78074452492296) (lf 8120639529) (lf 8120639529)) (node (lf 6241869901) (lf 9076870023447705403414) (lf 6241869901) (lf 6241869901)) (lf 3506479)) (node (node (lf 87421577519247) (lf 7822131139562495524888) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 9003083039456151584776) (lf 12819325087) (lf 12819325087)) (node (lf 140203907735727) (lf 9002758795676143108132) (lf 140203907735727) (lf 140203907735727)) (lf 3285391))) (node (node (node (lf 1006739467) (lf 783715955829489692) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 7600815248872875294748) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468997) (lf 7231871352502177021966) (lf 59929625468997) (lf 59929625468997)) (node (lf 9372081034555501134042) (lf 130853829984306) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 927837191354318991) (lf 981880387217866798) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058213) (lf 9372062974519473537064) (lf 12685058213) (lf 12685058213)) (node (lf 65426781003799) (lf 7305658333195195957270) (lf 65426781003799) (lf 65426781003799)) (node (lf 3244303) (lf 1107983372787744818) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 981902377450422358) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8781325793804024987656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089167) (lf 9076545766473557393434) (lf 2089167) (lf 2089167)) (lf 3440961)) (node (node (lf 29140078370853) (lf 7895963151853741735960) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564857) (lf 9076491715581447454732) (lf 1564857) (lf 1564857)) (node (lf 16443662547) (lf 8781451909986754379812) (lf 16443662547) (lf 16443662547)) (lf 3449251)))) (node (node (node (node (lf 1161938600137375748) (lf 3539327) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324087980348203014) (lf 7379508360984463310872) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 112163609419970) (lf 107761535320076) (lf 112163609419970) (lf 112163609419970)) (node (lf 1135041812513849524) (lf 945846088949710884) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 80999653353768227677749252) (lf 900809546275553310) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703085) (lf 9297915704756752678942) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 8781451897892126474254) (lf 113813078204559) (lf 113813078204559)) (node (lf 14093889002893577404478) (lf 13556875338) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 3422773267) (lf 927841589735833654) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 11140382753) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 7453286328980669349910) (lf 5973385289) (lf 5973385289)) (node (lf 3277083) (lf 9003083072441500418116) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776331) (lf 7822104113566684741648) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094074909) (lf 9076545756577952743432) (lf 4094074909) (lf 4094074909)) (node (lf 565285) (lf 7453367395972985421850) (lf 565285) (lf 565285)) (lf 3457357))) (node (node (node (lf 4764852231) (lf 963859940119330832) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 7896107267041817853976) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 9076680866765797359628) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 134151559610406) (lf 2039929) (lf 2039929))) (node (node (lf 918828891648401546) (lf 900812295390167080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 32439150206995) (lf 7600842277067709333544) (lf 32439150206995) (lf 32439150206995)) (node (lf 7583965201) (lf 8781596013080202592270) (lf 7583965201) (lf 7583965201)) (node (lf 3162371) (lf 137454926381166) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 1080966176089964602) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 6051162634893771505672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569931) (lf 8781541974282720559126) (lf 14698569931) (lf 14698569931)) (node (lf 3260711) (lf 1107996566927278154) (lf 3260711) (lf 3260711))) (node (node (lf 10537361549) (lf 8043483061248158040088) (lf 10537361549) (lf 10537361549)) (node (lf 4228341815) (lf 7748515291257270468616) (lf 4228341815) (lf 4228341815)) (node (lf 62129722466349) (lf 9002956948562189631514) (lf 62129722466349) (lf 62129722466349)) (lf 3391835))) (node (node (node (lf 79791760605869320014209030) (lf 878304192119652376) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068316686594672459788) (lf 9372062965723380514840) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410416455883) (lf 6051225688587089690638) (lf 120410416455883) (lf 120410416455883)) (node (lf 1702429936701104186) (lf 9224281855247157641254) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 81605370723245044522893318) (lf 981879287706239020) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11363464596172608782372) (lf 9371765736944066543656) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544308438262711230532) (lf 6125057705276382412822) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3547567) (lf 9076689894855773044786) (lf 3547567) (lf 3547567))) (node (node (lf 100066162573463) (lf 1144026466477916236) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416639129) (lf 7453124191697502322696) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 7231862351899992031258) (lf 8389369941) (lf 8389369941)) (lf 3309875)) (node (node (lf 12819095707) (lf 9150296712871999160344) (lf 12819095707) (lf 12819095707)) (node (lf 17114325175) (lf 639588120148426764) (lf 17114325175) (lf 17114325175)) (node (lf 1144046262788374702) (lf 107763145932836) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3441009))) (node (node (node (lf 5033287691) (lf 900809546141335580) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221903) (lf 7896017197248293535772) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 8781397854696597929998) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298289549712696230074) (lf 108864805060676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175854089) (lf 1144009973803499566) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 9371873829932193398836) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713690646) (lf 8781397859094644441110) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3457297) (lf 9076897060438632464434) (lf 3457297) (lf 3457297))) (node (node (lf 50029859659795) (lf 1135024764781297750) (lf 50029859659795) (lf 50029859659795)) (node (lf 138001394393243) (lf 6125012661583527231496) (lf 138001394393243) (lf 138001394393243)) (node (lf 761945) (lf 108861986488346) (lf 761945) (lf 761945)) (lf 3547567)) (node (node (lf 2751766533) (lf 9297915701458217795608) (lf 2751766533) (lf 2751766533)) (node (lf 1515697) (lf 7231862344203410636812) (lf 1515697) (lf 1515697)) (node (lf 16577880243) (lf 7453367401470543560740) (lf 16577880243) (lf 16577880243)) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 878287698908119056) (lf 872488965) (lf 872488965)) (node (lf 95668787273890) (lf 7379517368183718068248) (lf 95668787273890) (lf 95668787273890)) (node (lf 47834058006599) (lf 9396125708) (lf 47834058006599) (lf 47834058006599)) (node (lf 69827109511223) (lf 1107975676206350372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86321394720907) (lf 954852741804097566) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702701) (lf 7896017198347805163550) (lf 11879702701) (lf 11879702701)) (node (lf 13893165199) (lf 7453367389375915655182) (lf 13893165199) (lf 13893165199)) (node (lf 140204578889919) (lf 137452510462026) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 14295474329) (lf 963877534855512118) (lf 14295474329) (lf 14295474329)) (node (lf 105015642841255) (lf 13288128545) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 9002812831175090257942) (lf 8120901657) (lf 8120901657)) (node (lf 3440925) (lf 7748542346939895201862) (lf 3440925) (lf 3440925))) (node (node (lf 837756402579759242) (lf 7379400270195359711248) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107741) (lf 111059801817096) (lf 8389107741) (lf 8389107741)) (node (lf 16711753897) (lf 9076680874462378754074) (lf 16711753897) (lf 16711753897)) (lf 3457359))) (node (node (node (lf 1122313) (lf 734172511369134104) (lf 1122313) (lf 1122313)) (node (lf 12416524455) (lf 9371846792941266337816) (lf 12416524455) (lf 12416524455)) (node (lf 12101460473106039078920) (lf 9002956940865608237068) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13872528070710125068344) (lf 7305712385186817523750) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 25840603766799) (lf 981877088682983464) (lf 25840603766799) (lf 25840603766799)) (node (lf 102816619602099) (lf 7379508369780556333096) (lf 102816619602099) (lf 102816619602099)) (node (lf 1522263958689046546) (lf 1098956382189486094) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 3227907) (lf 7305793456577180106802) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371463) (lf 918844286085726280) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515577) (lf 7748263089678137262088) (lf 1515577) (lf 1515577)) (node (lf 14698504347) (lf 9076707893861119770646) (lf 14698504347) (lf 14698504347)) (node (lf 3424553) (lf 9003083080138081812562) (lf 3424553) (lf 3424553))) (node (node (lf 103364630364300) (lf 6346391613663047041048) (lf 103364630364300) (lf 103364630364300)) (node (lf 4228309039) (lf 9224263824355973709832) (lf 4228309039) (lf 4228309039)) (node (lf 1957999) (lf 9224470999834437779482) (lf 1957999) (lf 1957999)) (lf 3408225))) (node (node (node (lf 110512261177481) (lf 963859940656201752) (lf 110512261177481) (lf 110512261177481)) (node (lf 846773498580074636) (lf 6862900449926877265948) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634004080183119200394) (lf 6125057700878335901710) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140204713140467) (lf 9076897053841562697766) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 96217938927759) (lf 810743601377476654) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025331) (lf 7896044225443127574568) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443416773) (lf 7305649325995941199894) (lf 16443416773) (lf 16443416773)) (node (lf 3227913) (lf 9002920932959310135346) (lf 3227913) (lf 3227913))) (node (node (lf 117659959279767) (lf 1135020366734786638) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622837) (lf 9002650693891923230728) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 738675008532152346) (lf 8389369885) (lf 8389369885)) (lf 3408183)) (node (node (lf 270367) (lf 6420223625954293252120) (lf 270367) (lf 270367)) (node (lf 516157) (lf 675616917167456268) (lf 516157) (lf 516157)) (node (lf 1974385) (lf 11006738468) (lf 1974385) (lf 1974385)) (lf 3539313))) (node (node (node (lf 13624254603) (lf 981874339434151964) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 6346436652957855711262) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758922892) (lf 107761669537806) (lf 13758922892) (lf 13758922892)) (node (lf 114852675792889672658288700) (lf 130855037943876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82209907429036952849072136) (lf 918833290969448500) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424767508503) (lf 9298113888429124780108) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 97866601611286) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227927) (lf 891820485607211076) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707979) (lf 1135026963804553306) (lf 50031738707979) (lf 50031738707979)) (node (lf 138001260109979) (lf 90169080578056) (lf 138001260109979) (lf 138001260109979)) (node (lf 663585) (lf 130852219371546) (lf 663585) (lf 663585)) (lf 3260743)) (node (node (lf 810742502202319010) (lf 7600833261072361553944) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663171) (lf 738667311950757900) (lf 1663171) (lf 1663171)) (node (lf 2007157) (lf 7453376408669798318116) (lf 2007157) (lf 2007157)) (lf 3342715)))) (node (node (node (node (lf 4630618117) (lf 783715955024183312) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 8043600154838469885976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468220762355195910) (lf 137448349712396) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1684415537855774774) (lf 9224471005331995918372) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 112710479093899) (lf 1116982328389730334) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686313) (lf 9371783745845017919518) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 9076680867865308987406) (lf 5436465229) (lf 5436465229)) (node (lf 17114783983) (lf 135254024044626) (lf 17114783983) (lf 17114783983))) (node (node (lf 14228357272) (lf 1135007172595253302) (lf 14228357272) (lf 14228357272)) (node (lf 135801968418983) (lf 1056876) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 7453367393773962166294) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408159) (lf 9224281872839343685702) (lf 3408159) (lf 3408159))) (node (node (lf 981886983952621706) (lf 8043618164838932889616) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091067) (lf 134149546344456) (lf 16980091067) (lf 16980091067)) (node (lf 16644636840) (lf 9002902905366661087258) (lf 16644636840) (lf 16644636840)) (lf 3293523))) (node (node (node (lf 22541666230281) (lf 756694357796782104) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 9150512885654113337368) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 6124994650483552600078) (lf 13490495625) (lf 13490495625)) (node (lf 16712114361) (lf 7748524314949199642662) (lf 16712114361) (lf 16712114361))) (node (node (lf 43432789794827) (lf 783720904101576748) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089971177462849698) (lf 8043591156435308150824) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 981902380739748034) (lf 9076897040647423164430) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 3293443) (lf 9002893911361545863218) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181778) (lf 963880282359513160) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 3825639465) (lf 5534662808028219293704) (lf 3825639465) (lf 3825639465)) (node (lf 138003407855771) (lf 9224317875248083648534) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375405) (lf 1126030756914511980) (lf 3375405) (lf 3375405))) (node (node (lf 10551681742394114621454) (lf 6862900447727854010392) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 8523341871) (lf 9002920909869565952008) (lf 8523341871) (lf 8523341871)) (node (lf 69826438094895) (lf 7305658340891777351716) (lf 69826438094895) (lf 69826438094895)) (lf 3514795))) (node (node (node (lf 109962438246537) (lf 1134996726496591896) (lf 109962438246537) (lf 109962438246537)) (node (lf 103365704188044) (lf 6420223628153316507676) (lf 103365704188044) (lf 103365704188044)) (node (lf 59928551710789) (lf 738668411462385678) (lf 59928551710789) (lf 59928551710789)) (node (lf 139105067163867) (lf 108863597101106) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 113811198828687) (lf 918829992434565166) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702322573477) (lf 9150512894450206359592) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587159) (lf 9076536757075279380502) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244301) (lf 9076743938051301589042) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028833030774792) (lf 1080980469741125716) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1531963) (lf 82472499068936) (lf 1531963) (lf 1531963)) (node (lf 1794207) (lf 6567788572444494970906) (lf 1794207) (lf 1794207)) (lf 3506491)) (node (node (lf 1351843) (lf 7379454317788934766616) (lf 1351843) (lf 1351843)) (node (lf 1056829) (lf 84671790792716) (lf 1056829) (lf 1056829)) (node (lf 16175194289) (lf 137449960325156) (lf 16175194289) (lf 16175194289)) (lf 3309943))) (node (node (node (lf 909811796654784651) (lf 756694358199435294) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1071961176731410574) (lf 6862945487022662680606) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 43435743043599) (lf 130851414065166) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980590836) (lf 111063962566726) (lf 16980590836) (lf 16980590836))) (node (node (lf 97316510998665) (lf 981883685752750132) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633258023) (lf 9395511308) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430036119) (lf 115458787917846) (lf 14430036119) (lf 14430036119)) (node (lf 3375385) (lf 9224263857341322543172) (lf 3375385) (lf 3375385))) (node (node (lf 85232590957988797898440714) (lf 1135043456478969976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126003273486450842) (lf 8781388844198808289288) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990851) (lf 7231925402294775332890) (lf 1990851) (lf 1990851)) (lf 3539273)) (node (node (lf 98967590576290) (lf 7379481339386699038744) (lf 98967590576290) (lf 98967590576290)) (node (lf 42336097181701) (lf 9224110704167666089996) (lf 42336097181701) (lf 42336097181701)) (node (lf 68727329169461) (lf 9076689887159191650340) (lf 68727329169461) (lf 68727329169461)) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (node (lf 1324087980348211239) (lf 9150368770466037219352) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5167947781) (lf 9076545758776975998988) (lf 5167947781) (lf 5167947781)) (node (lf 1135043461982863572) (lf 9002920925262728740900) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 42333143965709) (lf 819744752982736926) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703087) (lf 7895963155152276619294) (lf 7583703087) (lf 7583703087)) (node (lf 12322920481182758518798) (lf 7305712371992677990414) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 69827243729007) (lf 135253218738246) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1812127763) (lf 837769597188259894) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407757334) (lf 10335035418) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 137449020801046) (lf 5973401673) (lf 5973401673)) (node (lf 3162395) (lf 1071964470836559940) (lf 3162395) (lf 3162395))) (node (node (lf 102814874558603) (lf 6420151563962208682000) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124061) (lf 7748380183268449107976) (lf 4094124061) (lf 4094124061)) (node (lf 892965) (lf 8781451904489196240922) (lf 892965) (lf 892965)) (lf 3293515))) (node (node (node (lf 4764803079) (lf 918823943845543952) (lf 4764803079) (lf 4764803079)) (node (lf 10920724719606218129416) (lf 7600896311467144855576) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 117661570228418) (lf 9076599801972504543244) (lf 117661570228418) (lf 117661570228418)) (node (lf 1117028513516011702) (lf 111061815083046) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 112711552966797) (lf 810740302842593320) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 7600833269868454576168) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 9002920913168100835342) (lf 5436448785) (lf 5436448785)) (node (lf 1056893) (lf 16778215532) (lf 1056893) (lf 1056893))) (node (node (lf 1237015) (lf 963872585778118714) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 16778215457) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388745191374922) (lf 9224254824853300346902) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3162407) (lf 9224471024023693590598) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020239958042) (lf 7379400274593406222360) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 8781451894593591590920) (lf 16980091053) (lf 16980091053)) (node (lf 7584194637) (lf 9076707896060143026202) (lf 7584194637) (lf 7584194637)) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 819744752580083736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 9371909843336049639448) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486230763086635018) (lf 8781325797102559870990) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727731871803) (lf 7748542329347709157414) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 81605370651179753903570950) (lf 918828892922937388) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538661834789) (lf 7896026211044618059816) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 7453178242589612261398) (lf 51132995625029) (lf 51132995625029)) (node (lf 3449251) (lf 891810590002561074) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 963882481382768716) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639513) (lf 6567680476157833232392) (lf 8120639513) (lf 8120639513)) (node (lf 8389369947) (lf 9076897045045469675542) (lf 8389369947) (lf 8389369947)) (lf 3195187)) (node (node (lf 10671579287) (lf 7895918115857467949080) (lf 10671579287) (lf 10671579287)) (node (lf 17114325179) (lf 9224479997138087886856) (lf 17114325179) (lf 17114325179)) (node (lf 132507191861423) (lf 9076545771971115532324) (lf 132507191861423) (lf 132507191861423)) (lf 3309935))) (node (node (node (lf 1812045835) (lf 810737553593761820) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 7895963154052764991516) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 7305658328797149446158) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372081034555501134010) (lf 134152364916786) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 927837191354310794) (lf 1080959579020197934) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16443220149) (lf 7600842279266732589100) (lf 16443220149) (lf 16443220149)) (node (lf 65426780905495) (lf 7453232285785140805654) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 1125997771565662258) (lf 3260687) (lf 3260687))) (node (node (lf 32437673631771) (lf 981902379597906006) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091610) (lf 9002686722688942260232) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1695903) (lf 9224119719063502241818) (lf 1695903) (lf 1695903)) (lf 3473729)) (node (node (lf 24741763391493) (lf 8043537104443686584344) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564849) (lf 6125057699778824273932) (lf 1564849) (lf 1564849)) (node (lf 16443662515) (lf 9002812838871671652388) (lf 16443662515) (lf 16443662515)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 734170311808974864) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 7600869289869380583448) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561655931074) (lf 108861046964236) (lf 116561655931074) (lf 116561655931074)) (node (lf 1135043461982617780) (lf 9076743930354720194596) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 81000833945388945089052676) (lf 900827138461597726) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670225) (lf 7527055295275178770462) (lf 3288670225) (lf 3288670225)) (node (lf 16040714443) (lf 9002812826777043746830) (lf 16040714443) (lf 16040714443)) (node (lf 14093889002893308969022) (lf 130855440597066) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 5570256915) (lf 927848737836482614) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 11945787425) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 7748434234160559046678) (lf 8120901717) (lf 8120901717)) (node (lf 3293467) (lf 9076870048736472842308) (lf 3293467) (lf 3293467))) (node (node (lf 120407194820747) (lf 7895891089861657165840) (lf 120407194820747) (lf 120407194820747)) (node (lf 8389107765) (lf 97865662087176) (lf 8389107765) (lf 8389107765)) (node (lf 16712081609) (lf 7748515301152875118618) (lf 16712081609) (lf 16712081609)) (lf 3490125))) (node (node (node (lf 2617434119) (lf 981874338628845584) (lf 2617434119) (lf 2617434119)) (node (lf 11342766245) (lf 8043681219631762702360) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453641) (lf 9224254819355742208012) (lf 44535120453641) (lf 44535120453641)) (node (lf 13872528070710259515448) (lf 135251071254566) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 918828892453707914) (lf 918826693899681832) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1378131176279400466) (lf 7895990182247599030312) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1728595) (lf 9002956941965119864846) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 135256305746036) (lf 3187075) (lf 3187075))) (node (node (lf 30238650327059) (lf 1116994973108994106) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 76974940848136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16846119123) (lf 9076689879462610255894) (lf 16846119123) (lf 16846119123)) (node (lf 3309863) (lf 9003083075740035301450) (lf 3309863) (lf 3309863))) (node (node (lf 12684861595) (lf 9297861658262689251352) (lf 12684861595) (lf 12684861595)) (node (lf 4228341807) (lf 882780301003620360) (lf 4228341807) (lf 4228341807)) (node (lf 8389501005) (lf 1098962979259252762) (lf 8389501005) (lf 8389501005)) (lf 3490139))) (node (node (node (lf 79791760605869320014209028) (lf 900809545872900120) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90673421238059478307602444) (lf 6198817663272125448220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 113813212455051) (lf 6125012664882062114830) (lf 113813212455051) (lf 113813212455051)) (node (lf 13946306041455445753914) (lf 9076743931454231822374) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 87420906365067) (lf 1080958479508570156) (lf 87420906365067) (lf 87420906365067)) (node (lf 11363716799950966136882) (lf 7527109343968265453608) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134704470319301) (lf 90170020102166) (lf 134704470319301) (lf 134704470319301)) (node (lf 3383707) (lf 7748542335944778924082) (lf 3383707) (lf 3383707))) (node (node (lf 117658348617879) (lf 963883580894396494) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622839) (lf 7748272096877392019464) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 7305649328194964455450) (lf 6241820701) (lf 6241820701)) (lf 3326259)) (node (node (lf 10671546511) (lf 9297870665461944008728) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 82472767504396) (lf 12819226783) (lf 12819226783)) (node (lf 1080995317913600174) (lf 108862657576996) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3457393))) (node (node (node (lf 5033385995) (lf 918823944650850332) (lf 5033385995) (lf 5033385995)) (node (lf 105015105872015) (lf 7822338307344378200092) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758972100) (lf 9002758783581515202574) (lf 13758972100) (lf 13758972100)) (node (lf 9372076526007534436538) (lf 111063828348996) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 44531361898505) (lf 819754099167117364) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772796967) (lf 9371783759039157452854) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134471) (lf 9002758787979561713686) (lf 14430134471) (lf 14430134471)) (node (lf 3490065) (lf 9224471013028577312818) (lf 3490065) (lf 3490065))) (node (node (lf 32437673615371) (lf 1144031964036055126) (lf 32437673615371) (lf 32437673615371)) (node (lf 105015911276699) (lf 84671522357256) (lf 105015911276699) (lf 105015911276699)) (node (lf 1056861) (lf 111061009776666) (lf 1056861) (lf 1056861)) (lf 3162439)) (node (node (lf 3557138469) (lf 9371702677753190219800) (lf 3557138469) (lf 3557138469)) (node (lf 104466222612656) (lf 7305649320498383061004) (lf 104466222612656) (lf 104466222612656)) (node (lf 16846315731) (lf 8781532974780047196196) (lf 16846315731) (lf 16846315731)) (lf 3244411)))) (node (node (node (node (lf 2483101701) (lf 734173610343907344) (lf 2483101701) (lf 2483101701)) (node (lf 100066833784994) (lf 7600878297068635340824) (lf 100066833784994) (lf 100066833784994)) (node (lf 47834057990151) (lf 130851279847436) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528440148023) (lf 1125990074984267812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95117487743115) (lf 963859941058854942) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702697) (lf 8043591150937750011934) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 882783599538503694) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114816751) (lf 14093746258) (lf 17114816751) (lf 17114816751))) (node (node (lf 14295670937) (lf 981884785264377910) (lf 14295670937) (lf 14295670937)) (node (lf 105015642841239) (lf 13556596769) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 9076599807470062682134) (lf 1794139) (lf 1794139)) (node (lf 3473693) (lf 909835983628353606) (lf 3473693) (lf 3473693))) (node (node (lf 981871590655615114) (lf 7600761199080276983824) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685107381) (lf 115457848393736) (lf 12685107381) (lf 12685107381)) (node (lf 16644964552) (lf 9224254827052323602458) (lf 16644964552) (lf 16644964552)) (lf 3195219))) (node (node (node (lf 13745036271621) (lf 878287699444989976) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342766217) (lf 7822347312344609701912) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 1071933684510982156) (lf 13490512069) (lf 13490512069)) (node (lf 16712130805) (lf 8781451911086266007590) (lf 16712130805) (lf 16712130805))) (node (node (lf 43432789811215) (lf 1080956280485314600) (lf 43432789811215) (lf 43432789811215)) (node (lf 133602945179827) (lf 7600869298665473605672) (lf 133602945179827) (lf 133602945179827)) (node (lf 1522266157712302098) (lf 1107963581578444814) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 3252619) (lf 7748515314347014651954) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 918844288233209928) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 630578721870413832) (lf 3825655861) (lf 3825655861)) (node (lf 16846119067) (lf 945838392368316438) (lf 16846119067) (lf 16846119067)) (node (lf 3457321) (lf 9076870056433054236754) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 6420178589958019465240) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 7748542312855034740744) (lf 4228309023) (lf 4228309023)) (node (lf 69826572574799) (lf 91270471270436) (lf 69826572574799) (lf 69826572574799)) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 963877532842246168) (lf 110512261243017) (lf 110512261243017)) (node (lf 103365905588388) (lf 9150296715071022415900) (lf 103365905588388) (lf 103365905588388)) (node (lf 8634058123378647646346) (lf 90169483231246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204713140459) (lf 9224471006431507546150) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 113810124972175) (lf 819750800632234030) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685058227) (lf 8043618178033072422952) (lf 12685058227) (lf 12685058227)) (node (lf 134154714497220) (lf 7453223278585886048278) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293449) (lf 9224281861844227407922) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 1144027565989544014) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 9224011622776840503304) (lf 12416524441) (lf 12416524441)) (node (lf 1794263) (lf 9002749782979330211866) (lf 1794263) (lf 1794263)) (lf 3506487)) (node (node (lf 270365) (lf 6641584554839210524696) (lf 270365) (lf 270365)) (node (lf 516145) (lf 9076473701182937939980) (lf 516145) (lf 516145)) (node (lf 111225898279995991998988336) (lf 130852890460196) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211639))) (node (node (node (lf 10403045515) (lf 1116982328255512604) (lf 10403045515) (lf 10403045515)) (node (lf 855780697969049742) (lf 6420223629252828135454) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 111060204470286) (lf 1695823) (lf 1695823)) (node (lf 114852675792889672121417788) (lf 134153572876356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849055752) (lf 927840490224205876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307680295) (lf 9127075848) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 107762206408726) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 8781541999571487998020) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 1144034163059310682) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 6567779555349635563528) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12987084339227268874272) (lf 134150754304026) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3293511)) (node (node (lf 810742502202319010) (lf 6641611576436974796824) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1728707) (lf 8781388846397831544844) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 7748524313849688014884) (lf 68727597867093) (lf 68727597867093)) (lf 3375485)))) (node (node (node (node (lf 4630814725) (lf 810737552788455440) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 9150404799263056248856) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468220762757849094) (lf 7231925394598193938444) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 140204444672183) (lf 9224480012531250675748) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 112711552835723) (lf 1134996726899245086) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686289) (lf 9150512888952648220702) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 7748524301755060109326) (lf 5436465225) (lf 5436465225)) (node (lf 140204310388927) (lf 137453047332946) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116560313417880) (lf 1144014371850010678) (lf 116560313417880) (lf 116560313417880)) (node (lf 135801968418967) (lf 15972810785) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694859) (lf 882787997585014806) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440927) (lf 8781596043866528170054) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 135249057988616) (lf 12685058221) (lf 12685058221)) (node (lf 16846282987) (lf 9224263834251578359834) (lf 16846282987) (lf 16846282987)) (lf 3342675))) (node (node (node (lf 40133852274697) (lf 878294296514854936) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524453) (lf 9371873814539030609944) (lf 12416524453) (lf 12416524453)) (node (lf 110514207752328) (lf 82472901722126) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905708437688) (lf 891803992932794406) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 43433863536651) (lf 810742501865848876) (lf 43433863536651) (lf 43433863536651)) (node (lf 1089973376486105250) (lf 9150395800859894513704) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1089988771796639938) (lf 6125012669280108625942) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 3318163) (lf 9076680887656518287410) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546404981246148614) (lf 981894680869027912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 5682236760618164142088) (lf 3825639449) (lf 3825639449)) (node (lf 138003407790235) (lf 1071939182069121046) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391789) (lf 1108019656671527020) (lf 3391789) (lf 3391789))) (node (node (lf 10551816850933027127318) (lf 7379409281792660979736) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8523341855) (lf 9002956938666584981512) (lf 8523341855) (lf 8523341855)) (node (lf 1648379043718479918) (lf 7453232293481722200100) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3178861))) (node (node (node (lf 109962438312073) (lf 1144003925751349272) (lf 109962438312073) (lf 109962438312073)) (node (lf 1433647) (lf 6641584557038233780252) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 8781388847497343172622) (lf 42336231399437) (lf 42336231399437)) (node (lf 139105067032763) (lf 111062620389426) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 783713206245908618) (lf 927837191689322542) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443154611) (lf 7896161319033439420456) (lf 16443154611) (lf 16443154611)) (node (lf 48934106488855) (lf 9224110709665224228886) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 9224317890641246437426) (lf 3293453) (lf 3293453))) (node (node (lf 10268893321) (lf 1117009266760155220) (lf 10268893321) (lf 10268893321)) (node (lf 33539064487963) (lf 6567716504954852261896) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761487) (lf 7453232287984164061210) (lf 1761487) (lf 1761487)) (lf 3350935)) (node (node (lf 1368227) (lf 7527028270378879615000) (lf 1368227) (lf 1368227)) (node (lf 401441) (lf 6567734521552385032204) (lf 401441) (lf 401441)) (node (lf 16175186096) (lf 7231925407792333471780) (lf 16175186096) (lf 16175186096)) (lf 3342711))) (node (node (node (lf 1155085) (lf 774708756708950046) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 7379454321087469649950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197556239) (lf 134149948997646) (lf 61028197556239) (lf 61028197556239)) (node (lf 139105000128700) (lf 115462009143366) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 79724123619464) (lf 1080962877555081268) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633258007) (lf 738668412871671822) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577650839) (lf 10067214358) (lf 16577650839) (lf 16577650839)) (node (lf 3408153) (lf 7748542345840383574084) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 1144050655733727352) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126004372998078618) (lf 9076536749378697986056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 7305712378589747757082) (lf 1990819) (lf 1990819)) (lf 3162443)) (node (node (lf 1368103) (lf 7600842268271616311320) (lf 1368103) (lf 1368103)) (node (lf 5704851525) (lf 91268860657676) (lf 5704851525) (lf 5704851525)) (node (lf 139104933028053) (lf 9224263839749136498724) (lf 139104933028053) (lf 139104933028053)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p34416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfa3c5c1e1002201d439fce8f1d263a542f6864d8b3e16022b6ce6f0843122c73a4301807206e400180011f8e15b428b8039006e06e47d4830505da06840cf80e90032001400083011f8a11fc23e85210a4a082439686bb0dee04ec26c8e8107e6193473d8e75084239e2326ce971faa3a92180c03900020c043df86af1f9513a631b8626884317b4241430188ee13a41ca83dd0ada05ac28b8017002a076c0768039006e06e47d4873f060a0bb40d08019000a0004180847f0886148429285b30baa160c104872d0d761bdc09d84d90842004432685e70be23ac2326c4c31d323a7c74e84838d2218aa210c1e1084211a61f88012884339ec73a8f611cf10c062a48017002a076c0768039006e3ea439f8301060a067c000820908ee145c01b80ed01de076c0748019002a001400087290e5a1acc35d87eb0dee04ec26c8fc908d2120c055845b0b6616dc32684830ae60fcc3c8878b08411e4623684590b4639ea3c5c4371cdd15ce736846d1cf9120e0088075084e39f2234c4830f221b3c3c587cb08d217642d944e98ada152400b801503b603b401c803703723ea439f830105e6067c7ec856f03561b3c38987170f4a1b1436487630f1a3efc01c81b9000600047e386ab0ae600e401b81b91f520c1407780e900320054002800108d23f7435787bf0b663f142748faf027513a623e852109d13f760008fcb8e4e0822234c44308d115b601c81b9000600042b68fc7819a1b9435b872b04113f167e38fcb015515b601c81b9000a000c000856d070e3f127d8c3f308413d86348859f0b9515b601c81b90342001400180011f8a00540ed80ed007200dc7d4856f0d9e20043d2875905e60c047ec83050552001400083631ec2120410487290e5a1acc35d87970fd61bdc325813b0d4a0f843b186c50e2606ac2b6854f1f613d867d48301060a00047ed864b1ec21faa7e2cfc502fd3f6e352868e8adf1c443b0856e9fb31a9c2aa83e103561d8c7ebc7fb0e253eae35585d90ecf0f843e787d10ecd2c462c18eae8e7f0e44126873f0e821b1436487630e2e15be7d58fbe834306e401b803901da0014000856f0342099413180b916223f4617d8fc09f973a342368e729f8f01d47464b11833e00ec01b803903b603a400c800500022c441c383951f8e3f3c28b85211f8200640748e631f8e00ec01b800300020c147e8841b1fae02ac22d84470efe1abc3df8fca9faf004472d8e691cc23f562f58fd389a213027e8c005000600043b887750d661aec3c086f7088e04ec22d84d9015600447348e610bd6130a7e7c005000605fc38686bb0f0a112a7e3cfc70156396c2368e5e9f8f01d472f4b11962200140008fc11f7300541828fbf0ec21d8c36786c50eb21e944008713035615b42a4854f0aaa1a3c002800300023ee420d8fc706c605fc384870b0d661adc37987991f6204ea7e3c00500023f1c274813b0de61acc3f5864a9f8f001425b864b1f871e643f7c7d90fdd3ee600280030ee21acc38487eb02fe192c1b141a1837215bc0cf8037007200140018fa905f62c447dc8387072a06847e3817f1cc600e401b8fa905f60c041828001041203a401b80ef03b60064002800300021c9c394872b0e5a1abc35986b70d761efc3f586e50dee03347e1813a89bf138c26f85270aee1eac40187b29f87136423b8b111f923f0c055845b1f9716cc2ea85831f953f361f8843708413f2e72d8e691cba399c31b8f7c9f931204271847d09be15dc3d986cf0f562004293868f0c993f1e01c80011f8b3d843844fc38022109c72e4fb9807200dc0dc8fa906020bec2b7819f01da076c00a80011f7e1d843b187670d9e1b1436487590e261f3c0d585490aa6155410480ed01de03a400c80050006000439387290e561abc35986b70f7e1c243c087eb0dca05fc06683631f863ee42248ed09f8716cc32585b70bb115be01b803901da076c00a8017000a00041c8824d0e7e1d0436286c90ec61c5c0d5856f1f7e3f0609c86f70d761cb41054fbf85e60c041f04fbd90061e927ddc7cb184b200c3c8463983c20ae416085ed0be20b6c70f4125984e30945f58c1f0bc21354174860b024a18e40b14fb980ea02ac2368eb89f6f07747b14fb585d207f27d9c627184d3ec625b84e89f5f1bdc35d872d04113eb63a887530d8a1b1c3b1871507c23eae2b781aa9f530014000820502723e9e3968fa58f8a1bda7d1cf9508351dde3d887769f433d9438546bf801a1af635f86bc9ea73d4c20d4f9f8d861cc27cec731083e3e6e36187789f331fb43714f719ee208327cbc4f702a93e563bb87b10e5d3e4e3c0844a9f2312e47c7cf8b083d3e36270841f1e8a3e2e3b88f898fda1e5a3c1c7d90f053e1e17e82b29f0b07842f885809f070fd423684109f030ac47bb84b68f3b1ec43ce4f7f8f8a1e6a7bec4370b2d3dee019820a9ef312e41598f778f3a1ec43a64f75805609941064f738fda1d1a7b8c7290d661d1c1594f6f85860ac27b6c2cb05611b663f486d89ed71344091474b8f8a1d2a7b4c4491ecf00343c18f658fb21ad27b1c2db03f93d867a482089ebf1ec43c34f5d88ba11227adc06f08953d6623d8f5788963d5620f8f539e9a1e027a8c40b08dd3d3e03880129e9b1fb43b84f4b89ee130a7a4c7ed0e513d1e23d841e9e8b043c25c4f43806608327a0c1df04ed) (ReplayFast.packedGroup 6 0x58c08e89bf081608bc7114fd9824e2a3c17281b902ca02cc7e58fd3024e3f560b1811d1ea226fa7e9c3c5079e159c0b18fd1944e02e44fd4fcb86ee074c0b189bc9f8f29f41ab89bc9f8b1c641f086cb0ed11e2e0cf878b1f830774170811b06ae07ea3c5c19f006a02cc01c8037024e05940dc81a104a61e2c1c381db002a2a3c17481f30d063edc353855503561c6436587ff0cee160c33a4fb782c627b27c4ce631ec7160c7334ed58b0638aa768ced10b063b5270ec5831d211e2e70e878b07ca0b840e9811b06ae29f270ec3771f8a0f9454781f31b7f058c4d94acf87820dda3c5ca8f03e6058c4ed46bb83ba0b8411581fa8c97058c4db45739c3a160c70b444d87e23f4a108c2df0d0506860d0819f0372049c01b8017006a001400082110bda17c42f9844d1c3e3844272813b097215be7c486f2889b07842b7421183420784092819f037200dc059800500060004108844d0ae602e4325457383c205940938037007203a400b80050006000435d82ed02721bcc35987090f0205fc1ae82bf0f160d241cf8db7062a074c2b983ee8d7707840b2803901d2001400182c1057a0d747e2817f0e1a1aec3c2878b072e005c2b98ddd06e20b4c1f747bf86ba3f3a3c5c0b108b6112239fce070d6f160c7014573852a0a7453b444d834206e40f08037000a000c000878b05da04e437986b30e1205fc1ae82db057d06860f08125033e049c00b80351b7e14840d085f10be6384472882db159e07ea0d0cdbf0a421adc05c8517024a067c0dc8019002e0684008844d1b9a005c39f444d833e049428b8dbf0a42049c00c8017006a1e2c3df8035089a3f020d0c1270032005c01a85730f7e068439f457381d202ac22d8037000a000c000878b05da04e42b986f29b7f1adc12f8125033e049c00b8035042217c47b180751c9a382c2268dbe9ec715f43614dbf83c2393410982db159f08ac5474211824a005c7e3807504223eda226c2db08992a3e0b1811a8423005c7e582108d6f07840cf8127002e00d46df85210d6e17c42f9856f1c211ade6df85211f8e00440b5851703c204940cf81b902ca049c01b80390166006400b8035000a000c0008fd105da04e437a86b70dca033422187bf1f821cfc7b1809f151e0ad40f98ace951f078415f81fb1f8a083c5474fd19b7e14847e380110a2e04940cf81270032005c01a878b0e7e1efa6dfcfc700ea07840928165002e3f446df85f11c9a382c10c82db03fa0ae412983c306f53f4600b8fcb1f6f3edc6e84fcb9c4e374418483151f93094c12883ee9b7f3f1c03a81e1002e0af416d8dd08423078416082bd072e1e2c6df8e0b06e20b4c1f78295053a08427e3c125033e049c7e3478b83c21e2a7e3c1e10032005c01a84690f7d3f161e281d28dc71b8c3f687809f830fc47e98e2898470fc42c047bf83c2388c73d8dcd0be20b6c15e844d82360c240b141a187e20fdc7384125889a068401c8037037200543df85270032005c01a8127033e308c0924fbf8f061e62611c01518453ee63d887f29847160c6114faf819a1fae17987728f7f00140008fd0889b068401c80370372149c0cf8127002a005c01a844c8f4b3d243c046af9f1612e2325c44b1f9e1e041ae86b305821bcc17681388adf0b6c08d81fb09bf0d5c0b14451872a3f62226c1e118362fa42f682db057a046c186816288430334180c72b05e71f6437241a1807200dc0dc8527033e00ec07680ef03b603a40d0830104ca098c05c8421089a114400a8005000600047e7844b070e1e043c286b30d761bcc3f8813905e615bc7ec86cf0c9620047ed4451855200dc0ed800308a2112a26ec4dd0aed114600a8005000600043c087850d661aec379870d0f49113601c80370a4e03a400c80170a2e148429284df00221abc058844d1cf639d473c8dcd1ce217c4348859f04a6130426986830cc9113601c80370a4e1134228478b85b60af239fcfd31ba51abe00881e100321abc73d8e750def17c432646af88b6078400b80050006000422885f1088e1e0435986f3027604e426c82ed09860af416d8dd289bf00e401b8527007603a400180ab08b6137c7d785b38ee215ce3598781088d137e00c84df1cf639e47368e710be215b61f984f50985137e0f0846888a30fc474f8fd51d6511361f881e10be216042cf8fd31d31108612f82a9033e059400c80171f8a137c21086410ae602a4055824908b616cc7d7856d03c21cfc228846d089a39d473c8dcd0ba617b412982db0d3e0dec15f45b3802a001400180010ede1dc43ba86af0d661aec3df87090dee05fc09c838705e63ee47ec86ab0b6515ce0f080751ba21cfc7b1456d815202ac2b983f30e7e11b42b6473f83c23a4c6e885ed04a60b6c15f82bd06320dea210c2a9033e00643f58faf0f161084055857307e61cfc228846d089a39ec73a8e790d22174a7d7c00108351fae00a8005000600043b887750d661aec38486f70f4b05fc09c838706c615bc3c8c8030eb1149e0028001060a3f0226fc5170032137c291852707e20fd473745278a4e1b0e0f080128a4f004403a8e930a4e39ba2b6ce750ada168422c45279d1617b47e944df8a92145c0cf8019002a0014000842108361de436186fb027604e427184df0a4e0f743d588030add10863c580ab0f1615cc1f9873f08da10843c8473f83c2)) (q (ReplayFast.packedGroup 6 0xcd40b28019002e0d4c1ab834d06b6293c53d8a791516045454285fb0a1e093c1c58a75202e2a042a58a7c849f1aa416887510d8a1d8c3f083e1060618c2108c73d04220f8c0dc8037006a005c00a801901de03b401c803b024a3f74293899f137e26cc08c89c5202626d480c89c107ba093c7f743dda03200d400b8015003200dc0ed80ef007206e40928fdd0a4e267c4d9821107c61cf48098119138a27042a589b5024e0014001800107ba0e144de817707861c2432586b301721bcc4e1813b099615644e45019837200dc01a8165024a3f74293899f04220f8c41c883b17f1404e08c81b9107220ec0b281f3202e10448098beca02f029c0da473d806a005c0ed80ed007200dc01d81b9024a3f7429389bf024e08444dc8fcb0c9602e44e189b3202e26d42c9873d1395132e28284b10aee132c3da87a18ff61e823ddc6cb0f7615da7e5c3c31f9626f280bc21107c606e401b803502ca04947ee8527133e405641c883b036a404e04d80129f970eac1e483d113762744707c6a515191e3e6fe84e31c1d08460dc8037006a005c00a801901de03b401c8165024a3f74293899f0f1e0e844d98839107602cc08c89c51b7e26d41f782a51396084412789c117f32fe40da424f8a9616b41274bf9813a004a108c035006e049c01c89b3133e0e846df89b502ca0e141c989cf04223f2a3c7c1b9006e00d400b8015003203bc0768039007604947ee8527137226fc4d98839133e404c1c083a5075206cc4da89cf0e8627043c7840b138a07f42fe8bf90b2a183a3c7c1fd17d91d0e2a885b1049f093c23587430f7a1e3a809c1db01da00dc0dc8125006a00e47ee8527137226cc09383ef053a0a9414b89b51396192c05c89c30e7b1aac1c58015002e001400180010ab215942af89c913a2271c1de85b9202204e437986b30e1205dc324824d0d1a402c39e5011866e1864807c3e11fb640363b0900b90062002804c7091fa71fb43794527806a005c0ed80ed007200dc01d8165037204947ee81270166074c1e583cf07a63f4c1d583e30ac6159c4d181b51fbe3f843528a8d1f5a401c29389d501722782803c9fd017228aa293c037002e149c2ca86291bb6401630a86191489384670885211c15149e08c80370072006416d8595200608bc3148e230a4e0bec75f500387e23f0404e8410951b0e0c19b82ab07c22a341664ff98ff61d427f0ca09017228fa7efc9f90172285a7e0c1dd08d13eb64fb80b9141d268e4d180b913512fae16883e1151b1d443fd876294fb1aa40d0c4cd0f421b143da8576824b06e40b28127006e00e407681db0166005400b81a10c82049419a83e507d2074c53e89b306a20d2c4dc89bb1f5a0dec7e34a7d87d20f941ab8fc106f629f2092c1a1024a06e4093803b006e00e407781db006a3f7c7ee89b3151a2faa5ffc36113792fae4df8641033e006400a801717d62ffc5f68fe102392ffe320819f023a3f847f84beb802a005c7fc8bff05ae0e5c17289bd06c22faa7fdc4b717cf05fc3cc870b8fb21c2a546c035006e049c7ef81b90076005c00a801903b603bc01c81a11fba26fc4d98be71ff20f8c5468641033e04746e68fe187c613547fd867f072a273a546c641033e05940f982db136a0df41c889bd023a3fec5464be7806a00dc7ef803b137e00e40cf80e90166006400b811b17ce3f8416b8397137a0d846e54fe18c82067c08e8dcd033e059420584d1015601d41bd8541137a05ac4e44be7937e26cc0cf81f30162059417282db023a3f2c2058a8d86c2396a0d0c1b902ca049c01b80390166006400a801703422f9c1f281d3033e3f841f683e9033e0d4c1ab835b10fa2a2c53c81231ffa07d45f684d517f217e43418a8c9ffb07ec12a4ffb881613544e0855303561c5c364878d08d61a0c4e785a91fdf164c4e54be7806a005c00a8019007200dc01d81250342049c7ef8fef07c6067c0dc8fdd107226cc4df8ffb02362f9c0cf811b023a3ff45f684d505d53ff61178ffca0030e4420589c10aa606ac38b86c90e82093c2d88fff8d06273a7fec9b51806102c2c989c1139616b46024be785b62ff47fb8be69ff700dc01a81271fbe06e401c8017002a00640d081251fde3f744d98839033e3fec0f98bed17fa2f9c08e8ff709aa1e2a7fdc0351fba3fe60cf811a9fef0dc418a85f105813fbe0dc8fee9feb16544e64ff3939e17e44e64fef833e3f744d98fef02353fc61178c029fdf2ffc1728be897ff2ffc1f7822917d13fb61cf83ee9fd70a741cf81f304a93eb61c68fac9fd307cc12b4fe783560b4438a8fe58fca1d4a7f1c5e90b013f7e0b280b303a63f4c0b58fde8f1707cc1cf82ea834306840cf81b902ca049c01b803901da076c0598015002e1e2c1f283e903a60ddc7e38fc11fc326cc7eac35102353f061c3833506a60d5c1a68a7914f63eb615583ad1f5a0b323c5c78b0342067c0dc8127007600dc01c80e90166006400b80351f8202c405480751faa0f8c7ee811d02360bac26a8dcc9fbb049c0b14fd5833e05940e98fd49f8305940598fc11fb30f8c1f382569f83074c0b1811b13660e7c14e82569b7f0e7c14e83ee8f170684092819f007600dc01c8019006a1e2c7e0819f01d202a403a80b1033e06e409380b31fb205ac7ee8dbf1fbf0f3c2ae856702c6281405c8a3a9fbb05940e98dbf9b7e) (ReplayFast.packedGroup 6 0xb0c29484dd024a00dc01c80e90032005400b8035023a1eac3c58bd917c20b6c268859517be2f8c2b2855f064618a43478be48647001400082ed055e1d1c35986f30e5204fc09c84e5016a2f94102832317b51e2e08e83e701661e2c51a8d4d087e08bc249827a8f1704743c58d6a8f57137408e89f30a520f9c1268125006e03b40598019002a005c01a8a8d17b22f840f982e90f560f447e089a3045e09ec2c985a10b95268e059807c8f570f8c0ed89a313ea400405a87aa951b04740748a351a9a07cc17480a9002210fc26b84ef084d28d61f383e308163fa4058478b87ce289426a840b016207cc3c58247062a08624f9c4dd02351c4e09b8a168a5313741268125007600dc07681db0166005429489bf134e02d40dd80b713fa28ac08d82f585ea36fc4f942f5852e0e440d187110e261b3c36288010ec609dc13e820f0b6a172450a8a350d4a3f6c17a83e08a5313741268125006e006400a80170236049c074811d0a522f6417282db07de2f7c14b822917b60ca417d89f9937602d44fc45299b7e14a405847b589c628e23d5c0b713fd14a62058d4d05ca08ec1f744dd824e00d40b1433b944a004a10cc219048d0b361f8840e849b0494093803b006e00e407680ef03b602cc00c8015002e00d4166824d066a0f940e9855d0ac6159c2b4833b0306060426e89ef13ce27944ed86a507661924294834f069227ac4eb861307061b1e3458639a01a0f82294c9ef0d4a279426589e313b21cf408c89d689bb0fb41f281db01660d441a583590afa293426e85291e82004a294c3f107e610fa26ec1db1f5a3f7c39e8fd0867715a42b1855d07d2076c7ea89a113de279c4f286a50a92132c0d289e30e221c4c36786c50f561ed42bb84dd0a1214a44f586410c861b1c4f6424d859a00dc01c824d079e0cec31c43d38302004a19dc567067609341e983cf07960f141f182cd024a00ec01b80ed03b6006400b8fdf200e3f847e886a50e7a3eb42b181cd0b2a401431481b5023229a66ca90031ab128960ee81df048d1d6608c81ad185a1d061f88410867709341e782cd006e00e419d863993aa02e42b389e0867709341668125007600dc07680150ace0f4c1e783cb078a0eac31c42f1934e28d45128a150d4a0e1c0d187110e261b3c36287590ec60f8419d82f114620d9432086451466180433f468f89ca0bfc50d463983b63f7c8038fe11fa2268c352838703461c4c362876307c20cec2ca8a3d0172281a2bec68f14690ade1f98012849b0b34093803b006e00e407680ef03b602cc00c8015002e074c2ae85630ace15a4126818103061d0415b89ef13ce279435284cb0232278a15bc3a107de049c14b90070c7216542be82b70c46292611983308c730a5c7e88fe107423f7c2ca90050c7206b43148c2717f60bec1148c068c73078416086390bce17c432486450cfe29223a0c74114bf20f441f8012945f17b415f47418e82076c517900705f2297c2934a2f83b6165451782971f5a3f4439e8fdf14be15f6196832903be15f43114a5f83c20afc2bec57d002528be0d783ee849b15a42b1855d059a049401b803901de076c00c801514be09344d089ef13ce27943528549099606944f187110e261b3c36287ab0f6a15dc26e85090a5227ac32086490c86180c4ed89ed072e19fa126c569059a00ec01b824d0e831a945268595146909360938a5f0ad2159c2b1855d059a049401d803701da076c00a80170e8209348038a69145d093600b801501da00dc0938125059a297c3a080b303a6159c2b1855d003236fc0ed824d01d236fc53383ef033601ec535c11d05ca2fb45f8843709a22fbc5f984e308fa28e2534c2970a4e0b5c1f74a6780e602a2517ca2d134e28bc51a8a25142a18642a483b30c920694345900b0e211d062b381db072e0fbc14e824d852e268c4fa839103461c5c3648741049929862f4862293eb27c405c89f4949b1a943548a4c94bf0b3408d46c78bfe19fa347c6a505f1149e107832885f32854506873d14490b360db8127007203b407781db0166006400b80351fba0cd41f283ed06a60d5c1a6835b03a615742b185670ad20be41668183022a149c347873d15922b1c2658ac48d1f2b5456b84cb15a5149e55e8ab909962aea166c03905f2049407680b3002a005c293868f059a066a347c00f07ab085c13b42f98d4a1aa457242cd86ba049401b803901da03bc0ed80b3002a005c29383d5059a068c5358a6714be29841dc90110b6a09f2166c017000a000438987150d8a1b1c3b1875307c21a3c16682f902720acc532cf730de51a3e56083b915650f561ea8a6514d6299c5308a690c2a142413e85b50d1e201c540c6330fc71b1c3f14a65871a2af455f8abb0a9214240d289c18aee1c4c3fd87b48a4f076c29389c1071a068c38987150d8a1b1c3b1875307c20b3417c8acd077a2aaa4e0ca6501722972293caa901722ada265c54309950c0e7e281a28423077c10c412583b603bc0768039006e06e409282110166049c0b283e503a60c0c4d98359139a00040028003002e0d444dc834b13761aa439e81770e121acc379813b0a120fa419a8527049e17d42fc8ffe8e7b0eb4546452783b603bc0768039006e06e409282110166049c0b283e503a60c0c4d983511372267c1f4838b202a26d21eec09b107220ec009430387d2))) (q (q (ReplayFast.packedGroup 6 0x157c4f2813713b20f2417c83ef052a07d419d81ad17da13445f9843709c62fba19dcd4d09a2354c27184371a9d0be641e89dd07020e941d481f513a63edc3a189df081606bc6a642198162093401d803701da076c0598017006a3f7410c89bf016a02dc4fe8a2b06760be22bec18900250cee1d0829707de0f2450a81370abe28b217cc2970afa0fbc2be829707360ea451986a710020be210cc035002e005400c80ef006e09340588fdd024a049c10c833b016e06ec0ed80b30c960a5c1d083ef07a20f0c1e485950d8a157c51f8a27142e28f430a8119146e143c3ac855714751b161d0829707de0f441e183c90b2a2934362855902321bcc50d8a45148e28a45208a430a1e40143ac46f3826e28642658a1c8c9702d409381db0de6157c50181191402156450284cb0d521654503433b83b602cc32589a113760a5c1d083ef07560f441e189d1137a0cec2ca89cd0c2a04644e2850f0eb2155c4e447598d4a150c32487138aee1c4c345433b87420a5c1f783d113a21a944d089bb138e18642ca86290232271426589c9136e062429a8759067606b423849b7874229a40da49b58aee3f6c389d00b0f65192e0ed86f30abe271c2ca89cd0d5215644e484cb0232271210cc035002e03b401b824d01623f740ed80b3043206ec05b864b13691b1651c89a10e25192e14b89b70c9616542af89a10d8a286c52286a90e7a28a41cd876387860fba362c137143e1b141f783d10786288c50986130d8e156450e46c586821aa41c083a907c228843b185f90d8a1d44168464b852e268450b89c30b2a28f4354873d0c96289a4e1c3d1078628fc7078a26936f283c2af8a11026e282c4d0c3c9134126d605a81270de627dc05a81bb03b61654503855f140604dc4fc850906821aa42ac8565140a282430986c713f61b3c14e89f107161ca61f08a810ec91b1e1a086a90d8d086601a8017002a00640768037049a02c47ee812503b602cc4dc8219052e3f2c4d089bb1fea02c4126803701da076c00b872893430a5c400c20f04ed1ca6354873d137a192e1cd83ee8433049c0ed86f30432192a1dac80110061fda10cc9b90b2a27342af89c704320d0435485590aca27244e88613077a0ed436789bd0d8f0e0c32486c68d9f0e6c1eac3c107dd0ed61de83410d520a7415289b513960e2c2dc900e843326e42ca89cd0d5226ec39e89bd139a26ec4e3861710721594314839b04320c0e0d6818717f63f046164219836a35646ca8fc1013607f2058c24d024a00ec01b803901da076c00a80b1066a086418189dd14fe298c1a9835b03762ad43678ad886070cd41a8835706b228344df89a70e5228c210cc0b107da0f9419a824d024a00dc01c80ed03b602cc00a8219076a26cc41e89a1016a06ec4ea89a306060e344eb834907a9268e35486ab13d6163c4f443b5866a02cc1a9834d06b60ed43da83ed07ca0f523dac3ed07ca3d023d5c3ed07d20f9413b837706f6077c2f882bc876b076c1da80b503762aa452e86cf15610ed65278a79151629ec53b838d0d520ed4181472983761b3e1c686a906051a3e05c80b7136d086605883571fa902c6093803b006e00e401a82190162058c4ee40b1843209340928127006e00e407680ef03b603a400c8015002e00d40b189b3016a06ec05b89d5016227820d2c5e30b0102c60938163134220f44d980b1034a046c08e8a5f00f61eac4ef868f17da0b9417a81f88d1f047408d89a109aa268c17a89d307221d0c34189ec85eb0a5412d41a5907a2f6457d81fb03f2156417282db052a279c1f78bdf0a920f441e183c9034a27bc4ed89d90e22192417f86cf10021a2a058c12702c602c41e489d9026e157c4f240b1824e058c41e811b023a0bd403a84dd1ea202c226ec2951fd90bd615b80ab05e3102c21f4219849a049401d803701da076c059801509ba08644df80b5037602dc4fe8a2b134e046c17a83e307a20f0c1e482f086df01cc00943238ee2107210cc729064613741268127006e006400a803513ea01cc03d8219078606642ac84dd064604741268729006a005400c8037024e27cc4fa807300f608641e181991fd60f8c07681db002e0dbc5f6843709a213544e18bef17e602dc2ab87b486df1374191811d049a1ca401a8015003200dc09389f313ea01cc03d8219078606641e4825f1fd60f8c01c80ed002e0b6c1b78c1f0d1e3fc21b7c2e903b6155c1b789c3933e40044da436f816e285c09b8a388433049c37989ff07ce2894059836f07820f1c4fc82190b26165411789c3183e0bec60149c3886e126c2af85cd0c5215e44e182ff05f6301a4e1c9c31f6527d60ca819707861564379c6f30d65268e1cb89fe8e5327cc19184dd049a00dc0748019002a005c01a872913ea268c0cc819500f6156414b83ef0aae29aa4d1c29713450cee1f88297067527d609386f30d6627d44ffc559033127d6074811d0e520e5c3c5807b0326268c11d8bed17e2134426a8bf305d616542b2855f056a0dd431489f917fa2fec28f90051495270e1828c0093470e5c1f747ab881611c23c5c559032d1ca66df8a668de702e405b864a8afb0f441e183c90af91ace4e180b513fd14a63b183e0864713741268125007600dc07681db002a005c29483ab07c60c8c4df80b513fa0f441e183c905e215f2347c2fb1f5202dc50b432393e6) (ReplayFast.packedGroup 6 0x7640ad46758d4e19d233bc6a70ced175e35585d68ebf1ef43d747238f7a1c8a360c75f0d811d3e3af874e8df71d7c37d470f8f621c3a37cc7b10df11b7e3d886de8daf1ec436b47958fa21e523c6c7d10f191e9e3f287a68ef71f943bd47ad8ff61eb23adc7fb0eb51c363e2870c8dbb1f6436e46d38fda1b4a2bbc7b90aed1da63db85768d5b1ecc2bb43e18ed20f82006c6ad00191b06360800c8d631ac40064a3b87e23d3a0dec1d5037906fe0ea81be838307540e040f583b603d20e1c1d5038528be0f08a2e8cf30e3c33c49c783b6271a51cc1df1fed10361f8840c88ab0fd422a44bf87ee12fa25ec3f7097910961f9842488470fcc21144c187ee1302261c3f70985114e1fa845288b30fd422c421583be085222bc3f508ad0b060f082c0842f077c10b421383be084a0fcc1dd03f107de0ee81f683fb07740fe42bd83c20af215dc1e105750ae60f082b8857f078415f472787e21c9a3b6c3a5202d1cd63f287348ec31d841f0476b87c21db43b54a37892e00e2181c1c5060527d603b89f484ff138428f827f000e002451ac44b14673efc25c427f89c2147c13f800b1f2109fe270851f1ead09ee13d83e704fd1b9603586e4946306e45484a2d87e206924e9c03313a528ae08884b4945317bc2c04a27805a3d5a3c3c6531f721e1a35cc6b90019288e07580c89443148c25b4a1f8a4612e2210c42104191ba63d886e8943b139c20f4a198a463d1235ac6b500191ea63ca87d10f511f6e3e287da8fe31f143f84a1780663e8c7a14a05940a107a3e1c7d90f8528567b3844a942714847c64a0f8d0e194a506c06f141314942254a07841a1af600686bd0e5d27c601989f0940b1dcc501c6870fb21f0c2e04a0189c600c44fd49ff8ca63f0c25c49fd838a05524fdc41f0ee300343b887ed0d610c8e3f6832293f3015407049f78d0e17024fac1c501cd27ce3c085c10f831fb43e049f19f3a08324f7c4d9083d27b6176820c93d70b6c09146e5820e06e401480cd001a3d9437249e9853e04024f3c1e1062e0b041e2814c93cb0a9c08149e387521a022ecc6ab0bb12786302867e93bf0d54300863e8ae315c409589db037e1c6c37e49dd8b1e164402e446b87f6129423546ed8aee1bb40e144318a1a0fec21849db8a1604ac0ac41ab83ae0e4404281aa93b3029c1d282f48cf31a9c2a685fd0cf1275e0068fa102ed27562f283f709a613024e9c1250415272e3e986ef8f7a1bba4e3c293095a03ca3ebc5550fae270433c49c383ba004a4e0c7ff0e331ef438c49bf8bc216024ddc43900bd26de1f985809367179c0f082df057d1c961f985e51e951b3636687248ecf1d9c2ed440f87e610dc20749a38872016a429c1d7035521260c78012907f0d040eb851502b11cde3e887368e031f9438047658eca0f823d1c1d902ba03dc375c7010fca1baa365c6cb0f45200e0eb8169100327040d447058f7a1c123fcc07900251fa60a481628faf0e540d546ed8e361eca364c6c90dd91f2e3e5871b90061c6a3e7c7ed0fad1eae11681fa8f3712d47bb82ae8997132c16747598e5a1d2c157475382be054a3a8c24103f51d0e04b801288230fc420841fb83ba07ea39ec6090e770464303441189aa1042398c5f9071e0b3c31a87510ff61f82393c43d08191bce0eb8fe68da31b243e746c78d9a1cea362c0750025192e03d8012813f027c00945438ff61fe2265c7530fca1ff2213c1e10be20dd416043dd80da111a19dc1111ef10c0e03b819c849f0de40ce424d89720866006879b0f8a1ae2025c00d0096062435641f5809206ee39381898fd21b42092c7311f361072077c4f7007103b603b80128163147c25b403b831206d201cc3f3084d00de01b803901da03bc0ed80b30032005400b8125049a02c401d81f5043226cc05a81bb016e27544f0883f107a15642b2855f13ce27bc4f2813713b20d3c1a489eb13ae184c36389db05f20fb41f483e504ee0c24567421983ea076c0598219060606ec05b87b506b20d2c1a8833b07ba157c42b8a1b14222914354873d049e28a21eec7b506b20d2c1a88853141e285c51e86a90e7a093c513433b8f6a0d641a58351026e285c4248a0b143e156450e85651446184c363824f14250c0e1ac834b06a2076c4dc89bb139a1aa439e8fc7107602cc3da824f849e0be60c38012849f0d2c1a887aa84330d2c0fa868f13f21acc10c80b5026e157c501421983ea0d2c4fc835906a2076c4dc89cd0d521cf47e3868f0d660d2c4fc83590abe15944e389d10c521864181883906a20fa40da8d5907ba07f20fac1db01660d5c1a6835b03ea0be405b835b069a0d5c1a981150432156419d855f15762b8c56f824f15c10cee09b8ac915662b14565824f8a86143c2fd8a7c84331ed41f683e9066a2b7455b8ac315b61aa428785fb0e7a093c568838b04322a9a17cc7b506b60d341ab835307da0fa419a8a7914f62a2c354873d022a3f1c542850f0bf6093c1c58a7504331eac0d68ffc83eb07d40ed8115043202d455581370abe2aba10cc55915162a14544855f0d52132c54341f583ea02d405b8aac83eb29dc05c8a82807702c41268125007600dc01c80ed01de076c00c8015002e00d410c8fdd1366277405a80b713aa27840fa89a302320be20fac9dd134607d417cc9e30ab2157c4f384cb13c907d64ee883d024e)) (q (ReplayFast.packedGroup 6 0x42fe272833aa17b138c17d833aa17718dc30450b9834e06fc38d8710a16f0efc0e050b5872a19d2859c5e705793d9e7b382b2a16317c41b58666a15f0d3410b50ad86a20d2410b50ab85b607ea12ec43b0845096612c83eb04b942a6016847d13f5429e1a481faa14b0a4c25685d88dd70d1c28a815b0dd603d2851c3470c6142862f9909f8ac615742614a21821e288284ec5792137084410b82bd05820f0c14b835105b30b641f749e18746278284cc0390ac2174284bc3210421425627184b49da708b47d681fb20563b2610b83c906921372643cc871d873b2423f84811d853b26769847d1d9132262fc8d14990f3234643847b1911424e117835503f5424614c80d90201423e334866f0bc61a0a846c55908ad422e2ab803897df147c5f7423d847a07ea844c27304210e7e0fc839f03f5421e11781f88dc3062437050858ab2157c261508389c229da840c53906e541fe11b8214a0fb0a9c2ef507b88fe112a83cc34b20e51b8e22586e3019941de2b390758ad2174a7c9cf991f2541ce14e839907dd41c6117859ca0df1e7c25a506d89a241ae25f8557098141a60a1841f20cf1bec3bc50658d22188a831c5f1057d41862f882bca0bf0bec08486bd041541762e580d90b9918863108f4a9383167c0d244f989f217ac25f41a98aaa022c2d881a9138219da82dc3a70d0141661538104a0af06cc08d50558a0200e2829c3d10b954146091811d06ff0d4c0b1437d86fa0f8c1bf504f8c3217027c2c5a307ea3e12826c02d0835412e28b847708b1407e80f85d8a093086c0fd4713877e1c4a823c3bf0d194116805868ca08703e402d50418ffe40fe38c81a68e2f1b2438b503d868e145431987e78bb21b443f3503b821240e617d82aea06f13dc26150358a4212da819c1ad024540c60dc802900d605fc804814293ff1a1c4ff502f80ea11b422a502d885229e623e802d1ea60f72400c06f14f10e460eb839101162002815c22d03f13e060888f80a0531d3c7b64fc584363f12813c1b9019940961968216a04709940158208a04323b42db88e68e630d04398409180ca0242531c06514c5113e2278012a03f1b4440441938326004a80ec10101fe0a8c02f501b836a0e8409050198be20b6c15f5017874a096a80ac29b0bbd404e2f7853d098140463b8841aa01f10a42cd500d8792401e1a6832aa00b039c07090038532041230dc62d0c353f460888fd0a0030e2433a85430a513ffe1768c009ffb1b7435a4ff789a21d027fac53d13a93fc62ca860a9fdf0f141bb475f8ebe1d727f6c53d06e53fae0ee85809fd30bfc08482b298830c146204fe787ee0dba7f0c3f701d93f7e35c870d02f13f7617481fa9f6b07747da4fd185fa0aba7e5c46108ba300a7e3c2a10bbd3f1616181fa9f871f6c3964803805a200a7dcc02f04152b7e08584e5060a2b7a7dbc4e115893ece120843b15553eb611782148c7318e43464fa98b9e0a9c0714fa3848210ec2cd4fa188520b327cdc4cf09813de627b8f738a5e0dca7b3c74b0d713d9608386c084fb0f2413e4f57885210727aac66f0cca3d461ce86829e970d3c31f480388fa200a199c913065f0ccc1f2832e9007200c20d4f41899e0b32707c52f09de0dca6e2c437081936fe26787409ab317bc268852f0981353e17e8b5e94bf145c26c83728fcb133c25f43738bde130a1b6c1ad0fca0474091836d06e6297a11ac235061e085a600c2c3055d2fbe2258be59f7e12da5f1c59f14592f861358bdb8466085257dc35d0fc929de2908a7695cb18fc2cc4ae3843212d2570c5851bdd2b7e017814295bb0c14017820c95b710f41664ad988720b32335c437084519a633585790cd12b5e55784b4883311ec20c4ad5802e29d2569cfd302852b460d68194959b1c8c1f04acb8b0a3162564c1e10be2308a563c7230eb92b16019841c95871e542bb4ac1886e109255fc4d505992af62c18dc49577166c2cb8ab986b218fa55bc2cb055d2ad61958ab3869a053a558c429155f13141664aad8be207842cf89b6955703e402e4aa982be017a553c02d08fa3d542234a8d881a1d0421484c5083a3e2c5154a8b827e3e9435c4a8980421afa543c6bf0e9a0aba542c211042a0724541c34b06591a662f1859f0cde19b434c867b07dd1f863f085430ce902460758090950300c420e4a7f898a0b0c3054a7d89c2139466a4a7b89b211dc01c4a798a42108c212847709b229de2258fbf0f8929d601186be94d709cc10a4a69874e1a0a531c02101d6005435a86dd0121297e1a983ee94bb0c6c1084a4d8be20c6c1604a4b8636109a523c07308d129162cf83f30fd9290e1cc825a947b057c08e4a1d87e607741b749db8be20dd415f4803888e1fee214845b08190c8e19186b08f7b00b43de47ed83ba06923f2c073035a066a3ecc3f306dd1f5e23084468fa31d3c3c447c58a423d123dec47d083d1ee602981028f6f0ee480847b383ae1f5a379c38d0de51cc635387308f63152440146b380622872347c68f0d6511460eb84508863129421847af83b2276a235c54b08d5149e1a585268c6b1aa431a46338d5218ca317c6a90c5d06a60eb81a8834f075c0d341a383ae068a345c6a50d151a36352868c8d131a9434440f183b603c2318c6a90c6103de0ed80f681e7076c07945db8d56176a0aec1d902b905660ec815882b7) (q (ReplayFast.packedGroup 6 0x2f9489b520d8b0a3a8a905c5791d46375417491d69ecf00bc17d8f66a4130d847535207856604cc0bf52058e1605f27decfbd09d9480e2c48d76a40316146a151ff8b12340a8fec58519fd47ee2c28ceaa1a3147c03690d09c9b14847264bd588be2f528fcc72f0415473617f91cca3d32b748f48adea3ef0bec17f8e4e826b04d40bf51e780d600a40dc91e70d711d7e295875f06cd47d62918361235b01ac01481b9235a1ae28f9c63721d647c62ce91ef854a177a8f6c7970f3e3d243a78fb923d73f147e851e981761b028f3cfa5028547963ed90eea39314048e451e38bc247728f0cfdb101b070c366c6cd1019477e2d18fe2a3bb18dc30551db8c6e188a8ecc5250891475e31b81fd20b618228eac49704b9474e246825c9d933eb411781fb1d9207e28e8c3050415426624b8273213146be2d191aea39f008486d51338b4244ca8e6cccb05f6359230dc61b0c15472e1b08ddc9453168c5144a07805e0bec50351c98ad218aa8e3c02b21b5471617d8a86a387099406651c181fa0fba8dfc1b307dd46de8db8da2a37b01bc72f51bb80de3a428dcc06f1d1945f68be82b2a36f01bc6b951b58a421e7c3c487c509b200e423b8f5aa36713ec8d8c493007146be29991aaa2df00a48b751ad8e1a05fa8d5c48908b146a61e48276a34f06e47fd5131891a44c28d2c2fb1ee9468e1b08e88a3430bfc877519f8496298a7aec06f0a423d7289bc06f226d467615382a500b9433e037847d22e2433a513c47d144d466e56982b2a333138c3e25197846e29aa8cac6830ccd105e20b87c4a1eb1f8c87a519380621dc45404f539ea6111a81ac4c920692fc600f801d17e145de0dc917693df11dc4f751918d2219ba626c065189917062e0862aa31f132484a518d8992462e5408f8b212946265f4801d1b99461e1518100a30b0194360518380ca1afa8c0c759041545fe7cc80c6a2fb05fc387874c9f5f00b47d7841aa2f70bb4844517989ce0bfc83446e589020994372517789ce050a8bac53f08b145ce016806b0d7d170634285c095a72b4c3a34a1f86c2287a8b8c02d22dd3e3e7c784b4a2df01ac360504b8ef21e7c825516d85fa274a357c4e30d5e2a028b5c4e1083945a60139167885a106a8b2c79706763f4c0b781428feb1d3c3fa516180624582858c52100de42c28b1c29907dd45862718f8f2129457e018821921292a062718a80a2bb0c24108515b89c2107a8acc06f18a1455e0d6811ca2ab0c7c0a9515385420a9c05651518aae11628a7c1030151453617583a10239452e0cf817ca293042c8a3c4e300623e4238bc0310e2d45161cb82ea84270c7410946738ce61942812cf77096908ce1f383ed046640928a1c46f015d450624484ef00712a0e1088a83042944fe1e083c304212bae2af8458952b0f342e94a938d221992505caeb152604ac5054a11a27e2a540948a10a27f04dc09689b8a27b32341658cb8a2770a6408151398d0a189289bc521089142560859094a26b0c7415e5133891644c68458458a0973d14825841ea0770b2c81d4f6580de3d92897c2cb1fa144b62ad85caa257107c82584b8a25314e48658458a24f10ec21251259fa604fa891c52100de3da281cc2cb207144862808424a23f0b2c63f511d8566194c17686850c55446e271911986c2148c19d511786c2148c7c05115853609da858c219096d200e03688028f6f07648584037804200da37fc6a50f6d144628886fe8ecf076c3b3472983b21ca2854c06d2151417e017905ea0d300c4834471383aa1c4a1c8c5530721420e0379082943f043c50f5113a11a1152818c10720612a9e0368aa68f670e543d947e58bca1f9287bc28721ed438e01890e2a14f0d2c85350cd83ba4332048c015012144462cf8fe283530e4c0d450f58a2a43d22ebc4ad0bad42d62aa90b4a21f17cc26150a38a2a428a241c5e9090541962f49064a21b00cc10445278792149a885c5f3058144262f982bea20f145c26c84c2a20b120413289f0a2070f9c1f6832884d709ac108510182be1d4c2b1814ca1ff139c20e50fd864e084287dc5ed063e0af287cc2870bb143de2dd85d8a1eb0d1c31946ff82ba13343d086fe8ecf0a4c2568766a1e701bc29090d8a1e301d422b46558caa308a7cdc5e51f3515b62f5856c8baf0a4c2eb50ef8d0e187238bc1090d7d03de38b80f6a1db09040fc50eb8c6e165a874c6370b3128ce51984488e530d1c28a87288fc3407c34646358fc218d2873c3e10e0a0562858c12906722b340e142bb863a17b415e85ed063a1a4431283550b3e1a4418e85ed21620dc415d90e7042609ac1f750e7863a17b4348859f21620dc415d823307dd42c618e8a098bda0b0215dc36b21620e8c15d478780de0d842928a090d0e1e1a2d9d0d700661de420d441988f60b343a0842908b616cc20c50e586d20afa871c1d903aa138c09d4fdf83ae07547ef50e18e1605e286fc05f0205437614f8104a1b701ac08686c0a1b3044412650d780661b0286ac327211129de0378a76806f01b423f844b21a21e0401b8f9901911b8e23f82650dc52f9e0028001037204e250fca1f0a462f9a869c43908494346010847f1429433e3c4844aa19b09644634f558b463d5283cc3c103fa41e40fd50cb8abe0dca864c5a108b1431e21b859aa18b018c00950c3845e085a860c4e513fd) (ReplayFast.packedGroup 6 0x8f42c28127065a39f434a802f1c7d0cb60888e45247e1fd478e423d8222100c215823d232649640358ad324f2320211ec42b03be0fd42c6823d065a007400c801300ea491a196c42b08060cb47929279245232047ff8eb2865b10ac20185890b1a049c1548dd9045e3eb410b83c90d760cb2201c585022210ac201919300d649e463d448d8b124832215c58508560d7c715442b847a16242c2858d024e0aa4201832f0856007400c840917822dec9408e311f660bfc9098c088857100c1fa85890b1a12343278e2f15e2168c21581a48c9f3a1c50f8e24891b3abc74291a715e1100e11e83f50b1216142c68403003210245e0864f16f607748ef8bc288070fd42c2858d0222100c6ea81dd23be3a9c227c5230fe910ae2bd9131243644e2201c3f50b1216346ec81dd23be3ac47ff87f918fd08f62c4858d047a100c76991d31bfe3c946fd44038b1a1614399823d0b1212340ee824103f60b0c215801d0812100c203911705d20aa4093832f07ea3ac42d1870518760bfc2274705a4ce3902215c2c3006a04448e282e91d5e3a148d3842a891b0aa411e8127065e16342468403080e373c21d8e3105fe2424227448d822216342c48dd9047a1c1412e8e2f091a0bfc50f924518a91c167438a1f1b7908f62c2858d047a3b4c6ea423d8b1a161439983f50b1208f4204840103ba09040fd91df03f20b0c88b87051d6110062c69226847b049c154840109b2449c74285e10c6e189c31183cd06520d2411e8df88e670fd403189c31ba9100601a83f5022210040ee824103f6477c0fc82c3238a10ac382c9bf21d20a84921442b9d0a395c7ff90be880337642f086371b82044401791c514fe2b8a1afd1650032007c01884e302220bec200872f0e9a3d0c7bd82b3055e0a141af833d044e1ce439987051ff20b448c7918d0f2e10ac8924f6f9ede47728b2c03109c6044417d926b22ca05d40b8919aa4d70bec01884e302221ae486c926b1ecd4a0e16181570241491e7648b2ca453139417f91190222479c7929279190547d67b291b4a3a709742af91269fff04448fa4f2587ea077c2d181a49b9308dc10b4c0987e630242f185a30fda1604898921b248e3152604cdc91ffe3022718c019003e00748e98dda95e3287c27282ff223238c250fc4e5022200bc9148a1f0e9a3fa457881751fa61e5c7a24e2f8552049c1978e2f005e3c947498f650f123d747524f2585f60fcc7928eb30b460694898921b1902491e0dc88869e4b044417d852306c244648d684d9245a320278dce43005e3c6c7b287891eba3c928e9c1dd173e306c21d8241056e07e404b805c95e304440178adf02de287a227c3f304ba10ec2278af0a34f044427282ff23ce168c93d8c7ea17f2e748e98c7e9f6704442918361234e288485f879f0e9e0acc17d8c711b8e301c7d98b8c9877386c61d8fff83ba01d415b4dff824e491c6ff4bb38c6e01bc088802314ea43cc858874d09b213143138fff23b92e266fc8ed3176529165c48dc1148a47ca940cdf924c62eca34ac6370bd2044415490f3216213642628a610c4e477434a834906511fd632784c50fe939162f0852100de044494084c523ba0b0c8e28e450feb0d843fa51c5805e4712940c1110c9e42c40178e44a4ff3eb4117901521d147ce21d91f2a4fb18dc8325139801e44cc13d81dd1bae36dc62b81b904ca220a898c00f226119c62af862a8c9f18dc2f083610a46044451091170f321e7c16187ef0e9e42ec159867105da44e4327527b80f244c28d3c3610a46044403591a6a123097421d823721211fd62f091dd24960b0c33882b10fea194293cc1df24ef0fd43fc522d891a00e2911d223245949d62c58e66a4e7055c0a8527188f6420a937c4771f1d497e3ba87790e963e7c7e8925f1f0d3e2e01984b51f161072916c0331e9a3d2420d922d221944960ae9124a2eb168c8ba526d898a484a8c9d2590062138c8c98ae2a4d73e940b98142a33300c48cc4ad38062138c17f8a1f22ca05d40b88ad31fd1459601884e322ca3d12934c023143d499e93392131b9d499e7f18e86a04b138481284b50f2e1e7c7a4874f24be3f42932c79106cd498e1208fdca4c30bec15782b324bf0b0c15581fb04363dea812c4e1204a3e1a92ec1d503b204e28a3c51f08f6451a92dc7770f3a2a041ff9094a3d31bec7cf91e8a4b31024201918aa3270ffc8c944018eee1e7454084012129466603782192331495e2d089bea4ab13844ff50bb8bc242ea929c71b038549462c48e2ca49f073c070524d8b0a3a02925c5e10c6e181a924c5851d8d491e6fe8a7d05fe446285fc2ff217d491627291e6a48716842ef52418a423a5291fc5230a423c7291ec5231e3948ee3979022a45300bc91486be984301b40328c209dc716142c48ee2a47314847ad52378b0a398a848c2152122017291ac2a3020548ce26c824c8adf15bc25a52318bce1602917c7f50ca548b610d900ea4531394914522b86960caa914c6f90f3a2b7c0b884b8943f139417f86b921b23e943a5814302e63fa2099c133143d489e2c28dd4a44b16246ec52238baa16fa910c02b00d6487e35e8f74a43b3d247ba521b8ac6122401c521999061fb463f521785fa3dd290ac5851d49484e2728a2b23db0bec8f652118b0a38aa5dfc58b177d29d600c8a74a41f161474b4be58a42))))) (q (q (q (ReplayFast.packedGroup 6 0x18847a882b4823f1344589910906ba0fdc0f08b07028217cc0ec81d703aa145c0bd87090e0e3f4c36c87e91602212408d811f02be2f9c5814849873614bc1bd411fa2120d740eb81d50236294c0af811f235a2c0a3f4c3f703ae076c7a7801315fa01e400e808f206a2c5a128c15f0235064e2f981e107ee094488490e513b6064c4ea910f22b22c84310867f056a063400942b583ae075415a811514a629642fc8a56856b07640ea8ff3137109462f983f703b2075416b82df056a2c840c3853d0cfe2c9c12887e90232044c25f89c5139e18842fb89cc8fd307640eb81d5133e295452c81170c8a12fc2b08a5a84a307844244187856a443c8ac81190ac606620a0c06700d62bf47a78b00823f0b0c892910903c200241fb811f15ee05045818d6700260c2c0af8b0902360e6c0c386cf036a08e412881f6823f0b0c0048035023e2c1c0838b031ace2844584411fa21207841fb89db164e047c0c9910e823f276c2f990e5224a44244d884bb03161fa408f49b18ac207640ea89d50cfe1fa44d881831392273c32189d0936307640eb89ad135e190c4d847e9869a1fa20a0c107160e4494176910903c200241fb81d903aa064c88784d902821bd436e909b15fa01cc0d68563032d426e005800503ae076c046824903fa2c6c1258b08a06b117c8368b129acf0b0c89282ed03c2002c00283f703ae076c581831b161a07ac105872f0dbe1c3c6b3836f15fa07bc0464d67a24a0c2c18d910907820d742f9800b03ae0754583817b0a2e359a7efc10f0a423f7a782c0770236392e1d28e4a87ab0d241ea4eff821e1afa729c5e721350c3618682d3057909c613890969ca3134c81a85e50aae12fa726c1fd03f20b0c10d918094cb0abc53281389c9706d408d4e4789c245b2708c5e7057d37f618d82169423449488481fb03fa0c2c18b9072941728445054d8f9b1e37f429085231e0537f678285251dfd363e6cb8d8f0a3e36326adcdfd1ab6354c28f8d509bfb384429285231c0129f653e84e31bf9359e26184f309e20cc26b1ce531ac614947254d619ace39446b085251c8d359e6b385230a3e357a6b3ce4d1acd45662f984c0a273171c80a51318bda0c74315512b8f021f044fb512981be159c07151178706445a892c5f30579445e19e8760a1ef0a9c08050d98bce0b7485fc2bd20e341e415f50358bca13027ffc3c91ff70a6c1f74fbf845e07ea7d9c43b04822aa2549c59f15253eb64a590cd0b5625227b7c06908be1122796c3cb06553c762c38e2a9e37159422c4e5783be38ac0ef81dd0b0e36da724c37d06f20f140cb4e458c061672720c58d1c4538fe3e28fbf226d38c600781ad032d38be2b0866e9bff23cc47b841511f536f60ca855d03353156236840c987739d41328e229813239c45e85ab11d52f960ef80128ebf148c8d646f980ca487a263c2651cc9101e1798a22865b0904855413f82ea04fc196857b003e00741fa86c5080e2fa2196c32d027e00740ba81dd07ea1b14203442b8b0a2e62203c1dd07ea192c5ee432d827e496409f801f085604fc93d8175003a007c00c832d00ea01ec5ec413f8216100409f925b0e5e1d34930413f827e162420084070b4616840ee810b005e13942c28ea11d4e46843ef927723d231ea203c4010b46078c2c2920b1d4904fe0ba813f080e35b403d840107ea270a203c5890802042c2c28407098e018c82f8fc52389131e272848b0216116428b91ed0971101e1fa81dd1d4626fc752413f880205d41fa813f1ada01ec4e1413fa4f6100417d8175021600bc22083f50b121614750813f1eea0994397872d1ee21be43ce874b0fb60abc1c18ea3080e13948d084c6880f101c752413f83ba0bec0858c7f137e4864640868709ca18743ef926d027d131e085875f098e12d25e1c06517d11d7e085814309720ec43af4bb38ef21e7c8954b89821e3fea3dbc3b70f6d2bc60878be4944f01b45134ad3821e40d253fc11122bd1d9e35587668dc701b437147138d4a1c4a522c1df137d28a61fa8a28943f46e48db47f98b4644a23d9c6a70f651fd60ef8fe68e7317ac89a473380da456237dc4a121ed088e03d91748443088c1108bea865b0bec01781111a962dd462b9127226613641968dd70e5e09943ce8f7109720d742b18517033904fe17d802f0df61d3c09f9283055d1c1629a84588d771314090469587e63d3a327c0752265113e2c28b7a885716146fc440987ea477a203c1dd137d100e14e83a704b50d7e1cc8376865b315c8d28dd6847b122c01c41338a46446409990d882eb04442c685850b1208f419684e300620d7c92d919324b243cc3a68ad31c923cb401884e321e604448dd85e10c6e380c838842923161abc26281751edd0cb62c2823d065a0444204840717ca3a32196c23d0b0a100c19691d3237210ac3278023173110ae0888f2d24d22ee2196c32d047a16142c68f170c9e008c5c44403865a077c246844f07e610ac4e0927f23e6100a227c48d0bc20cb411e85850b1a3c5c5d98b88865b12342c2832d089e38bc50f8e2a8c9f044485884052245113e196823d0b0a3c6c50f8e3e865b123411e8585065a3a3421585e10b0a16340938695176600bc522442b885618dc2f0823d0b1a3a545d98ddd1742090421d859c8857044422744038bc208f42c2858d16f62ecc701432d891a) (ReplayFast.packedGroup 6 0x7640eb81db023e0c3c190815f031a01644c18231237d047e0088b0302be05ec15484390302191c1e5832b05c60d2c09081fb09aa047a323c1d903ae075441c883b0e0e267a21cc1d903b607544c28059079648aa0bdc18100222c0c01d8b1903b2076c176831f064e0c4c1928b0f161a04440af84391612191c37a8b01005606344c6870909aa05ea0c6c0fd031a0b9c1f7470983b2076c407881100260dbc0318075160e3f7c58b46f582be07640ed80f900e2203c40880128c8f2c340af8439161207640eb81db15fa006c32382c305ce0abc1f7874d0cda2c0407d898d0232260a336c02b2305191e0af8439161213e609084d50c4110e61748fb503f6046c7e4818f853a405a0c0cb2100762c640c084c509922b6c589418180222c0c01d8b1903b2075c0ea8181063e0c2c18b8b250872063c27c82db05ae2c241f782a30c8e052c4e28119133d191e0ec81d70c8e2c5427089ab02322902323c9bb0c43163458944f98022057c581443980222c0c0af80111606060418f8b2500762c640ec81db03aa26144c6814b09ae263c4d184e11629063e0088b030302063c1288b08856b43843cc42518b162c820c7c3170616063c1f784f904a1060659080111606057c0c082c30242046c323814f0c4210e415a464780222c0c5908b0f02be0604161811b05962c2485383cb0cda016411c86468cdb046c0c7864787de13e61d281fc831f0a7c15181f6831b415c8e0418180222c0c1768b0f00762c64088815f031a2c34157874d0f3a28ac25b84d90302064c5924181829e0bb45878111055e1d1c7a48f9903b2075c0ed81d5030220dc4c188350026033c0318b0100563dd406280c7163e097c23b8039162a11f458b85a120e9060628b82ed161e0444157874b031e13e418181ad03022c0457e802b00ca1ae400e801b16263f0458444f98a2e2c1c2908523162e2c9c2d185e90cda10e61d48682831f060c1cd8ace831b0044581803b16320bb418d830f064e0c845928b0f1642057c0c7818d07a713640c9c4e1224e2c520c6c111031a28aa0c7c4c5024204741d082eb07de08b4815829f00b106363cf874f055e0b2c09ecec91611047e58980978b1a2c22008c03b1632042c176809700c6047c589818d162a018c008800f03b2075c0ed81d5224e097426c8477027a1bd436e82f3031e031c5808f4f00f22bf458b801d08be023a0c7c02f00522c345808f4f21210636085803121c63f4c3cb918f16420634584801f0d610636174818c823f042c08f8b150062438c2718fa50eea3d5c08590e31fa61e5c5579094823f042c0ec81d50872047c09e8fd30f2e2b5a08fc4d90849025e01d8b1902160764176809703be2f9415b83f507e22c5458b8ed3162600c487184e31612007c7d28a8b0eea01b47a38b01232e2c7a04bc03b1632042c1768b0d005e49747d28fd30eea1e5c04b8b21023e2c3c0f082b7162a463c0bbd09515022ac4589411f821600bc92e8fd30e8e0abc81c82c3031a2c2204bc2ed00762c640858b0d005e49747e98747012e0b0c16f82af161d025e01d8b1902160bb40c68b1b0b0e2c2201dc097161e047c01d8b0905963944590403b85da025c587803b02ee2c0c084818d83f6086c1168b0d005e49747d2872d1f7105de01d815f024213442698b1302831624590411f8076025c58783f703b2075408f8109021a2c0c583815f108a046c1e989b8823f0bb404b8b0f00760fdc0ec81d703aa0abc3a6870f023e2c9c0c68b0302822994583800702ed06360ec81d703aa057c422811b1372004c0318181160e05de1b08176823f0bb404b8b0f00760fdc0ec81db03aa17bc08f8b0302be211408d89b91312004c067809502960604840807c823f0abc3a6870f0e8e3f4c0ec81d703aa0504532813d160e001c26c81790a2e130a01dc2c3012e2c3c1fb81d903ae0754176811f032600ec08c8835133e05045818013029606340c78fed134a26b459389e10c8e26ba01dc2ed012e2c3c08f819306920b0c809811d164e0e8401d8b03028304240a0403b823a404c0ec81d509f200ec0ef8f2d107100ee0d683f703b2075400982f9030200ec4de89c913aa191c33f89ce828307640ea814083270b0c0ec81d502be2c0c084814194ca00bc0148e571fc22c0208fc2c3012e2c3c1fb81d703b607541768b07021a047c08b81130326145c384817900ce01ac0a08afd160203e440947098e161d241574193960e2c3c0eb81d5098212f42f7856306fa2c9c1b08a54823f025c5878b07021a0b0c1fb81d903ae0754176811f106a267c0a08563055e1d34387817702f20d8428b8373164d047e04b8b0f07ee04641d08acf023e06d42ae81d903b6075441c8708823f2c1c0ec81d5098212f42f7856317fe2c9a04bc2ed03262c1c08f82d7012e1fa40da81d903ae0754850899e8fd30fdc0f081410be607640eb81d5022e057c25f91591606136428b8107027a40240bc409785b62c2458385f303c20fdc0ec81d703b607547a78b0121421fa44cf8993022e057c02884bf1606293c00984d9020e479c04b81e714a11fa60f083f703b2076c0ea81130e132614383c095002505ee00f8b12823f064c58385f303c20fdc176910906ba047c25f91590246048426c8517073606d40af8f4f160640c4580411f8326428488483c105da134c590811f221e)) (q (ReplayFast.packedGroup 6 0x1dc41ae8c8122ea0aca872c4d903c239a48b68e9d230210a472b81df0aae460c29087c50f2e3d345628e8709fa43928c1c5630aae13640f08e6922da3a7408891810852395c0078d79033a0d748c18c8100da00ac8c586c11ece1de46828ac509fa3a1a8c5c1dd1bb6006c7188c1aa307003c2b185571af206741ae85612302157c26c916d1d3a10a40f08e6903ba376c72b81df01660384073825f05320f0c13c85b523063a1c27e832f1a0a0bec443891f216e0efc3668fdaa3072b143ba87790e963e7c7f981eb221945b62bf906d22d946060ee8ddb22ca39e455f9162a2eb0bb417d89fd1a0945be0ef857b03c2053c80681550ba60d341e6832aa2db39e48b2c1dd0b1a376a8b1c58b1d5d457e4898415121144d62bd913512a2458c8af85d2a2c715fc34b85611d66130c28f8e9ca2bf097c89a89510b6a07847348e570af6172c4ab829b22be13642b189f111260bdc17d8fdb1a0a202c27987231d3a14840df515f8afe077c261894f0ad63a741e784e304ee073c682513583be15ec0f0855b0aae15742e9894f201a224c1978d05026e2432895c29704ed43961978d0505f6245a54ac1df001e15ec0f0814f02aa40341a680e706562a5465d500d83be07840a7900d02a9438e2bf906aa1c315fc86ec4ef21372a2c01c50958b1a3492848c21f002e262283ac03f007a23cc2ca88a6a0e725f44b085fb120541c6007892902d20602831c9330b7a236281cc24b08c2433281ac58d1cb540c672d8e7b06c235aa815c1dd053a40aa816c1dd20570e6412a5017874e07741508256a027003c0ee83991da602ac14f82569c93003c0f08e48a01312742218484a00b077c14a82789ffb46a44724ff382220ac26dacdb51ba93fb62c68e7a9fc305340af81049fbf490474f4fc19ade147c6b84fb9801e07841cb8e48886310542184fa7981a1174608492383ba248c4a686451d4e30741258ddc9b6b16146e64dad9b4a36b428f8db49eaf2f741258d729ea3015c5124f05810a021c4634ed383ba0962725c379061d22260ef88889b3f37642c48dcc8c67163460644279d1a117c73943458b1a39ca149c3450c6503d614980f4830f14f4213818713b5366e083916e9b23156401c409b82be046c04d8e4a9acf065c1cd837898d303bc2ac903697ff00bc5ff4c67805e042417d8bff841a3e9c0a14629864e140401c8425042e16542b2862897cf11fc895844a95af057c0a74acf9f0640bc262926e955f17a42cf919094cb2d140388b2e94ab299452a8a938abe2b02545c559098529962c6858714c92a062f284cf899e41aa532c66b1b211d0e1f981dd21da09043a18a5b8876017252ccda30b0e354252bc58d1ce129562c68d6a921f243448780128f37044408d811d058613143cd4a518b4649ea527c741059a116c81649379f3a443249ac935126e1602519c51f1465282618f8a088ecb1a941dc8764948b029486e4a4180ee072c802477180da11f40168771209928461e480e493c30fc4522484d909a01124e8c6bf139f1d347f449cd89ea3fb24e4c3f12221271623d8a0c937b2084100881c937713148c549b983c248c24d2c5f309a626924d8c4e30499212e28b884a935f13941264407880e1ad24d6c43d157d269616f860c93473ff4047499183c203b23ebc0690fad263e4268048931b087c0fac1f5041504967a180330249262601986bd2219223e23f9238911711ec7a948898b8e09e2440c19706ed198e33181a490af10f402d484d8da61ac2425c107235921262f48a928ebf042c3af483b8212471241bc5ed05792046214859c8ffb07ec83981fc8fd3145c4ea47ad8abe443a3d5c31d0e13085c14b82108e0f156c2b0910e8deb17b489a464b85460412323cc6918da11ec63341f383e61832310c3a30cfd0ed6322868b076a19d22bac36b20c514ae2958d99247a3c52295c52b1e4614946cd452b8a42147c6cf44f987ea192a21cc7ad0a5510ce20a843287bf105424343d98aea0f7c1ec85b70fc10c5e0f081df06510c3e425884d00250b8e1e4916285a30a7c12a42bf8bca1832118c88d111e004a0c9c7fd1fca0b420c6c87f1102004a0c0c8891116004a0bdc0a30369052e0518472823f14840bc403b83ca356a008c0111606057c01d8b190302047c26281d903ae076c0ea82ed02420b0c17482df16122c3c08882af0e9a1b7c0a5883910762614009864700c62bf400d808d04962c6a0a5c03b1632060408f84c500222c0c09082e91612188408e874103b2076c0e3901b0146203c118411f80222c0c0af818105c6179c0f0803b163207640ea811f021e2c1c16f811b057e060c41d82f8823f05ec592801116060b8c18d8b0d03c2047c57e818d1612006c01d8b19061e052c0c9831687a700ac33691f8862f07640ed898f10ae12d4009879f00c6033c360802b16010c3e0ec81d5029e20ec26c8013096a018c3cf90d709fa2c52171c18d161206040088b0302be13e41768b0f00762c640bd8b2502220b0c157874d0f3a0f4c515418d83020ba401d8b1903020634587811103ba05ec59287ab03fa2c348128b1507e6004c08f817b00222c0c0af8f0513d210e20c6c5e705ba41c208fc0111606047c5878317061607840c0803b1632057c0c6823183b2076c0ea89851022004c1b78075160e2c5c2ae85211321047e0c080111606) (ReplayFast.packedGroup 6 0x466c11343ad88a215ec2e783ad11ce080448c4451921a080446f43ad83c207741d688ef11ae16ec28e43ad83c207743b482010a3a16dc47685610ad2054c8c691e9110501068ba8846807700fc1ac834f06b600ec1d6884710a2203c020884f0b1e216c2ea87b522ea11422eac1df001e15ec1f683e501c6038413c85690b9511460ef857b0f6a173c37e85bb017231b21d6c03b0bb200fc31e81df0af60d3c1ad803d104a2084414863b0b1e20c41d685610ac62d0c2e58833029a205c3da85b702521bf41008cec875b00f4410857f03be003c0f081dd0072054c416812d238a1864419855b0ad2130c0708ce50f6a080437e422589f600e201dc3ed006a040c2ec803f03be003c2bd81e106b20d3c1ad833507d20f9411285d50076211c42884a108a2039c41c827903aa16d42e583ad0d2e392a1d6c291075a0e0c7d544518ad21f2a01dc3ed006a040c11285d5168600fc14881050bb218f42bf81df001e15ec0f081dd06b20d3c19a83e907ca07643d885690396157406a837708b2130c337867f0eca00ec228895112ca23944bb85bb0dfd11466b0821f1ab500ee03f891f11ae247401d83bd08a11ec62ea8b43007e0a4435580b300fe18f42bf81df001e15ec0f08359069e0cd41f483ed07ca039c13c85b50b961a5c2ad867f06f21164261819d0eca1edc4868913110e245c01d84a10a161ec23dbc1d90d56003c3db8893030212841d68faa8ecb0e0c1c789308463202c39190b6844b0fb401a81030166176401f863d03be003c0ee8359069e0d6c19a83e907ca08c4423885b16e6217c35283b90f96039c41c827903aa16d4341825710ba21041c781e505121d943b0873520161c6c1128fdb060a070a3e5c57f03be003c2bd81e10ac6072c2ae80d506ee1164261885922ea19bc6b042318c760fb401a81030bb200fc31e8359069e0d6c0ec80430f96163c8cb8231025a04a449e8563111908c65b9894307721a94211857f03be003c11880e711b6158c0e7855d040224f42618ce4846302cc00781dd066a0fa41f680d504621a0c12b81c31282231438d838f05121d825b9c1df001e0fb41f2856901ce2d9e2e282788f9715fc0ef81e103ba24645a1803902a625a409691c50c3225ec2ad84c319ca087c17e8cd08bb300d401f8355069e0d6c1f6884520ea010c40f88f3020617642c788fe8bb323dc42288ef03be15ec1f683e50baa0a442508b4302a623ec09685d911aa173c10085bb19d9176605981df04f203542da88850bb20edc3e581c29687077c007857b07da0f942b085630b9609e40734769903e23dc0ef800f11aa038c10080b916851bf6421803d103919c65c18b8b05962dca28ecb7d178a2e9a01fc3590ce222c431d863d007e0d6c41e81d906aa229c1a788a9001e15ec0f081dd066a0fb45b3858f116e1aac2508d3302a622cc8c9850b238a056c30c86fd0e0222ec38d87690ab615a422c88b510fa343428e83b7037d34ce45b88b1107a22a40ef857b03c207742b085631176172c0a6887d0b6e04a46898ced05fa47125b3c83d1152017c4568b670a2615842b1815d117621f48f686fd077204a486f871b0166070a338c35506b2229c31e834f06b619c2686cd3319ae0b2c6864bc585962f128f6c81900b222c441e88a9001e053443e80e1025247a605b8b3c96cf20f40f081dd02a6464c5accb5916be0b2c5b3513d916e206445881df001e15ec0f081dd1176172c2db8279114a038c05c913d18bd00fe1aa8359114e0d6c41e834f115218f42bf81df03c20774338863b007e00e40a988b32326471430c88bb0ab6130c67291df85fa146e68584e11a1d00fe31e863b06b20d6c1a78355114e19c4458883d1152077c2bd81e107da0f942b185610aae053443e88bb116a04a41db803f115a163c45b85cb0b6e3514689848585fa33b201fc6a510fa22c401a81d903be003c2148513007e127c2cd881913ca02cc07381c304f21c8438d87230b6a1e54356880b208e146c24246718afe1594338883d115207840ee85650ace157c45d814d231a22cc8eec619238b345c66e82cb1a8d470601f88ac971b0bfc17d8b8c897712ec30651bf8082213a056c45b001e077412481e5011216c40568bf49247231c491894aa377245c47e82ab125146e61b08ba0a36f22c445684151165209601e8043104946b62b08664a34f059c661519b914a079445e452b882a14aa8cbc8a9008624228c9c8a9025a22ca8c8c8c9082a232a8c6d18d122604a444b518d825604b4443518b90da21cc20a8870a3070e1c0b390b8a30303643da403b83ba22a48b6803b122d33966728cf109c233a28bac83d0402210a8b6c8c1014221a28b2c563029a140a89ac1df03c248aa366c1bf0d9a1a2a872c6ab05221d822fdc5fb068218c26b3c3c1200d2a5600781e106fa0f0c6b345b3a22a172a0fac1df1cae43948b28e7915823a1c8c181f5190211f489a8eab04f6099446f41f5a2ca39e48c081f5087a2e7a0fac0b32306395c87291651cf22b04743803303c239a48b68e9d0222460421481dd1bb6005c0fa8d7900de46642d98d0508f6073c54a41f583ba376c00b8e57043e0784734800f039645d407080e903e9460e72b90e522ca39e45608e8700660784734916d1d3a04448c08429001e11dc2ac856708361dcc3ba87830e9648e46bc918b033a))) (q (q (ReplayFast.packedGroup 6 0x25c04f8fb31605027e0eb81d50216163458481dd013e000c00e901b15fa2c5c0558b1507e60dbc583852102ea05e4587870b21b21e645698b208157027c00c8af700021634584810b03b20754271813b1fa61e5c8c792631641027e2c68b090216027c57b802301562c541f981390d62018c4e14139804607640ed81d50da63f4c022813904360bb48558217161e0bec586409f8b1a2c240ee810b03ae07548268b17013e205458a83f313462c1c290817502f22c3c38590ab0d6a08b40178b0c902b042c0ec81d50062138c3588fd302751bc616f90b28157008c08581d903b60754271842d0276011c0c486f0813f075c0ed806300da01bc0348b01160e2bf407c81ad01522054409809f0155268e0eb81db06de03b457e8b0108be00a44d1504d802241346e48b0ca09b04fc1968b0ea037007c00e8b0915fa077436246df8b0a2c6a046c1d903b61ddc36b86df203611f42408b17163e16840468b13003210b4023408d83ae076c0fc902f04922bf403280150119406e0ed81d5018e41348b3806d00ca10a45898b1718aa2bf2800c5e11642160c58d4feb80222bdc176820b043e3fac5844b4f8b3e3d842e9829b235128be16d85ed169e0b6c5174bc18b0a16245e04fbf85b643ea5a7d07905792d1e28b8a26889f006400f844e84df09bc84b4b3f85d23efa59ecb4f167a2d1c0ba8b3e9f770ba426985e50c160d6c0904b398b122ce2326c5ef07ee19327d8c5230a4a3a2a79cc5891e713eae74b8e538b063a6a4f9c9f31c21392e3bb8f5f10051f4e11b87d29c2301b483d4daf852a095a3d5c065004203ac8bf86b08deb06dc26c8154861b17b418686f5063a1eac16086710421353e27a909a9a670a241c583e09a1b0e6c0c581b499df0ce40968158999b05a40d34c4d80a644ea5eac075235d0f561cb83d4832717f40c98678978b10dc27a85eb17532a2c7d84ba78b1239ca5c5c4c508b62bc23e9c21507e210f4393805d17ca034404c87d296fb0f8c1f582768d8b0fd436242f98bce18340f083f11c22048c1ce82f903692dce14b824707ca09da5acc34906560f8c1754b4383f6017c08b82cc965b1e9c4034abb80760c4c3134a93a29a0482505c45d17a928061f583ed05d5047680d811c883b1dbc20e49cb8aca00e24dec10f00ce005435c485d821628020d5c2a506960fba07bc1ab010a03da42dc6910b3e1732427c6a707624002420c05302c50f7e24f83de9063030c2de91e0904b0d5c1234487894216ec37d8fbb090d1f561db81c28fa70a6408047cd952619aa3e5c5871b5d1ede17e8a8689671e7425940f5a14a272c07a43598b36165c14b835907dd1ec62f284d3097d068628683fb03411e8e1d4817a8ed30ec40e047638c261a2a381c5ff0c7d17ee1f487028a1f143c2fd473789fa00e21adc35b02c51cd61ad863e8d57186434544ad8d560ecc2db86450c7103d625680f48e33373c740824b181d13c62f584f109851c0e1f583a3074e07f412346c784ca320a338c3970ec518f618d8e528bb304443a58f7f0fe20ac425b85fd0ca114ae088810f1b011476088810f1b11144e27791b0875b16842369112871b043c126434f80ce313201fc019003a2cb201dc35906aa0d3c1ad857f0c7a00fc01d85590ace15942af815309860e342898847232e163c1d645138afe18ac289918d107204dc42a451383c20774289851d007a211442f91dd10a914760f081dd106620b48ee881e8a2700d40ee83ed2302040c24a8513043e080466e88ed0c32238a289c1df03c207746728ccd19c233bc16588fa875b00d42bf862b03be15ec0ee83ed108e247c4898919231a00f441091810206417446b84950b72339410f8cda871b18f41a7803b0aca15fc2af862b0ab2130c1ad81530ace0d641aa838d00be10f4295438d83be07840ee838d08a219c45058b5a871b07840ee884711de46345ac4227904a46fc407415d8af61a742e5403b807600fc1ac8355069e0d6c19a83ed0c760eb40a98e57071a163c02f810508a2211c47789090a26046c0ae819f0e0645b439b81e50512089a228c1e10a390e3672b835b069e054c1d6863b007600fc31e81e106b20d54228838d0a3b14746a78b68871b0fb41d6835b069e0d541ac863d007e00ec31d8e5708a2040c082833507d2211c477890d12320e3406a87b088a32aec2bf857b066a0fa41f683e5087a11442e585610bb1176e1488289119d11460ef81dd04f211441c6820111ce0a4425086c7044e1cd43e685db0d06095c60446c7840223540ee919b04aa028408d438d83ba23bc48c88d705221bec3e987d50e321b1c11381e511820954052807f22da242c1c6855310a51bfe46f89530b72255a2ecc55b0bb11bf606186468bb3130c295c4d70241054e0a6856302a50eb631d803b007e18f40ef800f03c207741ac8355069e0d6c02c83ad170619c44778769171a1ed49278b5a875b0d6c1ac80590c7600ec2bf800f0af607841a783e907ca0eb407085d50ac615a40e781cb0aba163c01c837708b2130c3378b5d0a3a243448489130a56245a28ec1df03c22e341828ba8875b00fc1a787b5137a0d3c01f87b508a20d6c1ac804100b200ec31e81e103ba0d5419a83e907da128c1d6858f0a3a23bc46b80b916aa2d041658b468a3b0a3c0ee87690402236c289815d0f461c0c03f873704aa) (ReplayFast.packedGroup 6 0x24e2f9906c811f0454434408d82be0532008c0110dbe2c4a027c4d1059900460058b1909a20042026c53109e100460058b1920d62c6c2f28178801707640058b03009a042c0ea809f162a00c409d8fd30f2e3e943ba804f02ed002e026809f162a013c58981d903ae076c0468b0d0066002c5878111002207742bd8b09151a023c00b801b15ee2bf40af8acf101e052c41a408f809e2c4c04f8b15009a02345868033002215fc2bd83f103b2076c0478429158a1dbc3bc81891f3e011c7f5910115ed023e0278b13002207740494011809e2c4c1f8801300162c3c088808d161a013404a8b07012e2c5c03c8b0100222bdc06384c5011d0256031808d161a013404f8b15009e2c4c1f880ca8017002c008c0112201002e57b81e1013e2c540468b0d0066013c58983f103ae075404a84c50016023c0768a3b00262c1c57e806300f226f458b870d023d023e04f8b15011a2c34026804f16262c04047806d00ca2c5c57e8f8b08523152047c09f162a0234586804d009e2c4c0478477090211f458f8b170b4240bc57e801521ae41ba005c08d161a013404f8b15009e2c4c1f8800b021e2c1c065c0ed1602023c23b848108fa2c7c58b807b0a6a432204acaf703c20234586804f16260fc404a80c7160228ec0098afd00c6005406740c795ee013c58980c700da019406540c7809a027c58a804f1626033c047801508fa032a04ac1e1013e2c540278b1307e2043c58380ed1602293c27c8b16811f00cc0ed81d5018e1fac20f408d813e2c540278b1307e212bc0ed81d503be004c0318095011e2c3c09e8af7011a009c0878b0701da01ec5258b01162e2c9c23e851f1f26031a09ec75302be0c348b2408f812a04446e4808d811e013c58983f103be004c0318af7011a033e04f8b15004e013c58981d903b61ac43698fa1008d0256047804f16260fc40ef801300c6013404f8b1503b60754176801106362bdc58780270222033c1618121024605240a2899b012a2bf400a8fa10645033e088809f162a009c0468a86811f013c58983f103be004c031809f162a13545908ec91612023c176801106362bdc5878027002e04441658a86811f04f47648b09009e2c4c26a8b2107e2077c0098063009a027c58a81d703aa054c0af811515ee009c00b80cf14a60b2c58782b9011e0d74583810f13ad033e0eb81db028e29b44cc82cb019e2c3c91a8dfc827b01340ec81d703aa045c08c89ab0ac6267a065cafd1f062c5a026c09f162a136427184e116062c94026832701962c242c584c91641032e764804c811b005c09e404d809e2c4c026808d01272c2455f8250811b027c58a84e31606136404680110ea50236026804f16260b34206845b013e2c5458684e31606136457b808d012607e40fe811702a204640ec81d703b6260c4d382a3082a040c06b89a881272bdc0278b13081a050404f8b1509c62c0c26c81d703b6075452280931326265420a8567132d024e124845b0eda029c4fe8afd14c62c02046c141009e2c4c0ee809f162a00cc2708b2509c62c0c1f881d703b60bb418f832506262c3c72682491f922bf400a8a6301262c0436e80ed0d6a019c583404d813e2c54586803309c22c942718b0303b610a406582ed00220c7c57b8b0f0376013404681111612086c37381fb0e96300210bc075075905e62c18b20811b027c58a803309c22c942718b03009e2c4c0ec81db03762c240ee8141009a086c0fd82c31f7e2c3c15787470e9a3d34369841b008e11dc00a808d02f1013601981d903b601347bd41bb802e26320bccafd14762c020a0c09f162a138459284e3160604447df8b0e8197027c58a84e1164a400426c809f162a1384592862b013e2c542718b0309b215a40aa40ab821613942b78ade809b06ec026409780de025a04fc04f0f9a2c4a04bc10f03ae075429082b50f89023e4ed8b27009e2c4c0f08a4707e207540af84f913222c5c28f808f022a06bc2be82f90cfe2a945518a970bfa2c82047ca4703ae076c0ea80ff1325013e02780050012002c088810f161e2c1c0f0809f162a0fcc1b78afd012e2bdc1f981e109f2264458b8b0103b2075c0ed81d508be023c36d86d31f32011c063842908ee108a04fc097013e2bda04bc04f02222c3c1968096813f013c0888b0f0012001404f8b0303b2076c216804703121dbc2c6916b02f22c22027c0ab15ee00640ec81db045a107472b8b0d02822c541f98425007210a423b80cb009e1b541798783042e2c049168b17247203b4583421783b6075401090c5018d032e23b8af703b2076c0ea821b042a097c24a8b010042011c37080ca8283027c581841d161a08b410b84e1164a0c9c0a084c98bc213a220ec0ab15ee027c58185891642025c012801903b2076c0ee8fdd0436011436986b100c6107458a83f31385107603181d9003200940ed804503121dbc36b872f221a459c12f80bf08ee2c044fa8b07002601bc1fa8b16845b02ac26c8217162a08b457b83f3004a00640ec81db0b1a16245848b211fba270c10d8063109908b6586858d0b122c2459f8b20842f02ac57b801903b2076c013842d008e062420e40ab813e2c0c0af80ab098a13240908b2105d2025a055c09f160600443a9815f09b202ac58a84b50f2e3d342c68b090482017c2148ac5042e2c320bccfbf164904e627084b48157)) (q (ReplayFast.packedGroup 6 0x205c05c8c7c83530a0435283b3222e076c1ec8817054e226a0d1c57f0c56298401d8317029e049c0c9865f03c207743008611001e19040cf81d70352068c352835f081606041d9868b20160e4c091440b8c22077c32083bf0db6059c40589250e461e340e188d901662d3c13d4393822e16542c7888510fa226c148911686bf19043088127035200e4007854b03020e1c1d9868b100a3f5c56b81a70aa6153c44882f11129068e0c988a10cbe24cc0b383b1070e15fc3158a6100760c5c09381bf0e3a3f5c0d1894d0aa642e20d1c65f12660e1c36a807f034506a60d4896f114224cc4ab89430762059c20a8507037e13b43d3871e83530e4c0d4892106be22321c9c897124e0d7e0b3854a8353003c28381a90302224c1d98415106a1a2a0d4c5070a961b6c0b38807124a1e9c20a84ec8327298401d857f0c5618442bd86410cce19941e08317024e06a42ac81930726102c232835f128225b444f89550a0e105441a86da88cb2184439918b10da1b6c2838834872707840c5882a86bf29842bd857f0cce199431583c100760c5c0a781a90ab2067c2058555072a075c0c986a5024e18440ef81e10c820e4c2a583bf0db6201440585430e4619dc0e180b3169e05941bb835f07d602cc0ef81dd2352177c604859b0f1a02d4123805110510e4e44b889307262232205c55903c214dc299837706be0fac0ef800f0b1e3d8413c847308de039c2058adb229d064e2bd857f0cca2984315803b0cce0f0418b814f03521564093861103c225bc450898112ae0754353853706ee0d7c1f58381072e0e6c469890510f615541c989431ea214bc45d833d03ca11940c989630816476c26b44658b56163c4bd43938a0e105424f8fbd0d5906a62bf862b14c200ec2bd866707820c5c09386650c22078432088af07260fac1bb8165031616c4232854b11a621ec0d489808b6322444a6854b877e1b321c9c3930b6a15ec2bf86670cca18ac1e081df04f2177c2ac83fa8a1b16b42d88978815b02b446e43fb8dfe40842de85bb12f50e4e2bd857f0cca14bc1c940ad914a235445e881d015a23aa1c9c64114c215ec2bf86670c560f0401d8317024e199445783fb0726152c8ed803b0af615fc3338665115e1774418850d10b6163c49d88c5128223cc2ac839b10da022c2d885fd0c7120c60f081dd2289177626b840d0b1e15640ae454b8af6298401d857f0cce199431583c1115e0c5c0a781270c22077c00781e103ba152c2068741128a16544ae8727022a045c2ac8537015e0ddc1f58279020a203c89e85d78fd6375a2a5c57f23b629842bd857f0cce18ac1e0866509ae14341cb839b0245143601d81e103ba0bac4b04393807615fc2bd81e103ba24d444888c712960e4c41885f50b2a45142eb43fb8afe476c1fd446590fe227c0d4886087f710a4206857b0afe19941fd852f09ad0fee530857f0c5600ec2bd866707820c5c0a785dd0852103433286110c8225742cd899913561b3c512854b00a211941fd894909521432232c1dd1bde162c78643fb87f611944b183bd11c126ae0f081dd07d628044b0c3770316048a4aec1e10bbe0fac29b83768bbb10a42068a61007615ec2bf86670cca18ac4a285dd07aa14bc36784d70245216e2ac8f608bbb17742cd829710b525162bf91da915f07841af818b202520c60f0894d12960efc82388051016150c39190b5037e21bc0b2882b87360dda2ebc891129a22bc47a88c703aa0efc19e82890aed14364a288910a1a25320b5d07102d6059c44c4465894a0fec4ac882b112a25744b1850703b61b6c418880908ca1b442eb47b3801e15ec846849a8c73075c3d98961128225544a586391301262e1e883c30ccd1b9e3738c6a890f1054243498787820caa26ec3c309b926160ec812b0dd91c4e06181c28a1b14343894865836e13648c68137108d203643d88650f1a21c2344c80d0d111ce6272830512251b9e6278c63187a05d4632468f8d1e262c4c280c3130d1b866978d3508fa312a16cc6190dc21b9a030c43d15b61d44120806084a31ce418e825085ab0b5416c49a9a45e3fa232bc10b135d195632b8654934f01e48994061822e01824d1d1fb19c5267e1748122933701c407c912893330a5c1e4820f04f1265e0d68a66932b0bf4105499389ce0c14882499182be016a4c6c4e11f21260e00b8a88909b092c2308090906b201c3d384ec8dcf1864373454b8a9620d42a6854f14e120d62a58a6f0aaa2bd22a5c54b0aa2154c53948318d4a26d2300c3a30c01205635281d50341203e48288f7110a1e3446a47eba336079443f88d311921e361dd88308c73127c352846a834312942a581a08aef1a9431c446b8a9614342bb878d08d51dbe1328c3e8e13163469046e787723f6a370cb2d09d51b7e35283b3208a445a300c3550c020baa36dc3bf0d151b5629984728da717cc18d857d84a20af22b7c42b1721114e2d184528993162c5ce44bba0320b6c83c9060883b00ac5a243ad8ab2157407342a58c6e43ac2ce82a5048d0c4e8458452856b042c8a34251819e442a116d06d0afe13e20bcc03121fd05de31385610c49033e1cb913f0e12033a0a3c2d70ae905060d6811a827b01e43fc40f7851603da08fc5831739033e85683ee8197179432f84ba818f1c1c332409f8b1a2e4204bc43708762e4204ac4d1081d) (q (ReplayFast.packedGroup 6 0x1c84391875b0d92202c34685b507fa403419789130c2a25ac04082790786262c493860106ca0e0c47d408185320a5414d882d119625a404089c687fb05644b783bf0c8202cc85b872310161a342da800f01be238c2dc907d12d1020e04180f10afe077c007857b03c20a7c073847713f600cc018855919c20e1c337429f868203c40ef81e1201a0cbc4898e5703c20c1467a408392de0564078857f001e15ec1fe894f09321564332866f073a020c06f88e3053e102c2ef8968881707842dc8e64853f077c0ee83ed053e0a9c151835f119625a445989130b72079c1008dc2810702cc0ef81e101b20f0c4168377200a09e40b288cb053642dc04189690e421b244e343fd81e20d044b7815903be003c2bd81e108ee039c070856b201a14bc19789130c2a25ac01d863f07fa21042c7885520ba25a409485b71a250ff61d98abf08dd0ece49e81df03c210344a383fd1a1238cc39c8eb6868303c40f08e6901e20ecc2058341070e15fc25f81df03c20cbc682891112263a7427184b1122e3644743434181e20bb40aa8340886307d469a440b8af615fc33780f103ea14cc74943b382b203c432083b30862118c0aa891f1226241c1df86db100a1d6c6828865022e23bc1c1840b03720d9a231c57b0afe10c433785170cce0ecc262815901e2077c0f081dd0c820cbc093814f069a0cac3818d910756118c0868e5703ea376c7438e930066420474e84b70f2e1e7c7a4874f1ef60abc15981e902de1b02231c54b037e25bc499897f0e3a1c7c284875b0f4e13ac08884b70f3e1d3c157838306cd10c60788431070f0e1c0aa44318766056407881df001e078419789131a0a219421881f51af23a4c29f8433822a065a218c3b301e207840ef832f02b2244c0dc840b83ea3204749908114a23a742718e86877b0b1416385768767056407882ed02aa34140ef81dd025204dc17d88551b8e045c47d82cb1caa13542c68e3a83270f0c5be837682b303c445081590326225c0f081df065e221c30c83419a0a075e17d8e568327225c0f081df065e221c30c8e6882b3056444a88a1112e03c42bf857b03c21904093900d02aa053c44182ed069a0ef41af86670cde1c0c28b889d0c2614243b188070fc61e9c2758e6903ba044425b879f0e9e0abc1a086310596376a0acc8a1112e03c42bf81df0af6078426284bf0326056433788990962075c197838795660d7a0ebc89703be07840aa88870c323b7472782fb1a75064e450889701e215fc2bd86410cce227c0c9803b06be055444383b90c321aac40288070a861c040eb85f50bfa20c444241d786be221c44f8505098a15fc0eb860d216a21840898cef10710d7e0ef81e1130d064e44f84c5112e15fc0ef81e10c0e22742fb86130326075c6b3815483af078477681df1caa0cbc6a382fb110d064e0ef81e1029e20e4197918d1a8d056644b850511421a9407881df001e0784320865f03020ecc0c9889d0c261d8c402880710163f5c3d087e30e02143c44281d7029e20e4197918d068e05620ebc3a303c207741a9811305d621842fa81d7070e153c3dd8853099a01fc23183f908ea22420c9c8a1001e197c0c083b30d4a225c07881df03c2077401d8601110a0e0c0c98619110e0cbc195814f07c60f9c39a85f504ae21fc008815f1cae00ec0ef81dd048e21f40f2822184422dd20c9c1e103ba1804442800f0cbe06042bf84c5097e225c078819302aa221c1558d171dba463427188391d9a06a6893835a83271904450800f0cbe06041d9868b10121b440f081dd0c02221401d80f103be0cbc1958127201a0f8c1f388830ab2095c8b78893035216f42eb887c81e303c40c9857f0af60d7c1ce83e18ab219ba1afca6106be064a078c0f10ad5068e10f8c6c81e307840ee8a61032618042bf862b0c22003c320865f03460eac1f183e7064a0f2407380f103022284449888511061a2c2de88090da206a443e828500221b7a0d4c5910df6226a078c57b0ba600ec0788a25006a16542c883fb03521b6c40388090ef61b441f088df1272254c25490f887c30e4c47188db0a0e127c21941a992de255c476894312f6030c24340f183aa15ec2e981e103ba18040d4896f1266255c48288bb11da0e0c19e82850186102c88b876b07c21c6c3be86ef0ed2070c0b28167025621ec42f81b506b6045403f803512c603c441980530f46250c218894c881707740f58afe8353075435286db201606a41c988d5114a1194148828911ce405c45e4393818616f463e41a9924a23dc45888df050a445a0d1c1930cbe07840ee8a610c0200ec2bf862b0c22077c3208317024e068c0d481d50726102c35283bf0db6202c8058723038602cc5a7827b101a203c1d483ef050211943c68925222e22c2232c8d9222e2292205c611001e07744998957120a21ec45d83b107060ea419e840b202e3ffc47680e70fd6030c62b440b92ae07540ef8f6112f6439438d81c30166030c13d88ec872706a40c98a61007615fc315800f0c820e4c4ab887b07520fbc0d582971ec20fec47680e707b3030c63e43938afe18ac01d8317024e18441df86db10161c8c0e180b3134220341d4835f8c6e1a0a0d4c1e103ba29840c98601007615fc3158611001e19040c088a110c2224c44283b307521a2c1f7900b035221f40d5829705463d8407383fb1106) (ReplayFast.packedGroup 6 0xaac47d82ad032a21cc0b38284855b15fc0f081dd07421cec175429183c2077c1978913124e225c0078965033a05640b98285997e0bf46654203912e03c449383b103aa02041f283ed066a00ec4b5820310aa0ab447d834906a24634459828506820e141c488cb12da405c2cc428583be0a1414888e316ce25a21a0c5150d52439a156c20310aa00ec4b586a907da0f9444b80f1124e0ec404081df03c20e0c156832f0696184434888b304f2238c1428728855b0b0c1018855007625ac0788927010215fc0f08913231a189c15581590cb225b4141c6091911080e01d896b01e2249c040857f03be07841a683531226189c47d82ab02b219644b686090bf234540b4ce39060a3bb20acc927112e077c00781e112ca06740b98d8b19860c146ae40f181e2225c04083c70cc225940ac865b12da151c0ef81e10c8205a4101896b0442244c881832907aa0cd41a688fb10aa0e3c28a86348443395c2bf81e105da0bec18286271cd1080e72b857f001e078401d83171226463417d88551ad2399c0cb816f8226045430641699cae03c4040865b12da07840b4891305f60c143498e6882d3077c0f0832f2206187c1ea896b0bf223ea078c89701020f1c330896502b2196c4b6857f09860d7400781e103ba33f467a8ccf198204440cb81690bea03c20b4c57f03be0784681816912260cbc30f873c82d3340c0f08cf51cae15fc17682fd09d234120acc1e102ca05a41bb839b10e503c61658f6d11f61d34418879d007628ac2fb896a810305640b7896f077e0d0404081d501e215fc0ef857b03c207743208e5705fa244c1978127201a053c471834d06be0cac333866f124e0f9c28b8d91044223ec1568383040611bc6e78167006621cc56b8115048e12fc4598dd3050a1b7c2de898c8443077c0f0834d06be249c197812703ba2d64089860510e625642a791828407077c07881e102de02041a08e5705fa244c197814f069a0cac1f383e3201a238c0ac896f077e07743208257050505be1a0808102b203c42bf81df0af607840ee86411cae0bf41f0832f201a053c1a6835f0656199c33783ab07c60f9c6c8840b08c61cd430085f504ae088424f816f11aa0ef48cd416f824e395c0ef81dd050623c445f838508de04340b782af0e962b5c12388a70406079c35c4283824e395c14181eb11460ef656b8a2485070b1435281d507160a0c1de876104ca494a24fc1dd1b9e13846e942219cae07540ef81dd11a624141c58ad7048e22ec0f28b0b0441118e0a78d910afe118c08981150c161a0a243c8ed0c2623a2237c1bf158e0d9a231c465001e0654231816710f6184c43b44659266184c49744639ada13846b8440b8f6203c40f081df07c20cbc806834108c6184c476814f069a0d7c49986a90afe12fc2bd86670e060cac1f383ab02b207540ee864116b22b5c0538247022a0e0c45d840b10f5118e078857f097e0f840f081df065e053c1a6857b06be199c381832b07ce0eac806834102b207540ee8641125e25fc47486a50f622d6456b80a7048e04541c188b910ee102e142911702ce49921fec58d1a950f8604083411cae0bf40ac80f10afe15ec0aa8363053e00ec1fe863f0e0619946c8840b0f620f82205c4e109ca33e21fec57f097e24441f084e109ca12c467c8d91122d0f8667e84e710ca0d960d48e7e85170f9c2ef40a7920a184c480408183be03c40f083410102029c1458155029e0d34195835f07ce0d940ee8e571b962b5c1238b8f043e22ec30988b88767372c1c3c5871cc50d962bd857f0cce13840f081dd0e0612fc76c85871bc10a2e27084e703be07841978d0f06c60a7c01d87b10c7d029e040834102b203c40ef81e105160cbc0538363053e06a44328cf486c7184c30b891e853f25fc30c891a814f07840ef832f1a16029c2728865123e3b14309891b1ca21cd2145c0f10afe15ec0f0829e81030d04078857f0af60784040828b053f05540a7834d06be19bc6c88e5c851725bc2bf81df0af607840ee832f12261854053896b1b2200ec3328703224e18040b18120814f077c0f08d0b060a38d2040c15912de0efc1a080f10afe077c2bd81e103ba19040409081014e049c8068155029e238c1a6835f065619bc49383e307ce145c29f828b04ae232a145c1e1070a395c1b18e611ad200cc3ae8f8d0e461c4a053c96f077e1a940ea857f03be15ec0f08641065e244c30a896b007618fc14f885502c60ccc05388fb13be14cc33240a78bea15fc0ee82c3066e1834091867b014e0b3c7fc85290502095c465828b051220b402888b2814f003c2bd81dd07060e2c49388cb0cbe09640538456866717d42ff8603022a25b447d8873066e0e3c26590b4853f04a4060c1e103ba33442c38d108107077c0f08c4118c5020614f808102b2238c04180bb01e205641a0808111c60ccc209857f0af60304061894f13f6126c2ac86650cde130c1c3857b0b9a25bc0ef81e1065e244c30a896b0076163c38183b3059a11ba199c41312de0efc0ef81e10c82020c061894f093616d4823855910162594391816d037e049c097833281070784639408182b203c42bf800f0af602040418365201a05540a780e7069a0d7c1f0436583be07841978913025e33d214ac5171eb10206059815912de0efc1a080f10afe077c2bd81e103ba19048de90b70e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c33b8b9b046221fc06188c884630ef436a8c1703ca1a2c07e83d480ab03d431a808109b2003c2bd8231051a097c2af85570ac2039c57591ef07f60edc1de82a3020601542118e8f1d423a0c23e8953119216b4553465f8b0e31ea2fec50f03ba375a28dc6ad0bfa1b6c12588c70a3611842338c948497092c63d45fd9966329481c8c16876f1ab42c38cb2851b18d41db888301ea22f411880810c82157c2b088df11da0efc8f788e707f60a3425087e08887120423e8f28876f08c40ef829704f20f0c34742318102157c32f85b50c6a0204007857b03c219042e985cb052e16442ab868f0cb210e422183c306ee0fbc059865b02ca09141db864b014608c224ec1d503b220e2237c5fd20e617dc480444383be0f0c8954439810215ec2af86590dde1b7a1edc3b7046322444a68231208d0ede1ed83b703821c84391879510161a344ab900912ed0f6e44988990a8a402422184390f250ede0ea83db077e0edc4ab897f12ee247c24e846f069a145442f45fd8bfa41ca37fc55f0ac2172a37dc8c103ca23ba36fc6350102003c0f085570dbd1bbe1e185d28cb319641ce868e8dd723dc2de88d48dbf220434746db8a1e2f2a36ac24b1d411b462c58c7e8d9b447c0ac46ad83ba315a337c66f0d1d1aa663f858b18ad1a3e040857f0af6155c717468b91aa23dc06188848cdf19bc1ce86588cdf1a0c32c40f5810215fc2bd8ed301ea029405085570ac2404c337467b85fa0bfc6764677910e243406188d68ccf0784643815911bd199645880c310f91436007855f01cd03d60ee8659202e0e9c07a8daf0a1919862c58e848a1b15ec2e785650b9903d6040855f01e9095e019893681eb19641d390170c6a077c00781e103ba038413d83bd0cbe0fec62f8c6d191a143412b8a6907da0a74874832b19760bf4410891901ea22a232fc5610101196e24c80e08cb302042bf857b0aae46b21dec3bd112620a405a88de8347053400780df03be07741c786590346317a32cc3bd0d1e224c094890c8c8f143c46f46399932163462f41a383462d4a1a0c1df068118d62b180808c63243446b85bd123d18160b480c10b632f5c17d8c2688c70bec2314553801e15ec1368fa88a1f099472b40a983be078479640818aa602042bf81df001e15ec0f081dd0ace15742b4850f08b219941e2839d06ee060c1f781cb038e0ca431580a9053e15de2d8863e8153077c2bd80a90b9609ec1fd85fe8153003c1539017015215dc239808a8aef07d46194553810215fc0ef857b07ca0fb401d8553069a189c2bb85670ad2072c111829f04ee41dc2ff85df07f517fe0fa8f308aef0fa42bb8080844f089c40c91c11079154e04085ff0ad20fa404085530aef15dc287c57f0af615742b4866e810b003c05488bf10ce229c47f8903103e02142d5850e8bff3f5401d83e907da0f94040857f03be15ec0f0855d0ad219bc1bb81cb04ee41dc2ef85988bbb00ec2ce45d783be078447d88ef0b7703040b445b18c0217fc09145a995c2384a286c1dd1fb1022e286808b118d15de0f08fee8aa715fc2bd8185030619ba1b1c1df03c20f2c803429f86c60a7c4b5436386c625bc30a89128a970f2c89a4537a3222312294c03d0dd5022e286808b10c5146e6518c9708be2f32286c51b010a143228dc813011221ba286c08b104d12a628684a88a1f077c0ee8c0517ea087c59b408b9e0a022c40d449f83ba096424f895489d7077c0ee82a300a2091a274c1dd10c6462c38c449f83ba25b4468849f1281132e2bf8aba897f077c14d82788953233c2d488d0893f105438c40f5843e03d2237d0090a8a2b0a231cecd09c63b72205d0b50aaa41021f0c8d7026e220a1dec3bd110602e440b43bd818602dc40e438f83be07746768cdb043e2d921c2c8a9026e21f21a0c29904ed05a667281691c86138c727416989ca139c71e40c185fa0c1428d408182d20554060808103be003c2bd8f7313961594349855b0d361a5c78d833301ce0e14443890d11ae030c3238341071e1ce42738c9e871f07d4654438583be07841c281371126321c17d82ff23ee138c721438583be078467291df1a090d062b2890d110e003c34d86970666235c07380c30ede311a199c1df001e09e413d829901c10ab6432918d107105a604081df03c205a41a6814f0d260cba141c8830256210a0b4c081079a077c0f08168818302040ef81e1018205540a783cd069a05a6349832a82b307840788e568183020434980c081e3131c63940c181e202040ef81e10c820cbc489816912d6056432c828301820a4672b82fd1a09030632080f102d225ac04081590cb20304141c92712da0e240f081df065e244c44b857f0252215439a85f505060ccc4ac860d0a9a044c33a88730ffe059c81f428383c2077c197820383ae244a0acc1e103be0cbc4898927112e003c4b2819d02b20ab4148416983c2077c1978913040603c449388970102003c14181690cb225940ce8159055b05cc8e641698c5a07840ef832f1226249c2bf896d055a23ec30482ab0bf205a2156c96d112e07840ef832f122604a442a862d124e15fc0078117055a2564303819510e617dc0b391cd1b110a0e316820301e2249c44b8081001e0784148865906820a0c1568195234e21ca141c96d0c5a15fc0f0828311f50d060f081df065e244c4938897001e) (ReplayFast.packedGroup 6 0x7841be8929118e135455f856112ee19144ba905b119a239c47e82e70d01239e2bf82c303ca182c2ca88b48f1b23340f288b48e7b231c02a81e106fa077c39e878d11ba2384474892912a2474c43b88ef237a3984710810f006648cc47348ef83c235a2474c51f0a4a360a473c1e100aa25948698877082a10f449f48e18afe41b246ec1e11cbd1e3602a857f0f191cf602a857f0e7a1e3683685408e7b231c2bf800f03c241b48e988d100361cf46c18d811afe2f7c28f895108f611f46c38c5301f2196c0e7856311ba330a39ec05503c20df4007878d1252254443b873d1cbe398423d847d1cca31cc07c865b039e158c67a88dd89c62592468c1e103ba372a467c57b0ba6199a463c05503c207746f585871dcd22fe73192091ae522be016915a914b374c66790371b9d228e2808154913b0d84158489b98ee099471348959c52099463c48918be6426a326c0550c9922262778ba891031564436487f8d0e26a21d1d05b0d020e8c0fe48779cba468c6b6486f87461a02436c4d109790a7614e8a4290cb134456c435586aa18fa429c4370b2d207e8a58122903b10dc7a041a580aa0692327cec10d0e3aea082c1050c9641641f68ae48a5f1f74877448b8bde14bc27984c288cf044451a42318ad208c2189c5eb20d90bd62718a26847b269c2d0848b062608f421191330072193c031807b103e13642c9825d05ea2074429803f10ca043c2338523049a1614433cc7b00422e62233cba11bba30746418ea708ce467a432c5a10916193c211881f0b260bd4899807b10c7352c430c5871ae5214e4298a551a99214e12e803909b2108c0878e7b0a4631d44298021012d217e2c28de290b71614688485398ea2e44606801500ca093217ac1f9073e0bd2427c2c1072e0af2424c5a107ea26e211ec849047a483a424c849047b13bc11e4849903a39c2421c30515ba3f0c30e4839860a1b6a41ad20f1ce120ae415801b002a2de2415cbed002e2cca414cb5b170e05d45b6404b8042012a125cbcb0496315a189cbd50916168440e84750625207e2d086ff04790bd617a825b0542173a40ec48b0cd5206e21b8496868f0c6c84e415b868e056a40cc4e10f79205e5e88a0b17a5204e0af9154901f1364840480d80da1afa341c25f13e905e60bc830520ce1ca2185c2d5061515d634183a30ae90dae557884906d61a0a17cc2df05f120262b089ca8fff11f413f47eb822213845d947e189a2293a3ddc7e51f3613645a3430184ca469418087a08d7b0154888463b836e0232028c35700a2058a1a8c3510ce1029605289e8841f01dc07340bf8696083a05ec5790c7605da039c07315a102ee01480bb17fe050c8348fa5017e1ae205dc0bb0ef2107c06180bd0d7a3d0a05dcf9f21ae02ec7a146b389021aca185c57520c20c241f742d3828e0fbc169830b20c11eae2b4855b033902ae0dc80aa8f4f161466c47a38b4628b23d0c06b0052409a3cac5630ace00e23c9c357215d1e363c68edf0a4a3b3a3c6c5210a463b5a3bec0231ec91dae7ba82650b830bb42e0428d85f60a323b1c0171721165e8f885968ebb30ec63a475b8ab618d239ecbdd18160d8460e420f852e083c123473b864e055239cc9cb0c5512b60ea884e87130e2425643b587120ed2394c03122ed1be60848a068dbf00ac37c46cd8d9a1ab2333c49b0ccd0a1636f82848d130efc34441bb804a06ea390c33d1a651c7600a87aa8e3711fc4f9471380da2f9a377c10b21811b8e0938a7c8dbf049c8e646db820e479a357c10b0d5d1b56087912288df043c858440b898a11ba1cac39508151b2603791d88a93152466642f989aa0be2355c3f524ad1a3e01586e2855f04441574665877e070a32cc02f23a118d62f091da8bfb0a6c444403f803e00fa2edc3b90d5516b61749078892f125c211400b80162c622a9c10924c1001e00392068873044481243db821a45f21dbc1091ecd0dde31b85e10c0e0e8c8f142a78bd613d48ed855b098501d693b83f50026016c03a901c851b0bfc71d42778b0e3a32118c5630c5507062c38c9682971184034851f1ed103ce1e783c90299020643f88c9016e206a02ac0550bfa03cc0598635010215ec34780f5051a41f41de40f583be0eda02ac5fd01e602cc118805501ea18d404081df0af619042b086ff04f6229444188df11ce0fec47685db0942407c82340f38102157c31a8081001e052c07985610d1e070407383c3066507060ef827b0cdd03ce0a582310c6a0204007857b03c2155c2b0868f0cb22bac80a85df1106039c46f88ed07ce0a0415383bf06ee20740b284a303821c8436480f300fe11cc2d6414b8c6a02040ef800f0af60f6c2a985570ac21a3c21c828d15d60f0c0a5829b0cb609da2a9c0810af61bfa1edc0810af61bfc00786350cca039c13a85530b6a02040f086410b8a155c347865906ee0fbc0b2803b07b5199604081df0af61a3c37f828d076f0f0c88a4231810215ec12f828d001e18d412f85fd01ce08c4040857b0aae1584347865915d60edc332866f87f631f2332c66f01ea003c2ef91530822146a1dbc00f0c6a097c07380f503c211cc1db83fb0bbe0f9c153899706ed17f62af80808b5b077462b8c7718f640e45e5423184be02042bd8231051b157c2b085d28463015472b85fd0a1e097c07a86350102157c34786650402)) (q (ReplayFast.packedGroup 6 0xb64483467d987e19f467c4647801e01540f0837d04b20604492864711b2030c6418c510a4a31da323c00f00aa07841be8259030215dc483812908f3015467d8cc10a4a341a1a0c12d04b202040ac805503c20d041c984790aee395c17d890d110e05cc6b78c5108fa438443b457783be07842bb44798afe145c26181590af611e41b0864918a215842e988ed0a1e35d223cc39302b2395c17d851704b201540ef81e11d2a320c6bd867702e60cbc449856d08fa21da1c9c15900aa33041b08d06868304b412c8393187e11e42ab8951113202dc4178341018623921a0c1df0af609ec32390530681191e3da81df16fa056402a81e106fa07747ff91bb13aa0baa23cc1e1187e04b4257808100aa15fc0ef857b098600e443b855b08f209ec5be87b50b6a172c7ff86470cfb11f467d4647801e253c487895710a2142c16c44798af6174c68084810c8d0e4e096825902b201540ef857b03c20e4c2ad85571cae11e488191a90ba60a0c2d586c704ca18061b08c508b57056402a8d7506c23ab2141c28311c515de88191a8872704b412c857f03be15ec0f084c312a2216444c8129122e440c2b091a912ee174c1c988e484b315fc84f412d810201542a08e57075a1e542b1856903a60f2c1e7846510b2245c4b2812d04b10eb602a854103c20df41d684868a6f01540f0837d0a82121e494846580aa11547e08d7a88ab3ec402a8fde875b01542a08159075a0d8474a8e9f1a0e320c29081b911310eb672b80550a8205640ef81e11ae235ec6608d6f18a2147c17d89511132245c06191031ff9020672b83ad0102003c2bd915108b215740a7815908f211921d6c081001e15ec1d6915108b215740a7855b08aa15fc0ef81e103ba0cbc8818623235200ec2c785d3062e0fec1f18c7d077a0404236875b090d1196007857b22a200e422c855b0afe077c12c827b16fa1ed42e58fff0b1e18ac14f8d0484b301540f0837d0af6174c680876f11be236443b8481187d0206007857b075a454422c855d029e156c22a81590afe077c040825900b60a8c080846d08ca172c13d83fb18fa395c29b862b0cee11e417e8d448a6f15740a781df03c20774197834b062e1d6c1f1848789ae0bac0904465801e15ec22a825900b611641d6808105460404236821b22a215740a780390ab605642bf81df03c216448f786230ba60cbc12f829f08ca121c71d8e4f19e205d46b24487829e077c0f0832f02b2077423c8cdd199634bc692810d00d6007c4c44479a31a0bec1568a1a88cb05640ef81e10dce32c464e813f18950966040800f0af611642ae855b03be07745b985d3246a0ef463e91ef07f5020602f808113ca166a040c05f001e15ec1d6915108b215740a780390ab6145c0ee82270b3a166c01d847908ca315412c8081049614dc5a5408183ba096401c857f03be0ef40408b7d1ffe1c6472b862b08a205ea23cc03902b201540f0837d0afe077c59e8829077a2df47ff862b08a2241c0bd887688cb056402a81df03c240c45d58b8516c242f45d643ad8af6003c296845882f7457c48641598af61cf40bd825f075a056446d855b0ba50eb639e817b04be07be00783ac82f71cf42ab873d0ab201540f0837d02f621bc49981ef0af62494232858f125a172c2db8e6488cb05ec02a81e106fa2494493873d1b22248420a8e5c83df1cf42ad805503c20df40bd89270afe188c2328e6882f71cf42bf81df03c221bc45a88db0aba07bc0bd8623201a0cbc14f8e6882f7231c02a817b0b1e11e433e89e30c6e121a23cc03900aa07841be83a703c2015443b82e70c8a11e44b642e792de10544a1417b8e7a003c173857b08aa15742968039118e01542bf81df03c207742e5827b066603841f183c902f636bc3158487117e15dc322897b0b56234a2bbc15503be07844b6891d10f2227c0b480c102ce362a243c03b03c207742bb41ef83c2015443788d1118e077447684870c8a23ac82d8601117a07bc46a48db8ab21cf2243c8b511c621bc2bf81e10c46121c73448b58aae1cf2437c55b0e791e3646f88e3082a236a39ec2e7118e01540f0837d0e7a22d446e878d10de24a44b288d11cc2138473488e1119b01542bf81e103ba25dc311864512ea416c30088cd03de23f2470c2e70af6003c78d486f85ce1cf446381e110de35a246ec57b001e46aa45ac57b001e2bac173486f8a4639823c6c2e70e7a231c02a81e106fa35fc43b8ec50a4624a239ec57f001e15ec57584c28e6323b4472864911b10b9e173857f210a01540f0837d0a82231c46e88e9125223442c388be85cf0b9c2c688d088f301540f0837d1262250420a8876874f24944ab864512a90b9e17381e11cb50b9e46e873d118e01540f0837d11c2150447488d1125225441738965007221dc23e8479082a0e9c49f462183be07840b4832f03ea030448b43a780aa15044b281e106fa24a446383a711fa18844ba864512ee15a444c83b10e62256c08b811910b2053c43a812b02d6330a398c1d50d4e14142a689850dda2164093837e8c43015443743a780aa1504468862112ea0e9c26a88e720b62332310c0550a82188445a859512e61424398462183d62342173c1e1118e23a402a837d12520b9c31088fd11de0e9e02a81df0cfe0e9c2fd878c8c4301540f0837d12521884477c9750c8a15844bb42e780aa) (ReplayFast.packedGroup 6 0x202c286865b01b2155c8648576850b003c02a81e106fa06041df81a10b6a002c059815903be3f6c40587230cca049c19781d7120d068628783fd05ce01540f0837d0342249c00581590afe077c24389070a6e24cc30c82910aba073c2618929050a35242918d3a852301540f0837d03420ff424389070a1e0b9c0ac8155052114de02a800f0ad21a8c1e880e68a1f0ff40d0800b0afe003c243862b0ad21a8419980e6890f002c1d681cf07b111e62b2862a88ab07746ed444583be078455a832e87fb01540f0837d034215fc2ac84c31252002c248846485cf01540f0837d0342002c0ac857f024e395c17d890705ce0f641d685591516121a1ecc1df03c20cbc2bf85690796188c01d8328875b003c1d680e685cf01540f0837d02b2395c17d89070016003c2bd82e708b215740f783ad87920cca173c4910015068602a81e106fa158449985630abe068446c833307ce249417385b70bbe24b2173c05503c20df40d088d90abe158c19983c9120e0f942b08933001e06041df8557125215ec575800b016605640ef85771ac6202c17d82598e4619920d0c25f0016158c286416b83ea3a4a040c58d19ed012e2bf84ce801702042af81a102d602042b3848f001609640258c508017077c040816b091e09ec2b381a1001601540f0837d031a236461f850f1a010a2e0ac80551ae20d8474f418d801e06341874283a31a0ab442a425983be09ec0d0800b072616ac28782828343002c04081a10abe0202101c0331f3a3dea0b5c00b010205ac2af81a18ace053a0b5c0810abe0204005816b0ab215fc545846510b22594095856711310636493812b030105ae040855900aa07841be839308f224a20b3c465122d012e72b808108ee056402a83610b560e4c1808c82801702042b3800b0102012c0b38c5100aa35ec72b81e106fa003c2bd85591e36123c6ba82650e61059e025808103be123c13d404b80aa07841be80810ab2012c49480b708c9012e025800b1cae02042ac805503c202dc0b38877092616ac628846504ca23920b3c055010202dc0f0816b0852059c81881dd07f905ae72b8033010211dc20d87731ade11943c187330895059e72b803302b2015404080b71ae204442b2855f0ab211dc0ee82cd098a3e3c2708d6f1a9635ec23288cd03e904b623288e48097020423b805503be078412f827b0aca171c025849310ee395c2af80b7025a0bb44d0900f142d012e04080b70a6d002e0ac810d02ae020423b805503c20df472b8203001609642ac816708aa24a41b08b291d2a320c399855f0ace05ac44c88750372044c1c9818d0596045456b895b2372087c00b91cf00961e240d0844484b30564040855904b20d8414542d98b1a40c2145c055190602040ef8567091e09ec2d5850f0c8e220a12cc0810406156472b805503c20df40ef8929091e09ec46c82590a461b1c756425983be225474c4203816e02020c6c8f1110a05cc47e416782b201540f0837d03ba472c6ee8dd10a4a24a205bc57f2109020602a8081016e063412c828b040615042ae90e31126059c08a8870851709640c6808100aa0a2c2a0846512a10a2e0ee8d4b02b2438c145811711ed0a2e16584d31aed096605b81e100aa096443b818d02b20a2c628847d1add0a2e02a83611d2a11f46414259831a438401c856309fa0eb2101c951031a02dc0b9846504b2224a0c6c18d0af6003c22c80b702b201540f0852d0ab615742ab803910ee04b41a085d311be16ac2878601190506362bd800f08b202dc04080550afe077c0f08557007214b42ad855d10ee04b41a683410ba616ac1fd818d0b1e188c145832a831b0b9c2de878c825b05642bf862b02aa0e4c10184e309ce3a72079c00f1196230409b818c816f01540f0837d124a02dc007857b08b203cc46c855b0aba174c83183d9030103ce2bd800f016e11642ad855700aa07841be8927001e15ec05b84590aba06040ac857f0682241c3158155026e0a4205bc05503c20df4492857f001e03cc0c080b70aae36442ad8927126604b41a089070c56055409b86190dc104b605b80550ab6155c2a0800f03c20df40798181124a15ec46c85d320c6030c356858b0b1a32e43f28c98816f04b42b0808100aa07841be8929124a003c07981810afe077c2bd893305b20efc13d8b7d0f6a0d042da85cb120e15dc402880b1fae1c8c05b83ad0982275408b81150cfe23c443587650a9115de02a81e106fa24a40ac857f03be1a347ed86430c220bf430a89311ac224bc38184c0816f049c3da805503c20df433280b7104631344f284eb155104b602a81e106fa15fc261848681e701540f0837d0aba24a412c8464810301540f0837d001e15ec040812d0e321b9c07985d30aee24940c090630aba24a47568e8f0a4a35d2079c1df0af609ec07985b28aef04b437380810af615dc2e985aa8dcf15a42b0814e8aef056402a8e570dce0d8474a8c830d8e15da38cc12d010205642bd81b7029e05342ab85610682174c16c85ab0c8e0d84373cd6f18a2143c2bb46479cae01546bd86c702e623922bbc47f11bd0d060ef857b04f62df43da8fff0b950b6602a81e106fa24942bd88d90ba6418c1ec412d810201540f0837d001e04b4257825906820c3c49281810c8e24a42ab855b124e24cc095850b05b223640618c3e85b3077c13d85770b6a))) (q (q (ReplayFast.packedGroup 6 0x127406c80b300be1094005816503be07840ee820303ae03a405b804302d2010406083390a162c146978d1719ba0bdc10f88ad10fa10bc2b886ec808722cc42a80431279080e2bf847883df05cc02f855f044e075c0e5800a82e7017c0b982270abe07442b381d785062d720e8c0d502b1068606a862a82e701540f0810302cf0f9c1f5837902b3002c00785590ace06720a4c35709d601544f1824307de0eac0968c15084e242c47a90cd1292209c19b838b0ecd04b62548fac81d3465c42340dd83be07842288b8303be11445c68b5a81ab00f41e08316807b01540f083e507d20de2005c05503c20564005803d1cae035412f80e908ee03741c982fb025a13644f88148825b04b472b8159007a03741c982fb01aa03a423b825f00aa07842bf842510ee27c42718a8b051504b672b8159007a03741c982fb01aa002c074847704be01540f0842902cd037606a800b01d2037423b825f1cae00f402a81e1025a10a42af815505da059e50b8149892a21da096c00b01d2035406e84990abe05541e489990bfa166a074c0d503be0784074812d0792059c0a484ff226a17741954149801e002c0b381cf01c204b401e81e100aa03a421188770342395c0a7834d09d646dc10f8aa90291059e06a812d0792078407483170a4e1772096ce57007a078402a80e9084621dc06a825f001602cc0ac800f0af604b41c982fb121a05ec26c85610aae319c48f8459122e0ec432481730ed236a4391847b10161a32096ce5700160564007857b039e055427f84f30aae45440b582fd02cd03a60d08e57007a01540f080e9043e052421e90310b1a0682074c0d50016003c0f081dd025a03a429380bf039e27e2074c12d03a203a4122814881d3074472b8159007a04b406a82970376054c1c982fb04be00bc102872f0dae10a40d0800b002e164c02480e90ba907460d0803d025a035414b805503c2289421e82d883770d5c7a8412d9cae00f400580b302b2074409685b503de21f41d881bb05da0bec17e87d507261c8c0aa880b0ac23f6c45d41bb801e002c0f780e101d2074409684290342035412f8e57007a01540f088a903ae0e4c39b8877024a06ec26c814900a6053a0ebc0d504be395c01e80550afe077c0f08127005e0cbc18b820523661a7401d872f10ee188c3bb81d683df395c01e800b02b2073c2b1839307b20bec454412d81aa00f42d58333097e15a409641d181aa395c01e800b016605640f081dd07c60f9413a83c903a20f442d588a910fa04b415582fb05fa0bbc3ea88a70e3e163c17587e3117217d43174149807a056402a814883af13645624149a3722dba096c8b7117616dc45840d58016003c06a8149016e002c0f78491025905260058499007a05242d585b903ad068601e815900aa07740d041d7816e002c0f78565092211944bb4149840602dc101814903ae002a101c00b001e035606a80e683af07bc248846512e106868e58d4a831b1bac482418185f6080a0adc4eb0b390526005800f01aa039c06f849920f90356005803d02b215ec83b8563039e15a42b385ab07260f640eb8630807b068401e869d01aa00f42bf862b0ac601540f0837d1266035401e8907077218440d085b5001602cc0ac800f03023f6c40587231cae0bec3ea40d5807a18440d085b5001602cc02a81e106fa077c007815b07ae0524497818d0ac2158c499818101aa23647ed8275100e202c3918665024e0ca41a690f5061d052601e805503c20df430f81491265063601e81a10afe18b434e862282b701540f0837d02b624cc2b4818c838710541ef87a909d9063602a81e106fa00f40ad89330c3e24bc2b089270a12002c0d0869f001e063418b814f0386039c06f85c309d616620e1c03d0c2206842da800b00aa07841be800f0b92171449280e1125a13ac25088ab0fce0a4a0c6c00f00aa07841be8181007a056c499861f125e15844938611034216d400580b3066a0d34187818d03860eec46c85c90b8a249449684a12079070e0e1871f0e021eba0adc03d0c2206842da800b0166056402a81e106fa15fc0ef800f0d0a1a9406a88d904ea052449786230ac606040ea83bf1fb6201c405900b0fc61c8c332812706520cd41a683490ec20c3c47882c9214505260d0800b00aa07841be80d511b209d401e86110b6a02cc007803b062e049c0e78181077e478206ac6850342002c2bd825f0932174a01ec1a10af600f483b803d0342002c0ac805503c20df42bf81df01aa049c19789070ac6157417d8927146e130c0b440d580aa07841be803d0016037449280d51046128c059800f02920d8c054854b061e00ec455892f051e14a20a4c05503c20df401e800b01ba241c02a81e106fa00f42b489330342002c00785630aba073c49390c90c3210c201ec1a102b201540f0837d0afe077c0078181007a24cc0a485c907a215842ad89cb124e111480684c32192241c0b4813705fa10c20a4c00f03420524005403d801e0684005803d02931264073403d801e01540f0837d0302002c05981df050a0a44483832f024e199438f87010e460efc35281d5034207741e4900d04da0cac89a814907d200ec1a488ab061e24bc478851502b61c8441f803d118621ac41180a104a90a46007805503c20df40c083bf034216d400580b302b20bfc30c86150cca249c49787230076) (ReplayFast.packedGroup 6 0x75c0058119023606bc0a08035044a02dc262800f06ba062c1bc8a9507ce0f1c073856b119e040426c8111077a12d435690290f3d04ae041803b030a17d431f81d70016046408d81af0282013401a8225016e015400781e103ba04ac0f7819d152a0de407383e7078e07920f7c083030a17d401d863f009a046409581d70016050401a8225016e15fc0ef800f03c207742ab855b029e18ac88183290792039c0f2c8cf02020b2c1de8c5a83af002c2bf81e48233046441881d0809b0134005412b810617d401d863f0016046c0d781d70afe04ac0f2c1c7039a0c5c118412b91e22114047890300160154007819d110a155c2ad88fb029e241409586451a79075e01a800b00aa003c2bd81e10306062c1bc8a9509e20f1c073868b0ba6063465641858bea020c01d81e103ba2a4a09bc8fb0bf23aba050c1dd074a028416840838016075c04181850aae156c09b41a9806a002c07f9003041d020e041800b001e06742b4800b0106003c0ce857f03ca06a42b1862283cb002c041800f03b7071c0ce41a9810605360ef81e1065e002c007819d0ac606a2041c00b03ae06b40d7803500aa15fc0ef800f0af607840c1818b06f22a541f383c70782039c2e98625029a04041de81730106324463882fb1895075e0058055023607440448fb9078e07342ab813683a3002c0078dbc83530a7c06c419f83be07846978e4305f63b32041c08305fe30fa0b9c0350c6231f209bc57f03be07840a78623065e04da0acc00b001e156c1e3819c826f15fc0bb8153016e0a0c0b940f78016003c0898195032e0f5407b408f80aa023c34040f78aae0552079c3fb0c7103660b580b7806a002c007857b0e0902d601a842301ba05ec5b140a7806a002c00781cb01c1023e005800f07520e746de40358abe0564047839b006a002c00781c70f15023e01a800b00aa07840e3815902aa0f041bc40578816015c47c408b87ce0fac1bc408980aa07841cb837880af102c83985f912bd010647d88f111f2235405389051206102c1d7854d076900d60e8855f0afe11e402080890abe159414f8567016e00d427384e506ca0ab201ac0350aca15ec2af8041053e163c0ac856700aa156454a85cd016e015c044808b1232247c46b85b9071e34e489384e11a59022e0ac856700aa156454a80b703be18644768977040205a46798ce919da122424a851f1135010602b8089006a157c0ee8041016e15642b381590116337407b843d2129022e0f08055001e002c0cb839b06f20f9c15681130352115471880c1205a1bea020c55f0ace01040ac81e100aa003c2b3800b0ab2065c1cd837907ce2a5404580890afe07740898e31022a182c816808f07c2471446a408f80ae02242af81df03ba3414100813701e6371c0f288848117022401a800b00aa003c04585590ace02dc0ac80d9122e065c54a888700a6067c46b80df1042023c05a84b11961022e04580d881ef077c0ee8cf119ba087c5b440d98abe159c020408b81b2058a02bc0350abe022c45485950aca0a7c682856702b20a0c01e805702c5022e2b3808a8183077c0f0846302d1022e04480350abe002c02a800f03c215642b28159032e0e6c1bc83e70116341414f86190b2a22ea045c28303760e12044c55f011215944b74089806a157c489805503be15ec0f086850ab20224459808b053e163c2b3815912d22a5447185cd040216e467682ff1c6d022e01a855f011222cc2ac857f0d0a18ac489805503be003c060808b02b2159c01e8a95112e2104471882d01be080405a8c70818325940058055001e07740cd8fb91c9223ec1cc839d119625b40f286431c3d02262ac80350abe1a140448595053e022c02b84de811725942bf86850c56244c02a81df03c2022c49386491de2396417d8d48811715fc342862b0016060c02040898016003c2b3819680830a0c68240358abe01042b280c103a205640eb902b04061034045893d12de232c2ac835709d620b44a380890d4a129c0ed800f0af6115c4b28fa70a8a11ac4ac84df022a00d407b8872811740ac2bf862b06ae13ac21281df03c2022c48f894d128620cc46984a50a0e02240f784c30c0907be00581650322062c450887b026e2be41c8408ba05615fc315835709d6109400581df03c2081430c81ef0316022c2d88c0683df15fc26181ee840b1a94206800b02ca003c2bd89091042242c4608507094a076c044839110d2023c0c5846b08ae3e9a101c1d70082002c00785590ace065c08a82cd08e907be0ef816903c218642318d0483af002c2ac85671c61059e17d8d04811f023c48840c183a216742b2857f0abe18ac02084250016077c00781e106b61cd402e859b0bea1ec455f919d0ab2159c718819702020454248847102d6059c0b480c11212247c488890b102a221a0b3c93d12de256444b8815128d04b61a683168147163468f40418aca056406a81dd03be010406c81670546091c05b855f084a11dc00580550afe003c31585590ace065c14180a3208612448158431053e164431f8abf08e2278c0968d2b1a8634dc13f8d308147056406a855f0ace0a0c02a8559152a003c00581970afe18ac0b38041084a15ec8c380a308ae1ecc2e6859102e70a7c218416781b2010402a81e100b6059c51240d9807a056206bcd250b12351a020c1d10abe05cc0f780d70506)) (q (ReplayFast.packedGroup 6 0xa64520805113fa403426582e301ee01cc0d6812307320bc405740518016058c01e80728077010c047800b0afe003c02d8051007607440e580a7033a13ac2ad805f02de1cd202fc0350016083c05080b30afe077c0f086110c560eb41e482e30b6a0ca41c083a1024e020c353808b016a017c446894312421914344405180b6010c005857f03be078402886270c460d341e683290ab60c0a028c0350016003c05480510392039a028c0a907920f4402840a980b6010c0448051069a02a42224051853e0142044c00b001e1eaa028c08f001627f404480430afe01444b580b9022e181c4ac85f71d5d02e64b5857f0c1204da028c00b13fa016c01a80390086003c0ee80b703a2072c05384310142044c0ce80510a620e1406086fb0f1d022601a803912aa25b44a0891d12fa105430b819e80b7002c0e5803500b600f4021800f02b6038202dc04b007a02cc04780350016059402a81e101fe072c2c8820f07862a5419985c50ce20de40c585b507020e6402d80d506be049c30880830d4e022c05a805f11e622344a188ad0112231205ac035001605944ab889311ee22c404488c88117002c0b2889712de23ec46588b3011307540de83bf067a0a245664083806a25544a0896d00bf141c0e1405b8b6a002c0218531006a00e4059808f02ca15fc4fe862b06b6048c31f8aab09aa17d424f84e90aaa069c3888715184a3f9402f80d9006a00e42eb833700b60b3a02fc035121a24241ef891280b70bfc17e818c8087020c07180430b2203fc0ee81df010600ec02180e30096091c2ca805b0016017c2ab81010ac638c202fc0430106165402f80350072020c021859101c60f04095405f81c6012c0ee81df010600ec021824700b6040402a81e106f2022482b404b80aa078404540438096017c01a80e3010600ec07d835f02a6166c02180f513ca089c06e890d1042235c05c8b448087038c041803b01f60d7c0a980b70096017c01a8423001601540ef81e10396083c54a85570a620a0c05a8431008616ec07440fb81c6020c01d8035001601542bf81d701f6083c07f83c3152a0ccc2e28557029e068207dc0830076075c025805f01c6046401a80fb01ea279411383bd0c6e2d5207dc59b0097038c08c8083007600d402a81df03c203ec2c780ff009618dc0eb815d04f605ec1cd837907ce0f1c08183fb077a32e20bdc0830076038c418811a81ff00d40058055001e15ec0e580e1041e0f0c54a83330ab64172025c0ff0106038c01d835f02a603ec21f863f0096140c2c7805503c204ac1bc80890736046a095c0e3006a15ec1e383c50786174c1fd812b0ad503fe04180fb0b1e038c01a800b00aa077c007857b03c200e411284fd0ac6155c2b086ff065e2a540cb83fb01ce0e6c1bc83e702060ef40d18c4710fa22a4094883c81f7016404180e3006a002c02a81df0af609742c7843d01fe072c10780fb07862a54896827881ff020c2c780b701c600d400580550af6078407f837907ce0f1c1e283c1078604042e583fb1c6204ae05b866702a600d42bf81df0aae31f431582830cee12142ff40ff801e0fac1cd839922860402071c0830076023c01a800b001e15ec07f8459033a038c0bd81cd039615a42b181d7062e00e40c2805f0b1e04aa0c2c08301fe038c01d800b001e06740e581cd03361654121805b07de06c4080417b8016003c07f81da81c7002c00780ff033a00d4041803b030a16542c88a25052e0a8c07181c7006a15ec2e7800f08b2108c333800b033a01542bf81df03c2440c2b483fb0ac6075c2ff84c30cf6247c48b8907122605ec0f7864909ca3c8a0c2c00b001e03fc0ce857b006a1164041803b011e01540e381cd039615a42b181d7062e00e4095858f13ca089c06e891f122e241c0bd8649176904ae01a81df0af6172c13d88cf07f617fc33d890d108e247448f89071152246446b81d906860a1c1c440ff8aba020c2ab803b006a002c007857b032a053c095831701fe156c2e985cb0b220a6c2c7805f07de06140d88a4081ff00d4007812b0666039c04185570016053c01d8317050600e42bf80b70ab614c4315863f086207948ab8203059a2b6c2c780ff07f60ef46234203806a233c047805503be11c4769892303de0bf46738fcb19d507be01a867d12190796005814f010600ec18b857f0c5600d41998039001e039c4678283032a046404780550c06175c03981af09aa11c41f78ed30502248c0c682fd108e247448f8887120e0cfc2a88645095906360ef89a28257002c0418557029e003c0ca8035007615fc1f3812b01c2083c13a80a107920f443158283016e18fc0f284d5011e002c02a80730319079605b808f006a002c02a915714822b6c0c6c4711246177c25488171a62117c68f412b8ab60f9c2ab814f006a00e40ef857b02560f2413d85cb030b020c2c8857f0c560a0c2c790df00be089c05a412b87ce003c0058195006a04ac1de81ad020104ae0058535006a15ec2e983e718fa00d4041808f00aa0fec2c8858f00be437c1138b5716962d3423d83a68233020c01d8035001615fc0ef800f0af607840ee85f5030a18fc05b8225009a135c08c814103ae04ac0ce85570ab6053c315910306520f2407385d3119e04041de885718fa091c1fd818d0b1e0b2c1138b40825707842fa80550256020c01d81850c7e) (q (ReplayFast.packedGroup 6 0x280c39540f380e21b0a045c02b1019016e045805b167e2962074d1e50ee9038e51c830a816b10f47e3859a81130054360405b811202d402d808b01bb0ba426a91e2815f138c17d89d280bf002c1f8815f002613543a08a3d02420e8401e405b9aa2017c02d89ad0111016e06e8cc71abe35445b8821f016a02bc6c082fb00b6017c070c5e10c6e0a942ce834b02ed016e0448d5f00b610a421b8d9909c6274a06ecd51011202d402f80c18016135492583770d02195427f8634816b02d404480c100b6357c6d380dd1b0214ac06a91d31b310376060832d016903060608d5081b302644c840c1816a022456d84d500bd02d66d380c10169035692f80d48183022c6af8b71004a03046c080891abe016c06c821b132a1cbc3bb80d50f9a366206cc0891abe016c0fd82c31fa21d1c7a680d51b3210dc722840e81ab10e4069cab11f6d03060568088817312041328256816f2b8c5588322816b2dc46a88d5f043e009402d8da7011202bc6c089950e5a1d2c7e882cb1b4a2afc2148e47086e3662057c0891aa2017c056c00b07e20b7c4d984d502460e6c5fc874080b303f41218058811f0bf454386bf05861cbc04781fa8153090412e87431f46296c06990f6814f02840af86ba814300cc27081391f161e5c2148f491552023e10d8994811b002c4db405785b6015a02dc05b011736942c18da2810b086c7ee405b9b42179402d80848113016c6c64085a0da3632041c02b243d01ce6c8872480bf162c6d2405d8be615f202dc5851b45015e8929079221101562f58d4e80a70c9c6e4405180161b12026c45b0852222a025c4d90fc9010e06782bc808329ec126403d813a06d201dca4907dd00e627b84bc806b161c750400f89c21314571400b80160144020800f038e0552007c03d0076010c01a81df0af60584007827b16fa00e42b483cf1ff6172a01cc1df0076003c5be827b008602dc0208051011e00d42bf857b00a618ac2e580f503a2044c08a860d0e6a0a7c02b81f51e65003e05b8041006a014401c803b001615fc0ef800f0af6013402a81970ab614c431585d3009605a44a788e30dfa225a025c0410afe0144007804d001601540cb855b0c5600d42bd85d3016e00e401d88cf03a2012c2ef83fb0bfe31f417e867680ab00f4021804d03a202dc0b08041006a014401c803b0016059402a857f03be15ec0c8856903ae41dc2618e49119e0e0402d87350bea01740b4807300be020c3218547072a19d443487f72016176a041c1df006a014401c857f098605a405b8041122e188417e82fb1a69017e020808f00be2472039c041123e017e17e816680bb0144047800b02ca25b4439896f12ca190c1ca405b816e010401a8051053e17fc21882210c61013601e804302c2023c005857f022606bc08a860d009a060c2b481d70aba1cd40a6404d809a014e0058055001e07840ac855b049d0136047857f0c1a014405b8041008618ac39a829f02d5010601e803b008600d400581df001e15ec0f0834d00820d042e9804d01aa0c5c88183cb032a01cc08a80b702020ef456d8052809b010c0af803c8083010c1a6800b03be003c0f083cd065205142ad819d032e012c367403d80a2010c2bf803d00820d6c3118627079a04b2020c03d006a014401d800b0afe003c2bd84cb0082013405b81d702aa01cc0ce81a90ab6188c1a083bd0ba6014c166858f0cdd014e01d81dd08e23b4c125851b11790136025804100a200f4265804303ae055407b86cf02450106028803d099600d401c803b0086023c00580550afe077c007857b03c207742628117022a02dc0eb804d03a2065c0aa835d0096145c2ad83c12352209408185d3119e188c1bc83bd07321ab4020843f05e2163c26a80ad0d9a0212020c1df00860774412803d007601048cd86370d99010601a8051007200ec6ff8f81193d00f602880430016010401e81c702aa0d341af811503a100f608a8163007a0742020c0430082058c2bf808f008601041ad860703be07841978051007a0d4c0448057053e3aba020c0510afe00ec021808f006a002c0ef800f0af607740e3900d02aa0d341af844500e607443d583e307ce06a412a80530226174c41283bd0c0e015c0208c610d9a466a029c043011e15fc39a81130c190146021808f001615fc0ef800f03ba158c2ab819d032e00f4025811300a2017c3068053104a058c27f863f0b39014e028805f059a014c00580430ac6003c2ab819d007a065c1cd811300961b3c05b857f00ba016c0bb89dd1c6240b4238814880bf010c2ab85630016003c219405b806a014421185570ac6002c007819d009600f40cb86cf0afe1304046850280a700ec2ab85630016003c0ce804b1c620402028c0430aae158c02a800b001e067454a804b007600d402887b90779014602180b70076155c2b180550016003c0ce8a95006a15ec2b085d300a613f43338051007a065c089804b0d9e023c2bf81df022a05cc306873500ae31bc17e8cbc80a70144021800b0ac6003c2ab819d009606ec01e81970afe04540b188410982296c28140518016010c2b1800f0aae067401e8197006a15ec2b08055152a174c02586cf007615fc0ee84ff02ee058c42083bd087a163c079403b806a002c02a800f0076158c2ab820f152a067201dc043006a002c00780390076072c053820f00a6) (ReplayFast.packedGroup 6 0x3a140b48e8282f302842c682cf00f635aa055c7a719a501e603c80128143063419a83390142002c62b40a1866a168c19480a0814f12041328a171f5e0bb431d40a184ba0cd4113830f021a002c0b282cf17d2376c00a8b750142333c0bc8ab10155028617e84e102be0284053879b098a0e8401e874084bb0cd42d18257061e089c19a800b0666168c194800b1bb6043412e4335801636d2113c335044d0ce62d18256866b002c185c7cd1b9d089e113800b17aa373a113c22700163732113c00b06160c3c0ba800b066a043411343359b9e08f46eb433380ce01ac5e4422798ae373c5f48ccf0dbe0bb417e8ddb0bd2089a194c5e902dd0c8e5f4801516e90c6600a8bfa862f1af46ed425da1ae0972187c30f0016372c2d1800b0be205bc6e6430f8016489a185c01d17d10bbe6fd85831bf10bae00f8e7085cf161c68f42e38b0e3ae216cc10f098a12c440f42d1803e1d8a167c3f500250b262f8831906e20b02005c05100150af62c68c7482a306dc0a8428f8b1630d209ec58b1831002e005800f8b0e3052005c00f001604f4136400b801e002c00d80670066043c2d1807921ae0a3c1fa818b053d0a961fa858d0549034e3bb879d01a50a662c38f0a852b14e42f7844c84db161c74b425d8f3e1de408780d381a604e2007c58d001600cc2d183f5001e09b412e8c7518e62f2c086801b03161afc640872f0e9a0bf44ca8ab7043e31fc4d68b4484db003c12e858d00160a6415e826d052a302c5978c13021a090c3268c16852b0af42d183f50316006c16485ef1cc22e5c74e810d043e0a52136c00b001e163414c82bd0b460fd40c5825d0066043c1678c0b165e306c10f898304d90b3e087800b001e163414c82bd0b460fd40c58033003619b4397874d02de178c1c382cf043e161c4ca8ea4859f2e7c8978b9c857b168c1fa818b04ba2b6c26282bd059217bc2f182cb8b163a6a164c5a302dd0af608782bd1816306c05580a1179d0af600d90d70f3e04e414fc5871d490a6612e83f51cb608940868299053e39c40198e750902203c4fd4299a38e0fd414f85a307ea0a64152c18b1cf1003e2c6800f054a0af2063c5f10b4614e47cd80c6857b17c463a906d18f10ade2c38e7285570c7c88042a5801e17c412e858d00160aac152801b044a41b460942a58be200cc2d1816f05490aae00785f10b1a168c083816f05550ab6240826515cd0aae738848b19ed0a967388539221e13644fd84810523193473a400f8be209742c6800b0b46003c148865f021e00cc00b86b1043e17c42d182a502de06c414142a5821e005c12190d707ea060c14c8eaa852305bc5c8400f84ba16340058291001e006c2c38bcc801f168c1fa818b00660974148810f001d0a8e2628ada801f31d4640800f15b50a462d183f50b0e062c0c18291003607b461b80b909c2306a148c5a307ea062c2f885a307ea0a440b7829f82d20a6e2c58e768523043c86b829105331e7c3bc810f115e3edc09c8481085213141668e74852b0bf41e9429389ce20e2063c575018d0a4601986b11f32435c3bc8eab0dca12049108265083e0bb406684d9036e0554682428f89c2412a145c4e107190a262c38bae850f00940158b48801701440054285891219aa13fc58b1855083e2c58c9a80170954528825d047a083c087827f0b1a0a0c00582818b160a02141cb911cea090c63a4281973a31fc1218ea884ff474c12a427998fe162463a4275804a1072136c72f13290976033806b1795095e236902f0ab243c212ac5871d01092e2c6824a849f161c650424b8b0e3bd2123c587195508c62c68ef684434934736420f8b460fd411081a502f6083c52883f50b463e140b981a517aa3984118858b195d08c6086806b04621cbc90b8e9c846300ac11842458b163b6a121c21f130648ea118c6bf1306006c8e98b34844f47244514225803e006c60642218b460fd40d2817b044208f42c58f3484430fd42d181a5041f162c790420580d2006c50a420384ca1c4a0fac517206d07be4d289b3073a1a020f5c26513ed07764ea81dd0f6107960348bdc82ef17840bb41e180da11f401681de82ef18dc0bb41df89aa2afc3a0842908b63d4a0eec4d90529076e3fd86ae8047008c32b41d98a3e28520ebc26917b501060208a1483ab08dc83f843b04ba44e42cd41d1892e42642c98a6a839b0b5c15c41c993f6297c50a40438be20c6c0218a4c838713bc44841bd8bca02320ddc2ff00522a1a018c031136106c67a48f4d0d22167c0198f7b221a0bb412f848313de174a0d7c4d506ee1a0492541a9887a2aa2070d1d3086e0382005c00b0f4501d60058074834f002c23441a380162f8a0d0c00b0d55067e0058662833b002c4e4419b801613e20cac00b0d29064600582b6831b002c93b418b80163f8a0c2c00b137d060e00586f682f7002c5144173801610220b7c00b184505ae0058f4e82d3002c4e0416780163f9a0b0c00b148d03b600580ec82bb002c3ec415b80160dba0acc00b1475004e005801282a7002c2c0414d80160fdc7f184d313aa197492541498f82488a09bc45b0e4d04b627b888101dd04ae21b8abe8207040c6ab4121a18e2ae47be411988f609fa089c7cf0d61013e21e804e8207160c6aa41018b161f2a07fc5871b5503f60f58a8681f7097c1ac8429024903de27b807281eb))))) (q (q (q (ReplayFast.packedGroup 6 0x3340b68e10829b17bc5c98c6916b902e604c80810bde41b40a680b883a73aec2c28ee0829b01ac121864d050603fe2c28ea0817317bc836806b0c9a10ac14140a7a04602e439784d91ebe130c28b8e10814317bc21b88888103026404080ff0142007c08685ef20da074c23e848b014e05340dc82fb20d213647b9414d8bde41b4692814d0b16348a053c47d014e0b9a0e9c5ef20da474c1b840a18132020407f806b021a00ac113827b0bde41b4015806b021a1ae43a5848b03a61614149912709b213d40508d24852717bc8368d1b1df640ec0a68ef883a7074c74084f5224d09ee035810d005603f63588f4905fa03f44ca40a7821a029a123c47f0601091628b856c844f11f40e441d380d6043401586b11e921ae43a583f703a6028481d91a509b2449c11341d383a6193468041d3805601ac08686b11e92485c68240ff813217bc00580ff003e074a07fc0810132002c07f802b00d6043435c874b0016122c123814d0489091e67d82931d2503fe24580ff09b2028467d424599f640ec74840ffa24e39f2040c099010217bc83680b4810303fc04c800b0102007c122847d000a051c85084130bde07fc836848b1ca233dc0dc824704f639e41b5835f0a2e1efa13dc4e7060a41a2123c49b04f61d7454842458102007c04c800b0bde074e8368e6e810302640e985ef20da122c12281070101091623e806b005607220e9c0990016051c2458e5119f6074c1498e9306be0dac1ae884a83a733ec3728e8e83833dd43d28e1081ff02642f7906d0132092c2779126816b48dc72d40998132091c04c80ff002e02d45a24137803e070205ac09901fe007c00580b481b3323c2c18c8a816b31d43938adb08b61314578843d157e0b3a053c1b922f1026604c80ff002e2e5c00580ff0132029c00f8e711d1602d423e801b1826036474c83f102d23eaa06cc3f106020e2467e40b58132474c73f40a7813203fc00b8b97013203fc17580a70b3e0fc40b48ac90489029e07f8099014e002c17581ff04f6104c24d80b51d1611f40b28e9d1cc23a6415582c9065209940e98a30816b002c745800308fa1c9c22d84470f020a9474c40a7813203fc00b82eb014e167c05a8ac9174902d62cf91d315923b12053c00b01fe0264175801702ca029c5d280ad177d029e0b280a7016a474c78f40b5802e02d4132847f01b21e847cc8781026e0f7206cd1d31a51029e1f880a6816b3c548e98bb6813303fc14a80990a420bd4000847d1f1a0d8c005837707e2005c0b280b5054603641c7c6bd173d02d605a8b9a8547067468241e78b3e05bc56485e91a2d03661f8800b014d02d629082f5001634041f88165014f004c06c807c8133002c07f829506ee02d404c83f101fe002c05386bd1d25029e00b8b95000a13840f482a30969026600b801b00060fc47478b95182212041808cfb0026029c214899101321c9a05ac0b5001603fc14a81e706ed0e2600980d98e4e10f406c42ad8b3e2b220f3c59f00162b2472f40b5801603fc14a8377082607fc24d827b0712005c72f8e8f1d262e541c780b90436079c05a82ac871f1364271881319f50e2600b800b09c20e241c78bba8713002c00d838918210e3e0f680b88713002c72f8e8f1326016467d4377802e007c002800103fe0ddc23e852106c645247c88f8d09b239d45c88cf71cf22b5c3a986910ace2d3a1bbc01f1cdd0dbe3938b8b15b507a63cf874f0f2e3d24000899503d23f421afc6910bd2167c8ca429586be0dbc1bb80ff052a0e241c5cdc51716103a1c4c017003e0e145c842958b3e005c00f80051cda05bc0d185e9052a131456d8b92852b148425b8f7705290d7e1af80fe86df0dbc07f4385887620021bbc0ff06de2ab41bb4381812e20021bbc5f10b3e05bc1b8c01f1cd90dbe1af8363002e0d9674191d317350d8e44787811e9207b4811435f8016005c2c38f1723a62ee2194ccfd21f60b7c16540ff81fe09b2187c59f02dd0a96132847d1e9a3d243e087bd209e3dd207fc0ff054a002c087832900de435c3c4879f061e48e423d858b0b0e1f1465a8cb309b249f2187c32900de00cc290828b0b0e32da152c00b054a03fa169c10f0a42433a0a4c48104ca0522152c10f22e21e2413b847d247103fe07f826c80b317c40af89e700b20b4a127c58318fd03fe07f800b0652093c15e830f05490d0e2c68c9481ff00ac005834306be0a942c3810f00d600ac3608789111e0fcc08786b91efe03fc7508ad302d23a8a1afc7cd06b7002c1a043598b0e162c795434380560d0c73e835788de13143a0845b0da90d0e19f810f00d600ac36087891d023d7473643418b1a39ba19fc58d1de50cd61768f748653161c651430fa3a609d2167c58b194d0a9623784c5081d0a5672e8e85225e3a1a07fc0ff050b162c784417b88c21b5207fc3f302d239d2050c2fb0db5002e0bd800b0142374a005c0a1001614fc11190cb04d9002e005858d014203fc14a8d6a84bb163415b40a180a202820bcc4350ef61c7a050c1790142066c6a54179831a066c12e8111014235a4050817905f2040203ac43d02be01d212ec00f04ba0a1415282cf00ca197a167c22308ee006c01989fb09c2168c194829e854b0a14111825d054a019415e42a5803611dc01989fb09c2168c15242858142218212ec19b02f20a140508d6c844f) (ReplayFast.packedGroup 6 0xfcc054801280e701cc0508db50b0e02841a241e9805610820f3c5e123ad00ee1a5803a81ab044406a40bd862202f2018c10b006107960838728838f08948c441bf80de079201fc03f105506f614b8350801f078c007400780de3d6c50a87850e1a1d2c00341b18bca4372039c09500e5048609088530bbe0fb431f41ad89de124c7e64073838601cc0d5d2111c4501ce3e680728333149443f415d8b163ac20a7c10910bd01ce289807282270a8c6cf407380aa01cc6e58dd71b9a377462b8ddb02261794912411380da31a484d80ab09b200a40848113234101ce15e814f09ee01cc151414f80aa05747f6814f0bca0a8a0a7d09b09b201b402a858d1cb639e473a8cf717220bfc877810915aa1f7208acacb18b900e663485eb09ee03bc2ac8039038e3e5c0a7834d022a0cac1e081988303124c07741798b4a06f20aec2331b9209f483f414180de043c107413d883213148b04139804a0d5a09bc10b2331049673691d5172103ee23d81de81c3004473740cd8b16340a02cc111016d003e12e800f00b202e603b81a6813f161c7954059813e016400780b90bde41b4007809f00b202e41fb816b044902e600b801b05d62e5c1f88adb02d61354147409f813e356402c826c813f163404f80cd10c6038408680b905c50386019800b1cde01bc113858701c102e605c829a81c31934783406780ce3042066c24b1c1e027e52b805990c6003c05980590036005c04f80cd07e20dbc5328012819b016400f82b6813f016400d801f00160334007405980b2218c04f82cf01c2148403783f1021e03ec01990d705161e242c3827b1d421af42c58f3e81f703ec87984d915820952070c09f07e205a443182cf00de043c07090d70f12161c13d8ea081c3027c43182cf01c203ee012836f07162e4a070c06f021e1b043c4852100de112422d8dc504a9027e02c886306b601bc290809f006643cc145858709b203842c6828524fa3c2a070c10f00de435c3c4827b0b0e1634783409f86b6218c037810f04960e148da86c1004a027a046c5e30119020627084e31a4901660058863001e020400f801b00b2396c0ac8c0a80b3005c00d801f000600040a380cd0a4201641c0812501c20fc40c180fb09c63d640b58c1681f705ac5e740e1802e007c1128cf71722138c07080f99cee160c73940e181f21bc44d982ed078203ec4cd40598036016405681590279016600b801f044a01645c840cd9cde056460840818016218c00780e1019a0204066852100de043c2c68137024a00cc86b828b0f1209ec8cc8cf703ce340209bc7cd19ee00bc8fa41259cda02b433040fb84be03ec09289dd03562042070c00b10c6003c06680e10103163404040e18a4201bc087858d01c200cc86b828b0d6a1e7c3c4870b04f604dc504831f06ba05fc0db815509b21f1209bce79055a3aaa070c0e10cc21f3415b40e1815a0ada066ce5f0b1a39bc056835881031484037810f1cb6056460580811cba00cc0bd8e628103474c3358b8f08ee009450a40118b0a3a32007c011001e005c04080c98b0e2d42040c13715b61354368400f8022020443180c902c2006c00740c98022020443180c90036007c60681671ce103260088017003e0a24005808110c6004400f80c90526033400d8c0d1cde39e423e80e119ee138c0f6818081c306b400f8005000600040ff815f147a050426282c31f1e13643a98ad705da06dc15784210e8e07b40d8875c819b12bc209801b003e001415481ff0c2207a417e84e10272441425c84c50a2e30340d6836d206628f48818a010a0639d448a81688193032400880170036020443180cd0f9a2e4a066c3f123a6056c60740c980220204431837101770574112408b995e160c65540118cbe022c12e8293001602040088d5904d9004601583f907e2044400880bb04ee01b423e8771101a42a4358872f09b6161c7cc80c904ca3a9435e8ea0819300ac848820d019a032417b81bf095605e2008c11109c2034c17e811100561904397874d0fba26541068fd11f0e187410e8263058e1a941b380110f22445a045c25d059e0a4c04587cd1ab239fa045c06d01020444045872f0e9a0b9c12a91d307e207fc12180e10d7a0a02121cb9f04863aac0b4916285cf044401583f10c820bf43db8995242e44bc7c3820d058e087410f826306ce00441b2879102d22c8c88b42cf801609da164c4290ee102ee17d80ba8557007c72d429385260e1a152c5851cb50a8e2c38ba71d450a5667f858519ed0a4e040886306ea26cc148c5870b163a8a05dc10b09c602ea141cc850b0a322a13dc47b247108c623d8a14841f1b043c4923882db136453b409988fe0f72040c16d0066020404c85ef046201bc836858d041d08c60408099001608c2107c20f0bde41b41fb816903ba3262118c5ef20da0d0a113c47b039105b604c808102da028415e416d8bde16348368c928197310c2c28c44817327543d889b305be032a053c58518f502060408099017205340b685ef043e029c2f7906d0b1a0a420b6c00b0132020405c814d0bde41b4326821f1d1e39bc24090231f2a45a20a6c5ef20da027a05cc0b90102026400581070bde41b40a6821f044e05b432685ef046231a4384416d80d600ac132847f02da408a113c5ef20da041c2f7833f18d233ea0a6c107029905b639786e91ebe)) (q (ReplayFast.packedGroup 6 0x1ce29283da807300e403980830bd631a4622803900e6160c6248a810155020e0418a8101ee032a041c0990242020a065c03900e6032a055c5851885026603980390132207407b80ca813300e40d6827880e702ac02b8072810b2a040904083807209e2039c03900e620740504073807202ac0398083013201cc055808500720a0a042c08520bd02861278c7a8107020c04cc0a704f5020e1408ee3190900e601c808309ea17bc0368073013211fc132856d0a2e080c2254099815600e40418057013219347bc8d3f0b0a07aa04cc08309ea00e42f78073013203f412282928133020c5e280390c9a074c03980390c9a01b40ff86f901fe1d72041c0ab00ae060401c85ef00e6020c0508a81024e02640dd810d01ee3fd466540a18072028406b41bb9dd6345c0fa829681af00e404181bb1ef2035a04cc06d00561b04107878903de02646a0845d1a4906ee04180390142049e0c08073024e042410e412780562034397820f234a098475f4083830200e403980831502049c07b81bb051e04340e085851fea33120e0cff5199106ee015880d0e5e0a3c90b8d00824f049c0c08039015601cc0dd810903823fd42c2822683833fd411941bb860a01b4015808f0509020e01c80a1010600e47bc8115a3fe0452041c073060a060401c80ab0106028408481e881070284015880d0e5e01b40418285037607020c0c64d007300e402b80aa81eb33fc2c18d02807300e415380f481fb099423f806d0056203404187c70b8103d60c080fd007217ac27a807301ea07ac132856d0a2e3844101c71b0f021a147a483350c5507ae2f58c69178a348207ac0fd051200e60c0807301ea04b410181eb01ee00e20f5cebb1d820a5c29281ea807301cc0c0820301ea07fc2c48eef1dd200e414b85251b110a5e132802b1c221a3c3c081b71e9227b47cb41ef805601b435a82f3010607bc17681b71f2d07060e08f0e840703d407b8297030203d40968073040604340f5c1ff01de0adc23b872b0f8600e46c98d9503d6365a15bc1ff01de159c7cb82ed00723dd46c9420380da00ac40686c10f121f1c397820308fe099490b85bf0132169c785429781ea03dc0c080f500e607fc14b810d0072480a14bc02b101a1cbc0dd85850b12485c79f40f5830203f403980f51a2e3464689847f04ca27dc3e38f5f0132116c688885b0b0634246df8d1481eb0a5c0c080fd00e60adc2f284cf1a42349407a8d26856f0a5c0c080fd0242045214bc18101fa01cc90085851a7e03d46a042898bd631a48ff41e99dc607a20c0c0fd0302207407b8294830303f41448181035a0452144c18101fa47fa0e0c7b71f8a265208acd230b06347a07ec1c1022a01cc07e82a7052e15b428b8293178a0a2475d42978bd613d4036802b101a2f143e38ee31d7611fc13285c101050a262c48ee88503417c10d81fb058620ea07ec115015601cc0e080fd0bca0a0483681d2850300ac1328281010a0822140c72f1ebe1fa470842638b4e0262130c58507f20a141828ee481fb01cc08a81c1024e3b8c04a80fc838301cc036883b058602ac0e081fa84073c342c18f068377161479c411580aa04520c7c1fb031e07f208ac20300e602ac08a81bb103a396a101c073015604540dd81ad03d33af42c18eb8837700ac084806d037620740478e78837700ac084880d0e5e01b441d82c303d22c440dd41e9a09219620e0c21b20bd06ee0d68f0a822b015408a9236829f0b840fd411580e600ac084880d0e9a1cbc03680ab0b0a3a9417d802b02121ac47e9925d03c606ec7f48add0cb20e0c58e826104c60cf42c48bea815701cc055800f18ae045403980ab03d2080c0f4814f01564284039800f0bde12bc2098ccf114a3e5c28b82ed0381080e0078f7919b507a603980ab029e061c43181b9005601b408386b505e607bc08a800f1bad053e036807300560454055800f0bde053c27a89cd1ef2218c0f48cd119b6436c086847f04ca020c3e485c083d32734431806d0056003c08381b90d6a0bcc0f78de503d22f146f741ef80da00ac23f91c283d327344318107001e0bec0f4414f80e602ac007814f040607bc6ac8df0840735646ef41ef80e602ac08a814f03de003c2f784af08260a04431853d114907be007806d1ab2377c1018dee829f01cc055800f029e07ba140c06d05fa04340418dd683df17bc63487a6829f01cc08a80ab001e01b40a78de9040638620a7c305029e07a603685850106384a08ac64d0157045414081ef015504c690a8e78815702ac08ac2a7051103f60368ebf1a123aec327830508fe09944218083026207a2055c0ab0512372c40e9034815702ac1448a81022a2a0415e40ab85120a5c07e807300da03dc54080ab05f6042404185a881fb03dc03680731502163407e8d251e1e080e13286f881fb01b401580fd0212348469387e904050a5e14b8dd50b0a06b46e64297851203dc03680730b0e0a5c01580fd021233fa14bcea50b0a2a0473c40f588fe099407a9216852738443478781025e4872147c85b1a110a261408bc502250a16036808303a50a06140812102250a060d6811284fb01a40368bca84f701b463a4243a14e0cc2119cd85020e3442113cd09020e35f210ecee50b0a3afa107cf0f0b0a3cea106c525141a0d843c2874b0fe24472039c0731d92484404a8e228153) (q (ReplayFast.packedGroup 6 0x333a14cc2c705c6218c14c8dce85c70b1c6ee8dcb1bb6373c6a584e101a645ec88c42e18ad21a8c190815485ab034c6fb42118422071410a42cf8ab22902108c21115060f2c10a42c780ee0ade0d38126842b01dc06f864b04290aae0698dce854f01bc7af879d1dfe105c506429981a637746e5908921aa0bb488d8cce852f420c23d858d06de39d214ac86306c218a44048af30d0e376a07dc02101f5010628f8040852742a48838a14851f15e4836428d86660d3c5ec40e981d23d1a13cc11104f10a267058e170fae2ff2084c47b02110a1626281490f2e2882141c069002a285207dc06501f509e6291836124a9098e5f78261898a293a02cc4e100b1097e16a90b284bb00b424089fa822b04542374245887e165a069c12701a6375a0edc4e30216147c0ed8a3284671de43c48802844f0c645bf421da0660be2026c06909a21d0402682cc84330bb437a40fb802a101a069c0fb1b6e375401980d31ba211ec10c821d18ae099472587c7029216fc3c08262843b02e46a5421980de160c0ef8dd8841f0bcc7cc87730f02200a07dcdd5038603ec3e98b7481f7034c6e883f101f601bc034886302b62fa207dc02701f504f6271813c841b08645104207821a04446a9820380f6069a0fac4e1016d07a62628a208073134411687d303da3e0c01c811c81a707a406981d509aa3e0c5f48a811ba604443e98f2516ea06bc01380151bb6138405b806524f2315a0f4c1e91b9507be193817683db14b4279886c83d7379c2c18de281a707a46e58db71bae002c6ee81d5035e376c17e8a811ba6044427080d30a5d07a60f480ad03a907a60b082f903a9074e0e98e1483ab070c6ea41d38b06386a0e1c5831bb1070662a8f83085226ea0ddc0330902099450241b189aa3e0a0c0c48100d640420bcc4d122b105b62368ff682cf1f3412e416584be081a020c06d00420102098d1cf236904b60348b2e824b00446e9801104d9048601583d31f8a2a1a08ac4050da903be3a78f9f01dd04260b6820c81df47ac4ca407380de01ca05dc3f301d90216508832a80ab043444e40118022015424a80ee80ab01540e18084815301a460640958b0a37b2042c0950022021440d91d5015216142c68ee31f76378a054ceb90b0e160c6ef8fbb1d79021604280b5012b0044054881b02620044054881b052a025405491410c9a00448ea881b082604b40708127017616147538d7302122e6205dc1251ad640c403780bb076d025605480950022206c71181b124a10426084806f06c20602054c0a9010a04c2054c0a90362048408a40a9a282025419780a903620484096c1b1002201dc1f9812d1386059a096c011036201dc1f98e770b16270c6e640a99c1e02140b2837d021205e405485891d5235dc758812d173902a6054816682cb39d40b28d6a83331624711418194ea273a0b8ceb1156e37720b3c5890b1a37620b2c165206239ec72d81991cdd03e624680f880234504008412d86c21a1c7f4812d13521d340b88a74825b0bfc3438a990ad22bba04acec9025900e63c981628023025401c8e6f007200420a1c7ed1f6a3f7426989d50cba07ca096c095024f09746da40fd821201ac1b080fc81ff40d442f8dde81fb00a44e840cb97e230a400d8dec8073070c01c40c381fa032a041c5630aba0dca01cce0f00aa050c041812d018600e404184f70f62049c63a40c3810603fc09680a901fe3b2407f8039010613dc0b38181143a06ec8188e5b000a000c0008d6b1cf239ec17e80c2837700e404184f70f6200645e041818f6206040d6c0ab002a30320c0c019003a2ce20b3c0391702006471140ff81fe050e04184f7224d03fe041812d0072113c04ccb91002e3732041c09901fe02a407f80831f7609e2093c0190b122d5207fd1d3010600e404a80ff1682007c5a440ff802e006462c40c38a4a3e1c7b883db0e9a030c7af8a0c81fb006400e8b3081972e8c00a8c1e8107020c05480ca81ef160c75840d781ae2ec400e8b3a81af005400c8c2e8197020c01c80990ade02ee00c8fbb01f102ae597801d1721026654081ad0241020e01c80830132334400f80171a1221945af40998132333c00b80ab017621945b440bb800a000417e81ed03e21d644ca4099999e005c04c91d316d5026600b80bb0132474c5b44099803e005c00d80d723a62cac5b280990195035e6718d2517a234843fa80cb88fe1e1c43140bb835a02ae00f8cf681331344819837f22ad020e01c80830f9a0aac6e54083810600e404a80ab1bba000c0e3816710c606e41b0852501323f3c17f847f1c3102ae00f80bb01563c4a05dc01f000602ec0b3886303720d8429280991f9e0bfc23f8f0e8177007c00d8c2d01570bfc0554083835a00e404180cb1cb6373417d80ab800639ec05d80aa819700e400f92268157218c04cc1b900e70d8403940838072020c04c8e331bbe005c0ea8ba28133007c00c8db903aa2dda041c0390106026405580cb05fe0a646f840cb8006071c0b38863206206e43f483da815739e401c80cb02ce02aa065c2ff00720014000886306fa1e5481881b91fd22a643a388091e963f4c54e8a9b0c26050a055c1d5007d026601c83f3065e0a346dd801b1806056c431837d0f2a40c404c4083810600e204cc1b91531020e00f8003038e36dc6ee8ddb0fea0bfc43181b92396) (ReplayFast.packedGroup 6 0x1ae47d281b9006229fc27185190a2204ea071cb6f005a04340c08429157e132206dc10d056246e41c78b9a80a711f4506404180de1484118403f890203ea010c0971b9e025c6e591d300420fcc0ad8097007e218c3e68dd101b62dd400c8dcc807f0144010d1d3012e038c010823d024a2dd462b80f3022201046e8402180420444092402181c6025c010803f024a2dd462b805317ee381400a804080a7014c079c01517d1014e8688dd0807f01ec15b4021812e315c029809701c60a345ba802100221f3401f86c10d721e7c6e98d4b0e1a1d2c8e5875f010e333a071c09700a6377206dc125236a315c8e78b74813f1c343a5809e819b3c645408ef2819701ac35a870b0a46028c16c824c812f025c12a40a380d6083204fcf7f010f04441b085231432021c1594073804201ca04bc7cd024d021e10c817e80e70194075898e80a7014c72e80530f9a03fa029c12700a60c2a02ccb7b002a2fd2029c0530f9a0952029c05304960fcc09291d30c66056c02888630b1a31d45c88099026239ba029c053003601642c68e7118ea2e4408880650042162c35a8e771ce61b744268f251cdd01668e9824a80a717bc836809e809b161c83680a28077049c0138313000d009e0038011010e397404380271b9616340394027800e014c3268087171e001c02980591cca40d401380870076001c0ac804d181502560088254810f021c04a8007012e027e008824a812f014c6ac8006812b001c0088dce810f001c029864d010e1f4c0934087810e00d406940878076001c02982c710c6034c037810d029a020623d8017004e0722029c08100a6001c81a8a8124e902060298dca80e71f4c72d405380a6001c093805f95020a42029c03b000e004402f807321120bb40298863021a472c15987490fde37746ea8dd90a4a19ca029c0070022017c039827320fe0fdc029816b042901ce06982ee80bf00ec02f8441000e218c8e583f70bca054c2d2908905da043415987490fde1d347af8ddd1baa149436485af0ca1017e01d8441000e0fdc2f281530b4a09cc83f8081042100ee01d92790b161ada01dc03b24f2027c70340598c9a034a021ca811cdd00ee01d9279000e2a041a0403ba4f2380c04a8a81000f001c0934023802a05ea003c7cd004600ec0038059052100ee6e780070046034c844831500860aec5358147007501660eb80e28047008c02c8dd314ae374c00381a30595008e01180598766016412a8dce80b3017c003807300b20a42040c159024d01ce02f811124f20b1c43182770a42161c0938ea102b21f4c23d8c151732009c141405384e6014a02fc0d3000e37542c18dd900b3068c0934053838a2a12011c26d05a9001e0118125058e008c93c886300a6001c2c5858d1d3602b473840078a820df4003805921120bb413985b5016607fc0338e9f1cc239fc6098e8b06c20434039801b0a4a0acc574874d0e920eec38b87ef04ce194c12c8744800f001c02cc58d0529001e2c68e9f00ce39c47308e7f18263a647458361021a006c23d85250b1628540038e9b004e33f402f8b9680a7374c011c401058e01641868053032a0634431806701021f346c78e6f1002021c73c822519ee008c04b408794ba0c6c137826904be0a8a040c0530f9a3732029c059061a0b1c93c8541010e218c0298273211229ac8ae831b0a0603346c78e6d06360c34040896701e60c6c03380cb021209fc00d80da82130c5418d82df13660dec1cd8237151d036e09b8cf68197032c0188d1c819b422418d80ad034e018c0ae866106b2076c0664053861a014c06d8e6d061a09e473740db9dfa3c0c78892711e25014e18680ad02b2014c33091630b163a4408c8ea880a7036c60e801b00a5036e2c58f26810f0b1c93c8059010e0aac6e690890636069c0318dcf1ba2076c66740d1802a0a2a043cdf3015a15ca02cc1d102ce050416381d124f2150405981ff06fa0a5402c85b504e6422443182ed00ce0e1c291810f06c20acc88c83db15d21d341dd82670e1e1e743a2817d14421b2c2a785050b16133202cc2c703a249e414a837d0282218c087852300ce01647328e5b1cba397c605847b056a08142c58cf5004e399c02f8b8e80cf01bc033405986c2148c087854100b205c40848e6d181e069c00d808719f204cc068870f026a3bfa068c74d1eda0acc74282ed02ed021e291810f21fa036c068873b133a136450c8a330f32021c90241098c22043c14b8c170212162c2f08c18852f0d84291810f016607fc00d82a7026e1d343f98ff30566194c32882c507720c1c3ab87550b0e1c8c2a186650cf22e220b8ce6f1cfa304400d80310b1633ec0608e9080b30d84291810f02e201647418e8713fe1a1c37784d915e60b8467c405984f2016400d801718360a5c59742799cea046473c405986c20a9c3a68ff3058609e4755829700b2009c5cd427986c2148c087847b138a119c5f787850e1a0b620b8ce7d1d1e09e47494141858e074493c82951cf63a246bd8e951cd63074087852100de006c09b8d0700a6422486a82ed1d6613841c68f450676009c3cf91b90e9e017c0b840539d2a04dc6838ead08f6050484180271d66014c5d0429586fa15040388159002640c46c7892a83a30b1c14c8195031a15046ad81d110c6474c1be8dcb1bba2fa46eb8dd116ea0a548da80150efa)))) (q (q (ReplayFast.packedGroup 6 0x140938003061a0002001c041024d0006000800318ad005e03781da800700046e980030002376a001c7cd002e00040028029055a00d400d8003021604946e840038006007a01ac02907e2038a014c7cd07e2005c0008005030600a401a88631ab6007c087831b04e209ac11a81a707de01f416b81b30246131402184b6806b005c00287d30f9a00044248217051a373c081802d021e00d2014c01707e200140c187cd00021b8c085802910c6356c25c80438f321e0c0298dce8053042c01480170fa61f340008217051a373c01ac32303e9007e66a8cdf0ffe335a00dc0011b9d005e093800101a60c2a000c035057a001400b80010be6036c04b812704ee1eec1484017800a000400b86d30be6013200bc0050002094414f80970002004400284e7002e110423e87bd09361dd47d2801f0b1a139c513851721424564553845b0e0e17cc041804303e202f423e84e7005a1a1c074801b15da04a408b8a3e8087010c04c80bda0da39d204cc4e7005a03a4097801a81073fdc73d401f8022126c00283f7030e020c43187070372079455082ed0c2a44948858a9f06aa180c0cf9158802f16342c38017006a3c0200dc4810d0e2a8200bc09709ce00140008017003614ec0bc8e72803739cc273816d00363a8435987730eea162c3f787db21de0bb4885835d141e145c7cd8ea280373cf400f8db11872006c6cd4017830e1fe40638063002e35ac73a810704b9025e2c68001000a161c00885f320da3bd2020c093000900d600280930001007e3bc86b2802f01440e34003863609c411a801e8003049c04b80350fa6005c064801700060004020847d013100d61368005006a03f42f6831d02de02f413588370582213c33883ef04260f1c89886250b22157c2e840fd8cbe025c01a80fd07e2001415682910bce054c1a381091a0e34143ff8cfa8213042c27190a904ed007e5f0801f07dd03f60028849052100d604b803501f9040674887ff1d6103f6002865f0b0e0a4474684430c7a01b442e8cfe806b00d400280fd0b0e1b4431e8c4481fb001404b86d103820be201ac097006a042c08780050b0e03f431e8cc902c20be207ec203020100d62208587006a0a42035c06b0a460e3200fc3690399001600f8dcb003e001462b40539bba014c6e840399bb603f46674005803e489c00f8dcd0fa60012010c47d04c5001601c80050042007c043c7e11ba100e601c8005803e374c0868087000a000c084807f07e2008400f811902b6218c6ad91cb026211f491c87850e1a1d2c7bf817d05660ac425b854f066e37742ec86f282630464098412588fa00b40924131803e374208cc13102110436086801f1ba50436010802d0212021c002805107e2056c431801f01a606740d1873f08fa14844c681d2810f04241f8811902620434010801f010e380208cc10902620fc4010801f02b604646e841318042007c10b80d2821b04340ad8862810f01b40434109803e0c8c084412589c209847c74109803e04240928dd3004211f4036802d003e044435a8783088207641444125803e04940888dd2824b0084084806d005a007c35a8783024a2fcc0798e0c824b0084016810900da1ac47a6801f10320fc418b80d282330b4c4314109803e374400f8bc3003e374c010801f040e00b406985a103ea37546ed89e1038503fe23e8a1281e711f43eb40e380f62f92065ce9123c63a4a00fc1270fa6007a043c02d0d8208ca00fc01f002e032404382d1003d021e010808708fa007c00b8003000202660ef84c8810f007c020c01b002e13242c380411771007e00f8386810311dc1118ec2803f007c32f404388fa01b40168292803f0a4400f85870b1a2a04739401f8522007c010858d0086044473884d5149e066c745404380420a44021804b83c2049a021c5871d2e049c2c380210522007c021802d1d1a01ec0d085a11d4a095c3f591851829010e1488587004200d67468ea1006a13842718ea503de33fa01ac481005a09747c78065098a3e0c60a403180ca304200fc3870062005c0648031004200d400b801f172a02640f084c8808306c459b4035802e006c00f8099165e162c0d88b9c8063197c010803110c60204020858d005a436c3c4810d006a010c0298e7b05923d0201ac3f7021a012c04381690069021e016806b03b9012e737804b03463a3a020c02100620204431858d021a45cc3a6802d21b61e24020808700a60b4c74f4087821a3a2c74a836100aa0b0c0654041805a436c3c4827708fa010404392391ce1021e0d182d31d310106016810d010e01042148abf1ce10206010803110c6038c2c6810d005a436c3c4858b00d63a4473b8b9d00a63ac42f7830f01023aa2071c0210062218c2c58e9105a63a6a06dc3f501c500c643080310b1a008406d81270bca04341fa804b006a038e2d08152809701ac025825c81b700e414d40c196ba05d45c84031824e008401880c1020213547c1874108b6036c0888d7081b73d5c5318bdc818300b408690db0ef20a4455f84d508523e0c3a0845b010e04340608c13233e3a5a060c10d005a45ac1fa80c10b420614752919f18350306750919f182d021e016818080632dbc07184c9172e2afc21485f5005a043403586b90e1a45cc3a690db0f3e1de41fc83f522d6036c162803116ba021c0608f25178d00c6016810d00d6) (ReplayFast.packedGroup 6 0x24007800300aa01667d580d51d5e160c752405581423eac1f880090d7a05cc024c0491d52160c7504049829212043c080490b0635dc91c8e90809335cc91c8e8c808f17a429986931ea9011665e8583196d0056290801480433a2c06a8e928037006c03e81a6803f0f8c1728040803707fc004800f0006007c29985a30036014c209802103fa07ec0168a69053a0bc4334856508a500860ff8009001e000c00f84290b46006c01c83f1031618fc29984bb00660b0c172802107ce1a6c12d908f03f20d740c983c50436164c2e680450eea1de43a58f9f041203c40ff8ff3132a225479b404580662b1420d84d908ee15aa016c18f0245007e2d1801b00720fc40c5863f0a66014c25d801f0a66168c010869b211e064c2cb848f0ba500861f7823b03f20a842cc401f87c60b941cf85fb008219a434b859680370fc40d2400987e200840b5800900363fdc22d80571502004400f84f310da14c402482c3008e01140048ff7004211b401640478012006c26882cd1fee008400f84f310da14c402482c30a2e11b403f842908b6015c54083f1009e1ccc53c84490f0a1d2c628804700aa320a027ce91009b160c74640499fee07f43b68f6a808b35b40248e88805b0fe402240218012006c0ff831300ae00840168a81020a02e4026403d80de3a02010c009009e00f4010404980b2012476340598d921f4402a404580223c5c2c18044807b1344116811d007a07b40b1404f80a6006e00d81590012006c0c68020809b134408e803d02c6073c27981551102021201ec3e9023a06d41a98122805b013c004402188e63fda00dc0091502134400f81ed0035007e2688adb0e82069c00f9051013a11ca00fc4d115b61d041478257045a04740b1837f07d200f47b5401b800600441ac80030d52293c3304009803e078c004801a803f007c0168291135a0082016c02d0521011e639816b181500863e6801f0b0e0a447318e9717323a0455f81af043e10a47238ea4802b0054141835708f635d200dc02100361f340238e811d4e398c74b8cff0066044417d84e31c9a2a3488c8d7300f614d40358ea1220a31ec2488017039629140cb89d901c9011e010801b0f9a3a047538e631d2e01d45cc818d10ce31ec0068c15042e05847c18ea1050a35ca006c11100ca0054090800d016d00863e680211d023a9c74b8e8d006600ac67f81db0172287a015ce9707e2011c076816b173235cc0268c148043006c3e68e811d4e398c74b8e8d004231ea00dc067031a07fc033802b00b215e416d83f104ae063c4f584c5002601ec7538e9718f6219c5cc8d73182a005400d40678f9a28bc1f8832d00ce3a047538e971d1a3a945cc80330a3e004c076816b00c635cc0688c1480cf28bc3e68e811d4e3a5c7468c7b0ffe3a92030c067037e016a02cc2db217d00c613e803118ed013600a83568053380c02c813916f5007e6ea8009803e0024014402b945e0b6c01581fa8013012c004804d00c101ae24790c880c3012c1274017848210f45a140099ca600243e680f7049e02e470e85831a0635dc00b8e848013394c3e6804701ee00241f8824f01da05ac70e85830a3a3a1460c8b9d00660182004c0f7008e1f341f88a2f05b642ac0fe821b049e004c076816b00c60a740c7864b057227ac08d82ed098a05142c180091d2202c45f7879708ee3d240b280e480130024087820b1b6636746d6872f09c212ca014c029000601361f88078805300a40e18ddd09aa06bc56d8dd3157e10a400183f1009a38246fa8fb709c21dd47bf8a1901da016a026c41108b6000c1f88dcf006603b40b588631c7e1b5427082268057014411c82db03fa063c14e825b02360ae41f1815f0485007e0598003003e012c729802b009601cc05987cd1c3a014c02685831d5e3a145ce84e103763aa410b8c19002a01ac0cd8d7680e7012c72984410f9a012c2c18eaf02023a1200fc0b3003e000a01fcf2f1e322ef46188265007d007e025804d00e6007c0418e530166014c08880870b063a447428b9d1d5212040a482650f2e03ec60c81611f0607a46bb4087822202cc029802b0b063a447428b9d042e3064032801502420a0405b800d01e9020e5178f62803f01cc025801f1c3901ce026804b145e1f3403785831cce3a6c010c06d02220082037c5831d09018600a814a80a71c9c87680a500c1013607b804b89aa2afc7ee82e90b2a0e8c30740498b063b2a00fc489003d011e12081a8808b00440664043802a01ca020c0390ff900ee01d8000804f009c0004039847e053a003c0070001000e0018c56805b135416f821d0159000e001802d1b9d00d67ba87a5111d00b60ea812b024d00a609581d4803f13ec7e6401b821e028a001c0031ba600046db81d50096006c0058dd08037049c00d8dd101a60fc40ea85a11372372a00dc1d5035e374408881d5005a034c10b8bc31bb607d44d68322801b1364176802d001a062435a82f301d6001420a8049008e08040ab8151018900161768065002a00340c480eb01f61c7410081b724e60112001c1271502000c00882ee8007049c0008003000a002c29c8dc11f362af2002c0d3000616841fb801b000a17ac0a9401b87ee17940a94005800a000c093822d09a215cc7c181ed15b6352c1918038800b034c00185a1024e05bc2f985e503d5000e04381268003)) (q (ReplayFast.packedGroup 6 0x5a40074019803208bc7e38ae480333f1c1158018801326cc37885ad000e0fdc004816b000100760028dca803708a40fc4019a126166200ac583002a38b200bced51c590056033804a8027001c6db400d800a049a005c003024d00264d982df09a627546868122800b002c0068009000a007c34084d305d20afa005c00900160012007c4d31f6a3f7400c85e503e60e94340400b85d2063c00c400980124364002400980060024738920f001300147ee821b05d23ed4004800d0006003c72d81110026002c67b802f05f6082c396874b0566066c81840138006003c72d800502223f7410d8009000606340288c75172200940ff8c0d005606b400d866d03421cbc3ae8208801f001491b8009027e47f400480510b0a063463d8fb505d2002c0c682750222161401a8c1500ca008a005c3f5002601ec04d4009800a43640058003016a0034002800905d2079c3a88fdd0436000c0708015001e08840ca8275004200fa00ac111001a0ba40f387511fba086c0018e7b1cf22e4428f82fd004a082c077872d0f3e1d2c00a82b3098a40cc81840098012002e0018834801300141748751003a3ed4124800d000600b428f80091cb6302c0618b8f08be01a47b780250efe1e2436a86d90d8235a4048810b18e6002c67a4009803a00141748751005a147c7ee821b001a00dc0048069037e00cc018812d181e10b4057800b179d002600182e90ea2147c01b8009022200e400b8b2f004a1b04047879f0052306a00bcf6f0f121b0400b90d704ea02ec5c94039801200e45978bdd004a045201cc1110a3e3dbc3c28789002e2dbc04f80c0806f04441748751000630345c880a9002e00dc3cf80298052478a016cfdd04363ed4124800d000639ec60e8e6b01ae2e8422f80690222009400b8a6320be1afc3c48c831a0e1cbc2239137041211dc3418d7a803b3a2c72f8111000639bc608801d001a3a540028fdd04360ba43a88b95005a00e473e803303ce010201cce8b1cbe04440018e6f1822003421680af008633ec0058c76805b1d445ca8025022230442fa806100b6005c04785230f3e032c014c4c50029007e172825303f9002e01481c500ee007c005837901be0f9c1e08fe080530c0c0e2855715ae0b3a00cc4d3133d0036006800301f217bc1fb8142801b12ec00c800d246d006600684bb0006396a006c00d241e00340018e70801b0034014802d007a065400c802180da029a00cc01923a6065413a803e803306548e9848d0b0a00e47ee8b9918f6008410d801900da417c67f403d801a00b401e803323a60444020c585004600945cc403f8222008e2c28b9900463a9201ec02d006b12347da8fdd05d2100c85d402d801a00b40ca8034806f000c5c881ad1cf200940474035800600a400683f3005a03b48e98b91004a00d2016c00d00520444016803d23a60fcc001803f000607fc3ae8287172231d473a8cf7006e091c17d85171ad62bec7b8403d800609ec8e98111007a474c1f986bd000607fc3ae827b035a1be467b4035835a3034739817b1ad500b60068029005a287401c802100060fcc01a803f82d203e201ac00318ea39d473c8d6b05fa00d2016c003001a00a48e9828704f604440168003007b006c606402d8bd2415428085650c6a135c39c802d05da0b0c0d68a86805300a4006403380c60642014c0030052168c04680f8805730340328c748053000c07040238032023a010c5e920aa448428085650e72188c19285951f9207e200dc1ad1cf231d417e8120802f00940444015822212da006c005000600341108fdd04360ba42f18003006620d40078e7905fa10e427080ef098a1f7c30d400d9fba08ec12085e3007218dc00690650d2218942d685570d31003e90a843907fe391a006c6370489002e01c83c3008206f426e81f880130064055400581f2000e0048d59000a000c004800f06150016001800900ce1f3401e40038012003c00280d30b3e2b2400280030012003c6e54005801212ec00180671f11000e00181590012003c1f8800500ce05a4069400587e2000c0768009000a218c005800f1bb2374c006836f0d6d00362c18028800b016400483f1000a168c0c5400580120fc435e8061000600cc02780171f5604440028d75182e00545cd400588f604f4002802b19fd001608f85831832008c6bb400380360584004800f0006019c002800d0012003c00184bb00ce0362006c01b0336002400780030976019c002801b001a00847308c0b1cd220643b9878301e6398a010c009001e000c03384bb1da10036004800f0006019c25d841307e21af4040804707e2002400780030d7a12ec61084c700ce00cc0298ed1041e302c5118b8e800b002400d803f033600140078003011603540224005807e0024007800300a600e401980051f560b0c06a818f151e306c0068b9e800b0084119874f1f3e154c52784c508fa00cc7d580f501aa04447c782af18362e7c26c8004807f02841f88009001e000c35e81730bd2014c7d581110066104c01f847d149e392c262872f0f8e3e3c8b084d901ea1dac60b800d173500fe026803e80370154004800f0006006c25d8033067201246398e5f1cc235a407f8e688093002400d833900aa003c00184bb07e21af406e8c73001212ec0248e6080ab0024007800300aa019e2f184d5157e3f741748ff080ab) (q (ReplayFast.packedGroup 4 0x471180051b9900060038001000638ac00480150025001e0008ec9000d002600081e3000e002c78e400180120004002800d0b0a373454081c2801b00040028dd50013017c0068001801200040104009800200240078e2d0b0638ac000c0290012428402b800114d609cc018907f005d00260048017221644940678019000a007c0088019000a0a440694019802e00647168093033100660048017224a004454082dd0031005e00d80171cc6388401d80250549006e00b83870039006672080d28013002409380110012017c069400980ae002400b80051c410026004802300320c4c00d402380122cfc01d401b802e02d2004c00904a200ac0898251061200ac00081d70fa600ca008c01b0046017400880232186009a008c02304a2005c008802c8037008c008801b04a2005c016c3131d6a0044924401b804600d4013822f1fba0066013822f0032006c0fb8349005900d6011802b006a1f4c0048112806b008c0048023061200ac00081d7006700b405f90a1005e00c62ac87ac805f039407380710c9500b62ef8ae4805708bc86c801903f1005e154801700533b2401d402595020c4c00c9086802f005c001800d002d00860108db6802f06ac5408016804700447128011000a02546e740218b1638b45408e40803f2a04093400f87ee) (ReplayFast.packedGroup 0 0x3000a001c908800080071004000c009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34416 : (runProg 6 (evenMask 217) (s34416,get4 s34416 0) p34416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h74 h85 h111 h115 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s34416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z4972,Z941,Z941⟩,⟨Z1727,Z6960,Z1727,Z1727⟩,⟨Z2985,Z7539,Z2985,Z2985⟩⟩,⟨⟨Z250,Z4196,Z250,Z250⟩,⟨Z1201,Z5199,Z1201,Z1201⟩,⟨Z1996,(R (R Z7116 u21 21) u85 85),Z1996,Z1996⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z7655 u21 21) u85 85) u118 118),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4458,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1377,(R (R Z6121 u21 21) u85 85),Z1377,Z1377⟩,⟨Z2235,(R (R Z7339 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3434,(R Z7743 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z646,Z4730,Z646,Z646⟩,⟨Z1519,(R (R Z6806 u21 21) u85 85),Z1519,Z1519⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7436,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4002,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z5000,Z995,Z995⟩,⟨(R Z1812 u115 115),Z6984,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3035,(R (R Z7567 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z287,Z4250,Z287,Z287⟩,⟨(R u96 Z1242 96),Z5291,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),(R Z7140 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u111 Z3256 111),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4514,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1403,(R (R Z6481 u21 21) u85 85),Z1403,Z1403⟩,⟨Z2313,Z7358,Z2313,Z2313⟩,⟨Z3464,Z7779,Z3464,Z3464⟩⟩,⟨⟨Z681,Z4905,Z681,Z681⟩,⟨(R u96 Z1557 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2719 113),Z7461,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3708⟩⟩,⟨⟨⟨Z160,Z4062,Z160,Z160⟩,⟨(R u116 Z1031 116),Z5036,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1871,Z7057,Z1871,Z1871⟩,⟨Z3105,Z7602,Z3105,Z3105⟩⟩,⟨⟨Z317,Z4322,Z317,Z317⟩,⟨(R Z1306 u73 73),Z5351,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R Z2134 u73 73),(R (R Z7295 u21 21) u85 85),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3327,Z7696,Z3327,Z3327⟩⟩,⟨⟨Z537,Z4582,Z537,Z537⟩,⟨(R u32 Z1426 32),Z6734,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2346 u110 110),(R Z7390 u118 118),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3531⟩,⟨⟨(R Z748 u47 47),Z4928,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u96 Z1599 96),(R Z6875 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7496 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3820⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4122,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1154,Z5076,Z1154,Z1154⟩,⟨Z1934,Z7092,Z1934,Z1934⟩,⟨Z3147,(R (R Z7636 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R Z348 u67 67),Z4394,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u74 Z1347 74),Z5403,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2203,Z7321,Z2203,Z2203⟩,⟨Z3382,(R Z7723 u118 118),Z3382,Z3382⟩⟩,⟨⟨(R u74 Z605 74),Z4666,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1485,Z6769,Z1485,Z1485⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7416,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4944,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1642 32),Z6936,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2921 113),Z7515,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4978,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u50 Z1732 50),Z6970,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2994 u114 114),Z7544,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z263,Z4210,Z263,Z263⟩,⟨(R u32 Z1212 32),Z5203,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u111 Z2014 111),Z7120,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3233,(R (R Z7659 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u1 Z420 1),Z4474,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,(R (R Z6353 u21 21) u85 85),Z1388,Z1388⟩,⟨(R u48 Z2248 48),Z7343,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3443,(R Z7760 u118 118),Z3443,Z3443⟩⟩,⟨⟨Z653,Z4738,Z653,Z653⟩,⟨(R u32 Z1523 32),(R Z6813 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7441,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4018,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1016,Z5006,Z1016,Z1016⟩,⟨Z1818,Z6993,Z1818,Z1818⟩,⟨(R Z3050 u115 115),(R (R Z7571 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z294 u66 66),Z4266,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1254,Z5327,Z1254,Z1254⟩,⟨(R u48 Z2047 48),Z7150,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7682 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z518,Z4534,Z518,Z518⟩,⟨Z1407,(R (R Z6491 u21 21) u85 85),Z1407,Z1407⟩,⟨(R Z2318 u47 47),Z7363,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3500,(R Z7808 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z695,Z4913,Z695,Z695⟩,⟨(R u96 Z1561 96),Z6837,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2748,Z7467,Z2748,Z2748⟩,Z3721⟩⟩,⟨⟨⟨Z164,Z4076,Z164,Z164⟩,⟨Z1095,Z5049,Z1095,Z1095⟩,⟨(R (R Z1896 u33 33) u53 53),Z7065,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3121,(R Z7607 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z323,Z4338,Z323,Z323⟩,⟨Z1314,Z5358,Z1314,Z1314⟩,⟨Z2144,(R Z7302 u118 118),Z2144,Z2144⟩,⟨Z3335,Z7701,Z3335,Z3335⟩⟩,⟨⟨Z548,Z4606,Z548,Z548⟩,⟨(R u96 Z1440 96),Z6738,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2352 48),Z7397,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3557⟩,⟨⟨Z764,Z4932,Z764,Z764⟩,⟨(R u96 Z1603 96),Z6887,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2833,Z7500,Z2833,Z2833⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4142,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1180,Z5085,Z1180,Z1180⟩,⟨Z1946,Z7099,Z1946,Z1946⟩,⟨Z3154,(R (R Z7641 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨Z353,Z4410,Z353,Z353⟩,⟨(R u74 Z1353 74),Z5537,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2210 u47 47),Z7325,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3388,Z7727,Z3388,Z3388⟩⟩,⟨⟨Z622,Z4678,Z622,Z622⟩,⟨Z1498,Z6777,Z1498,Z1498⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7423 u21 21) u85 85),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3618⟩,⟨⟨Z897,Z4948,Z897,Z897⟩,⟨(R u96 Z1648 96),(R (R Z6947 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2930 113),Z7520,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3976,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z983 u67 67),Z4985,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6974 u21 21) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2999,Z7551,Z2999,Z2999⟩⟩,⟨⟨Z270,Z4218,Z270,Z270⟩,⟨(R u32 Z1219 32),Z5227,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 Z2018 111),Z7126,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3248,(R (R Z7664 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨(R u1 Z426 1),Z4486,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,(R (R Z6451 u21 21) u85 85),Z1395,Z1395⟩,⟨(R u48 Z2255 48),(R Z7348 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3451,Z7765,Z3451,Z3451⟩⟩,⟨⟨Z660,Z4746,Z660,Z660⟩,⟨(R u32 Z1533 32),(R (R Z6819 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u116 Z2672 116),(R Z7448 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1021,Z5018,Z1021,Z1021⟩,⟨Z1840,Z7013,Z1840,Z1840⟩,⟨Z3075,(R (R Z7577 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R Z299 u66 66),Z4282,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5337,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2084,Z7156,Z2084,Z2084⟩,⟨Z3319,(R (R Z7686 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z525,Z4546,Z525,Z525⟩,⟨Z1411,Z6720,Z1411,Z1411⟩,⟨(R u111 Z2334 111),(R Z7372 u118 118),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3506,Z7813,Z3506,Z3506⟩⟩,⟨⟨Z705,Z4920,Z705,Z705⟩,⟨(R u32 Z1575 32),Z6847,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2754,(R Z7482 u118 118),Z2754,Z2754⟩,Z3756⟩⟩,⟨⟨⟨Z184,Z4090,Z184,Z184⟩,⟨Z1133,Z5058,Z1133,Z1133⟩,⟨Z1905,(R (R Z7070 u21 21) u85 85),Z1905,Z1905⟩,⟨(R (R Z3130 u53 53) u57 57),Z7617,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z329,Z4362,Z329,Z329⟩,⟨(R Z1333 u10 10),Z5365,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2171 74),Z7309,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3351,(R Z7707 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z561 u73 73),Z4630,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),(R Z6743 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2362 48),Z7403,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3564⟩,⟨⟨(R u111 Z770 111),Z4936,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u96 Z1607 96),Z6922,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2838 u115 115),(R (R Z7504 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4158,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5163,Z1192,Z1192⟩,⟨(R (R Z1972 u104 104) u110 110),Z7105,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3158,(R (R Z7645 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z374,Z4426,Z374,Z374⟩,⟨Z1363,Z5663,Z1363,Z1363⟩,⟨(R u111 Z2227 111),Z7330,(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3422,Z7732,Z3422,Z3422⟩⟩,⟨⟨Z633,Z4694,Z633,Z633⟩,⟨Z1505,Z6785,Z1505,Z1505⟩,⟨(R u48 Z2464 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3644⟩,⟨⟨(R u50 Z903 50),Z4952,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6951,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2937 113),Z7529,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3986,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4995,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6979 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z3018,Z7562,Z3018,Z3018⟩⟩,⟨⟨Z277,Z4234,Z277,Z277⟩,⟨(R u96 Z1235 96),Z5247,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u111 Z2023 111),Z7133,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3252,(R (R Z7669 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u74 Z504 74),Z4498,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1399,(R (R Z6465 u21 21) u85 85),Z1399,Z1399⟩,⟨Z2302,Z7352,Z2302,Z2302⟩,⟨Z3456,Z7773,Z3456,Z3456⟩⟩,⟨⟨(R Z667 u73 73),Z4762,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1547 96),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7453,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3701⟩⟩,⟨⟨⟨Z153,Z4054,Z153,Z153⟩,⟨Z1027,Z5030,Z1027,Z1027⟩,⟨Z1848,(R Z7030 u118 118),Z1848,Z1848⟩,⟨Z3082,Z7585,Z3082,Z3082⟩⟩,⟨⟨Z310,Z4302,Z310,Z310⟩,⟨(R Z1301 u73 73),Z5345,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7167,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3323,(R Z7692 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z533,Z4558,Z533,Z533⟩,⟨(R u32 Z1419 32),Z6728,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2338,Z7379,Z2338,Z2338⟩,⟨Z3514,(R Z7843 u118 118),Z3514,Z3514⟩⟩,⟨⟨Z735,Z4924,Z735,Z735⟩,⟨(R u32 Z1579 32),(R Z6858 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2796,Z7490,Z2796,Z2796⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4102,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5071,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1923,Z7085,Z1923,Z1923⟩,⟨Z3134,Z7632,Z3134,Z3134⟩⟩,⟨⟨Z336,Z4378,Z336,Z336⟩,⟨Z1340,Z5379,Z1340,Z1340⟩,⟨Z2189,(R Z7315 u118 118),Z2189,Z2189⟩,⟨Z3372,(R Z7713 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z588 u10 10),Z4650,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1457 96),Z6765,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7409,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4940,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1630 32),Z6932,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2865 u52 52),(R (R Z7509 u21 21) u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4182,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u85 85),Z5195,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1978,(R (R Z7111 u21 21) u85 85),Z1978,Z1978⟩,⟨Z3184,(R (R Z7650 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z380,Z4442,Z380,Z380⟩,⟨Z1372,Z6039,Z1372,Z1372⟩,⟨Z2231,(R (R Z7334 u21 21) u85 85),Z2231,Z2231⟩,⟨Z3428,Z7738,Z3428,Z3428⟩⟩,⟨⟨Z640,Z4714,Z640,Z640⟩,⟨(R Z1514 u85 85),Z6796,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u113 Z2515 113),(R (R Z7432 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4967,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1712,Z6956,Z1712,Z1712⟩,⟨Z2959,(R Z7534 u118 118),Z2959,Z2959⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,Z4973,Z942,Z942⟩,⟨(R u50 Z1728 50),Z6961,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2988,(R Z7541 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z259,Z4198,Z259,Z259⟩,⟨(R u32 Z1203 32),Z5200,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1998 u47 47),(R (R Z7117 u21 21) u85 85),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R Z7656 u21 21) u85 85),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4462,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1379,(R (R Z6245 u21 21) u85 85),Z1379,Z1379⟩,⟨(R Z2239 u108 108),(R (R Z7340 u21 21) u85 85),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3436,Z7747,Z3436,Z3436⟩⟩,⟨⟨Z647,Z4733,Z647,Z647⟩,⟨(R u32 Z1520 32),Z6807,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7437,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4006,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z997,Z5001,Z997,Z997⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6987 u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z3046 u115 115),(R (R Z7568 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z288,Z4254,Z288,Z288⟩,⟨(R u96 Z1244 96),Z5293,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R Z7147 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3259 u128 128),(R (R (R Z7679 u21 21) u85 85) u118 118),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4518,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1404,(R (R Z6483 u21 21) u85 85),Z1404,Z1404⟩,⟨Z2314,Z7359,Z2314,Z2314⟩,⟨Z3465,Z7781,Z3465,Z3465⟩⟩,⟨⟨(R Z692 u10 10),Z4907,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1558 96),Z6829,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2724 113),(R Z7463 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3713⟩⟩,⟨⟨⟨Z161,Z4066,Z161,Z161⟩,⟨(R u116 Z1034 116),Z5042,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1873,Z7058,Z1873,Z1873⟩,⟨Z3108,Z7603,Z3108,Z3108⟩⟩,⟨⟨Z320,Z4326,Z320,Z320⟩,⟨Z1307,Z5355,Z1307,Z1307⟩,⟨(R Z2135 u73 73),Z7296,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3328,Z7697,Z3328,Z3328⟩⟩,⟨⟨Z538,Z4586,Z538,Z538⟩,⟨(R u32 Z1430 32),Z6735,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2349 48),(R Z7391 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3533⟩,⟨⟨(R Z749 u47 47),Z4929,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u96 Z1600 96),(R Z6877 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2821,Z7497,Z2821,Z2821⟩,Z3821⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,⟨Z1165,Z5078,Z1165,Z1165⟩,⟨Z1937,Z7096,Z1937,Z1937⟩,⟨Z3151,(R (R (R Z7638 u21 21) u85 85) u118 118),Z3151,Z3151⟩⟩,⟨⟨(R Z349 u67 67),Z4398,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u74 Z1349 74),Z5405,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2204,Z7322,Z2204,Z2204⟩,⟨Z3384,(R Z7724 u118 118),Z3384,Z3384⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4670,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1488 u21 21),Z6770,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7419,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3615⟩,⟨⟨Z883,Z4945,Z883,Z883⟩,⟨(R u96 Z1643 96),Z6939,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2924 113),(R Z7517 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4979,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1749,(R (R Z6971 u21 21) u85 85),Z1749,Z1749⟩,⟨(R Z2996 u114 114),Z7545,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z267,Z4212,Z267,Z267⟩,⟨(R u32 Z1215 32),Z5205,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2015,(R Z7123 u118 118),Z2015,Z2015⟩,⟨(R Z3234 u47 47),(R (R Z7660 u21 21) u85 85),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u1 Z421 1),Z4478,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1389,(R (R Z6355 u21 21) u85 85),Z1389,Z1389⟩,⟨(R u48 Z2249 48),Z7344,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3445,(R Z7761 u118 118),Z3445,Z3445⟩⟩,⟨⟨Z654,Z4743,Z654,Z654⟩,⟨(R u32 Z1530 32),Z6815,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7442,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4022,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1017,Z5013,Z1017,Z1017⟩,⟨Z1820,Z6998,Z1820,Z1820⟩,⟨(R Z3051 u115 115),(R (R (R Z7573 u21 21) u85 85) u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z295 u66 66),Z4270,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1255,Z5328,Z1255,Z1255⟩,⟨(R u48 Z2048 48),(R Z7153 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7683 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z519,Z4536,Z519,Z519⟩,⟨Z1408,Z6715,Z1408,Z1408⟩,⟨(R Z2319 u47 47),(R Z7365 u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3501,(R Z7809 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R Z697 u10 10),Z4915,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1572,Z6839,Z1572,Z1572⟩,⟨Z2749,(R Z7469 u118 118),Z2749,Z2749⟩,Z3733⟩⟩,⟨⟨⟨Z165,Z4078,Z165,Z165⟩,⟨Z1114,Z5050,Z1114,Z1114⟩,⟨(R (R Z1897 u33 33) u53 53),Z7066,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7608,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z325,Z4346,Z325,Z325⟩,⟨Z1316,Z5360,Z1316,Z1316⟩,⟨(R Z2158 u10 10),Z7305,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3337,Z7702,Z3337,Z3337⟩⟩,⟨⟨Z557,Z4614,Z557,Z557⟩,⟨(R u96 Z1444 96),Z6739,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2359 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3559⟩,⟨⟨(R u111 Z765 111),Z4933,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u96 Z1604 96),(R (R Z6889 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2834 u115 115),(R (R Z7501 u21 21) u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4146,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1181,Z5087,Z1181,Z1181⟩,⟨Z1950,Z7100,Z1950,Z1950⟩,⟨Z3155,(R (R Z7642 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z354,Z4414,Z354,Z354⟩,⟨Z1355,Z5592,Z1355,Z1355⟩,⟨(R Z2212 u47 47),(R Z7327 u118 118),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3394,Z7728,Z3394,Z3394⟩⟩,⟨⟨Z628,Z4682,Z628,Z628⟩,⟨Z1499,Z6778,Z1499,Z1499⟩,⟨(R u111 Z2453 111),(R (R Z7424 u21 21) u85 85),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3619⟩,⟨⟨(R u50 Z898 50),Z4949,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1649 96),Z6948,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2933 113),Z7521,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3867⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3978,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R Z984 u115 115),Z4991,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1765,(R (R Z6975 u21 21) u85 85),Z1765,Z1765⟩,⟨Z3005,(R Z7557 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z273,Z4222,Z273,Z273⟩,⟨(R u32 Z1221 32),Z5235,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u111 Z2020 111),Z7128,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u111 Z3249 111),(R (R Z7665 u21 21) u85 85),(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨(R u74 Z497 74),Z4490,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1396,(R (R Z6453 u21 21) u85 85),Z1396,Z1396⟩,⟨(R u48 Z2260 48),Z7349,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3452,Z7768,Z3452,Z3452⟩⟩,⟨⟨Z664,Z4751,Z664,Z664⟩,⟨(R u32 Z1534 32),(R (R Z6820 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u116 Z2673 116),Z7449,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1022 116),Z5019,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1843 u52 52),Z7014,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z3077 u52 52),Z7578,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z300,Z4290,Z300,Z300⟩,⟨(R (R Z1280 u17 17) u57 57),Z5340,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7163 u118 118),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3320,(R (R Z7687 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z529,Z4550,Z529,Z529⟩,⟨Z1412,Z6721,Z1412,Z1412⟩,⟨(R u111 Z2335 111),Z7374,(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3509,Z7815,Z3509,Z3509⟩⟩,⟨⟨(R u74 Z714 74),Z4921,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1576 32),(R Z6851 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2758 u53 53),Z7486,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3758⟩⟩,⟨⟨⟨Z185,Z4092,Z185,Z185⟩,⟨Z1138,Z5060,Z1138,Z1138⟩,⟨Z1918,Z7071,Z1918,Z1918⟩,⟨(R (R Z3131 u53 53) u57 57),Z7629,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z330,Z4366,Z330,Z330⟩,⟨(R u74 Z1336 74),Z5366,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u74 Z2172 74),Z7310,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3352,Z7708,Z3352,Z3352⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4634,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z6744,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2363 48),Z7404,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3566⟩,⟨⟨(R Z771 u80 80),Z4937,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1608 96),Z6924,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2839 u115 115),(R (R Z7505 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1193,Z5176,Z1193,Z1193⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z7107 u21 21) u85 85),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3163,(R (R (R Z7647 u21 21) u85 85) u118 118),Z3163,Z3163⟩⟩,⟨⟨Z377,Z4430,Z377,Z377⟩,⟨Z1368,Z5746,Z1368,Z1368⟩,⟨(R u111 Z2228 111),Z7331,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3424,Z7733,Z3424,Z3424⟩⟩,⟨⟨Z634,Z4698,Z634,Z634⟩,⟨Z1508,Z6793,Z1508,Z1508⟩,⟨(R u48 Z2466 48),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3645⟩,⟨⟨Z920,Z4956,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6952,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2939 113),Z7530,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3990,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z4996,Z989,Z989⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6980 u21 21) u85 85),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7564,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z281,Z4238,Z281,Z281⟩,⟨(R u96 Z1236 96),Z5265,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2026 u104 104),Z7134,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u111 Z3253 111),(R (R Z7670 u21 21) u85 85),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4502,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1400,(R (R (R Z6473 u21 21) u85 85) u118 118),Z1400,Z1400⟩,⟨Z2303,Z7353,Z2303,Z2303⟩,⟨Z3460,Z7774,Z3460,Z3460⟩⟩,⟨⟨(R Z669 u73 73),Z4778,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1548 96),(R (R Z6825 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7454,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3703⟩⟩,⟨⟨⟨Z154,Z4056,Z154,Z154⟩,⟨(R u116 Z1028 116),Z5031,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1854 116),Z7034,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z3087 116),Z7595,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z314,Z4310,Z314,Z314⟩,⟨Z1302,Z5346,Z1302,Z1302⟩,⟨Z2110,Z7168,Z2110,Z2110⟩,⟨Z3324,Z7693,Z3324,Z3324⟩⟩,⟨⟨Z534,Z4562,Z534,Z534⟩,⟨(R u32 Z1420 32),Z6730,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2339,Z7381,Z2339,Z2339⟩,⟨Z3515,(R Z7844 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z741,Z4925,Z741,Z741⟩,⟨(R u32 Z1580 32),Z6859,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2797,Z7491,Z2797,Z2797⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4106,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5072,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1924,Z7088,Z1924,Z1924⟩,⟨Z3135,(R (R Z7633 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z340,Z4382,Z340,Z340⟩,⟨(R u74 Z1341 74),Z5390,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2191,Z7316,Z2191,Z2191⟩,⟨Z3373,Z7715,Z3373,Z3373⟩⟩,⟨⟨Z590,Z4654,Z590,Z590⟩,⟨(R u96 Z1458 96),Z6766,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7410,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4941,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1631 32),Z6933,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2866 u52 52),(R (R Z7510 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4186,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1197 u85 85),Z5196,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1989,(R (R (R Z7113 u21 21) u85 85) u118 118),Z1989,Z1989⟩,⟨Z3191,(R (R Z7651 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z385,Z4446,Z385,Z385⟩,⟨Z1374,Z6043,Z1374,Z1374⟩,⟨(R u111 Z2232 111),(R (R Z7335 u21 21) u85 85),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3430,Z7739,Z3430,Z3430⟩⟩,⟨⟨Z642,Z4718,Z642,Z642⟩,⟨(R Z1516 u85 85),(R Z6801 u118 118),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u113 Z2517 113),(R (R Z7433 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3654⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4968,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1723,Z6957,Z1723,Z1723⟩,⟨Z2962,Z7536,Z2962,Z2962⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z957 u17 17),Z4974,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u50 Z1729 50),(R Z6966 u118 118),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2991,Z7542,Z2991,Z2991⟩⟩,⟨⟨Z261,Z4202,Z261,Z261⟩,⟨(R u32 Z1206 32),Z5201,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2001 u47 47),Z7118,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3211,(R (R Z7657 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4466,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1380,Z6287,Z1380,Z1380⟩,⟨(R u48 Z2243 48),(R (R Z7341 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3437,Z7753,Z3437,Z3437⟩⟩,⟨⟨Z648,Z4734,Z648,Z648⟩,⟨(R u32 Z1521 32),Z6808,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7439 u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4010,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1011 u52 52),Z5002,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6989,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z3047 u115 115),(R (R Z7569 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z289,Z4258,Z289,Z289⟩,⟨(R u96 Z1245 96),Z5305,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z7148,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4522,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1405,(R (R Z6485 u21 21) u85 85),Z1405,Z1405⟩,⟨Z2315,Z7360,Z2315,Z2315⟩,⟨Z3467,(R Z7789 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R Z693 u10 10),Z4910,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1559 96),Z6832,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2731 u85 85) u118 118),Z7465,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3716⟩⟩,⟨⟨⟨Z162,Z4070,Z162,Z162⟩,⟨(R u116 Z1035 116),Z5044,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1893 u33 33),(R Z7063 u118 118),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z3109,Z7604,Z3109,Z3109⟩⟩,⟨⟨Z321,Z4330,Z321,Z321⟩,⟨Z1309,Z5356,Z1309,Z1309⟩,⟨Z2136,Z7297,Z2136,Z2136⟩,⟨Z3331,Z7698,Z3331,Z3331⟩⟩,⟨⟨Z544,Z4594,Z544,Z544⟩,⟨(R u32 Z1431 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2350 48),Z7393,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3542⟩,⟨⟨Z761,Z4930,Z761,Z761⟩,⟨(R u96 Z1601 96),Z6878,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2822,Z7498,Z2822,Z2822⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4134,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,Z5080,Z1167,Z1167⟩,⟨Z1941,Z7097,Z1941,Z1941⟩,⟨Z3152,(R (R Z7639 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨(R Z351 u67 67),Z4402,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u74 Z1350 74),Z5416,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2205,Z7323,Z2205,Z2205⟩,⟨Z3385,(R Z7725 u118 118),Z3385,Z3385⟩⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨Z1489,Z6775,Z1489,Z1489⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7421,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3616⟩,⟨⟨Z894,Z4946,Z894,Z894⟩,⟨(R u96 Z1644 96),Z6944,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2927 113),Z7518,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3886,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z962 u17 17) u51 51),Z4981,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6972 u21 21) u85 85),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R Z2997 u114 114),(R Z7547 u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z268,Z4214,Z268,Z268⟩,⟨(R u32 Z1216 32),Z5206,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z7124,Z2016,Z2016⟩,⟨(R Z3235 u47 47),(R (R (R Z7662 u21 21) u85 85) u118 118),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R u1 Z423 1),Z4482,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1390,(R (R Z6401 u21 21) u85 85),Z1390,Z1390⟩,⟨(R u48 Z2253 48),Z7345,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3446,Z7763,Z3446,Z3446⟩⟩,⟨⟨Z658,Z4744,Z658,Z658⟩,⟨(R u32 Z1531 32),Z6816,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7445,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4026,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,Z5015,Z1018,Z1018⟩,⟨Z1822,Z6999,Z1822,Z1822⟩,⟨Z3052,(R (R Z7575 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R Z296 u66 66),Z4274,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1260,Z5332,Z1260,Z1260⟩,⟨(R u48 Z2050 48),Z7154,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3317,(R (R Z7684 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z522,Z4538,Z522,Z522⟩,⟨Z1409,Z6717,Z1409,Z1409⟩,⟨(R u111 Z2332 111),Z7366,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3503,(R Z7810 u118 118),Z3503,Z3503⟩⟩,⟨⟨(R u74 Z702 74),Z4916,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1573 32),Z6841,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2750,Z7471,Z2750,Z2750⟩,Z3735⟩⟩,⟨⟨⟨Z166,Z4080,Z166,Z166⟩,⟨(R Z1116 u21 21),Z5055,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1899,Z7068,Z1899,Z1899⟩,⟨(R (R Z3127 u53 53) u57 57),Z7611,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z326,Z4350,Z326,Z326⟩,⟨(R Z1328 u10 10),Z5362,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2162 u10 10),Z7307,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3339,Z7703,Z3339,Z3339⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4618,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z6740,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2360 48),Z7401,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3560⟩,⟨⟨(R u111 Z766 111),Z4934,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u96 Z1605 96),(R Z6896 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2835 u115 115),(R (R Z7502 u21 21) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4150,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1184,Z5121,Z1184,Z1184⟩,⟨Z1957,Z7103,Z1957,Z1957⟩,⟨Z3156,(R (R Z7643 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z359,Z4418,Z359,Z359⟩,⟨Z1360,Z5631,Z1360,Z1360⟩,⟨(R Z2214 u47 47),Z7328,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3395,Z7730,Z3395,Z3395⟩⟩,⟨⟨Z631,Z4686,Z631,Z631⟩,⟨Z1502,Z6780,Z1502,Z1502⟩,⟨(R u48 Z2461 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3620⟩,⟨⟨(R u50 Z899 50),Z4950,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1652 96),Z6949,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2934 113),Z7523,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z985 u67 67) u115 115),Z4992,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1770,(R (R (R Z6977 u21 21) u85 85) u118 118),Z1770,Z1770⟩,⟨Z3006,(R Z7559 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z275,Z4226,Z275,Z275⟩,⟨(R u96 Z1229 96),Z5241,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u111 Z2021 111),Z7129,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3250,(R (R Z7666 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨(R u74 Z498 74),Z4492,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1397,(R (R Z6457 u21 21) u85 85),Z1397,Z1397⟩,⟨(R u48 Z2261 48),Z7350,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3454,Z7769,Z3454,Z3454⟩⟩,⟨⟨(R Z665 u73 73),Z4758,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1535 32),(R (R Z6821 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u116 Z2674 116),Z7451,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3684⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,⟨(R u116 Z1024 116),Z5020,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1844 u52 52),Z7019,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z3078 u52 52),Z7579,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z308,Z4294,Z308,Z308⟩,⟨Z1281,Z5342,Z1281,Z1281⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7164 u118 118),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3321,Z7688,Z3321,Z3321⟩⟩,⟨⟨Z530,Z4554,Z530,Z530⟩,⟨Z1413,Z6724,Z1413,Z1413⟩,⟨(R u111 Z2336 111),Z7375,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3510,Z7827,Z3510,Z3510⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4922,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u32 Z1577 32),Z6855,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2787,Z7487,Z2787,Z2787⟩,Z3759⟩⟩,⟨⟨⟨Z186,Z4098,Z186,Z186⟩,⟨(R Z1142 u85 85),Z5062,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1920,Z7082,Z1920,Z1920⟩,⟨Z3132,Z7630,Z3132,Z3132⟩⟩,⟨⟨Z334,Z4370,Z334,Z334⟩,⟨Z1337,Z5367,Z1337,Z1337⟩,⟨(R u74 Z2182 74),Z7311,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3353,Z7709,Z3353,Z3353⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4642,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z6745,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),(R Z7406 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3574⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4938,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),(R Z6927 u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2840,(R (R (R Z7507 u21 21) u85 85) u118 118),Z2840,Z2840⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,Z5193,Z1194,Z1194⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z7108 u21 21) u85 85),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3181,(R (R Z7648 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z378,Z4434,Z378,Z378⟩,⟨Z1370,Z5800,Z1370,Z1370⟩,⟨Z2229,(R (R Z7332 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3425,(R Z7736 u118 118),Z3425,Z3425⟩⟩,⟨⟨Z638,Z4702,Z638,Z638⟩,⟨Z1511,(R (R Z6794 u21 21) u85 85),Z1511,Z1511⟩,⟨(R u48 Z2469 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3647⟩,⟨⟨(R Z930 u66 66),Z4958,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6954 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2946,Z7531,Z2946,Z2946⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3994,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z4997,Z990,Z990⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6981 u21 21) u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7565,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z282,Z4242,Z282,Z282⟩,⟨(R u96 Z1238 96),Z5267,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z7135,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u111 Z3254 111),(R (R Z7671 u21 21) u85 85),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4506,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1401,(R (R (R Z6475 u21 21) u85 85) u118 118),Z1401,Z1401⟩,⟨Z2304,Z7354,Z2304,Z2304⟩,⟨Z3462,Z7775,Z3462,Z3462⟩⟩,⟨⟨(R Z670 u73 73),Z4854,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1549 96),(R (R Z6826 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7458,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3704⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,⟨Z1029,Z5033,Z1029,Z1029⟩,⟨(R u116 Z1860 116),Z7055,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z3093 116),Z7598,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z315,Z4314,Z315,Z315⟩,⟨(R Z1304 u73 73),Z5347,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R Z2131 u73 73),Z7170,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3325,Z7694,Z3325,Z3325⟩⟩,⟨⟨Z535,Z4566,Z535,Z535⟩,⟨(R u32 Z1424 32),Z6732,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2340,Z7382,Z2340,Z2340⟩,⟨Z3527,(R Z7845 u118 118),Z3527,Z3527⟩⟩,⟨⟨(R Z746 u47 47),Z4926,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u32 Z1581 32),Z6860,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2807,Z7492,Z2807,Z2807⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4114,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5074,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1930,(R Z7090 u118 118),Z1930,Z1930⟩,⟨Z3139,(R (R Z7634 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z346,Z4386,Z346,Z346⟩,⟨Z1342,Z5394,Z1342,Z1342⟩,⟨Z2193,Z7318,Z2193,Z2193⟩,⟨Z3375,Z7716,Z3375,Z3375⟩⟩,⟨⟨(R Z591 u10 10),Z4658,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1466,(R (R Z6767 u21 21) u85 85),Z1466,Z1466⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7412,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4942,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1635 32),(R (R Z6934 u21 21) u85 85),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u116 Z2873 116),(R (R Z7511 u21 21) u85 85),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3856⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4190,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1198 u85 85),Z5197,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1990,(R (R Z7114 u21 21) u85 85),Z1990,Z1990⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R Z7652 u21 21) u85 85),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z391,Z4450,Z391,Z391⟩,⟨Z1375,(R (R Z6053 u21 21) u85 85),Z1375,Z1375⟩,⟨(R u111 Z2233 111),(R (R Z7336 u21 21) u85 85),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3432,Z7740,Z3432,Z3432⟩⟩,⟨⟨Z643,Z4722,Z643,Z643⟩,⟨(R Z1517 u85 85),Z6802,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u113 Z2518 113),Z7434,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3660⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4969,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1725,Z6958,Z1725,Z1725⟩,⟨Z2965,Z7537,Z2965,Z2965⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4976,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u50 Z1731 50),Z6969,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R Z2993 u114 114),Z7543,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z262,Z4206,Z262,Z262⟩,⟨(R u32 Z1210 32),Z5202,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2002 u47 47),Z7119,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3222,(R (R Z7658 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u1 Z417 1),Z4470,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1385,(R (R Z6301 u21 21) u85 85),Z1385,Z1385⟩,⟨(R u48 Z2247 48),(R (R Z7342 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3441,(R Z7759 u118 118),Z3441,Z3441⟩⟩,⟨⟨Z652,Z4737,Z652,Z652⟩,⟨(R u32 Z1522 32),Z6811,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7440,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4014,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1015 u52 52),Z5004,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6990,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R Z3049 u115 115),(R (R Z7570 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z293,Z4262,Z293,Z293⟩,⟨(R u96 Z1247 96),Z5319,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z7149,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨Z1406,(R (R Z6489 u21 21) u85 85),Z1406,Z1406⟩,⟨(R Z2316 u47 47),Z7361,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3498,Z7795,Z3498,Z3498⟩⟩,⟨⟨(R Z694 u10 10),Z4911,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1560 96),Z6835,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u50 Z2746 50),Z7466,(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3719⟩⟩,⟨⟨⟨Z163,Z4074,Z163,Z163⟩,⟨Z1036,Z5046,Z1036,Z1036⟩,⟨(R (R Z1894 u33 33) u53 53),Z7064,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3115,Z7605,Z3115,Z3115⟩⟩,⟨⟨Z322,Z4334,Z322,Z322⟩,⟨Z1312,Z5357,Z1312,Z1312⟩,⟨Z2141,Z7299,Z2141,Z2141⟩,⟨Z3333,(R Z7700 u118 118),Z3333,Z3333⟩⟩,⟨⟨Z545,Z4598,Z545,Z545⟩,⟨(R u32 Z1432 32),Z6737,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2351 48),Z7395,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3555⟩,⟨⟨(R u111 Z763 111),Z4931,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u96 Z1602 96),Z6883,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2823,Z7499,Z2823,Z2823⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4138,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1174 u21 21),Z5082,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1943,Z7098,Z1943,Z1943⟩,⟨Z3153,(R (R Z7640 u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨(R Z352 u67 67),Z4406,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u74 Z1352 74),Z5423,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2209,Z7324,Z2209,Z2209⟩,⟨Z3386,(R Z7726 u118 118),Z3386,Z3386⟩⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨(R Z1490 u21 21),Z6776,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7422,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3617⟩,⟨⟨Z895,Z4947,Z895,Z895⟩,⟨(R u96 Z1645 96),Z6946,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2928 113),Z7519,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3974,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z4983,Z967,Z967⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6973 u21 21) u85 85),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R Z2998 u114 114),Z7550,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z269,Z4216,Z269,Z269⟩,⟨(R u32 Z1218 32),Z5226,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u111 Z2017 111),Z7125,(R u111 Z2017 111),(R u111 Z2017 111)⟩,⟨(R Z3236 u47 47),(R (R Z7663 u21 21) u85 85),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R u1 Z424 1),Z4484,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1394,(R (R Z6449 u21 21) u85 85),Z1394,Z1394⟩,⟨(R u48 Z2254 48),Z7346,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3447,Z7764,Z3447,Z3447⟩⟩,⟨⟨Z659,Z4745,Z659,Z659⟩,⟨(R u32 Z1532 32),(R (R Z6818 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u116 Z2671 116),Z7446,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u116 Z1019 116),Z5016,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1825,Z7000,Z1825,Z1825⟩,⟨(R Z3074 u52 52),(R (R Z7576 u21 21) u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z298 u66 66),Z4278,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5334,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2083,Z7155,Z2083,Z2083⟩,⟨Z3318,(R (R Z7685 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z524,Z4542,Z524,Z524⟩,⟨Z1410,(R (R Z6719 u21 21) u85 85),Z1410,Z1410⟩,⟨(R u111 Z2333 111),Z7368,(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩,⟨⟨(R u74 Z703 74),Z4919,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1574 32),(R Z6843 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u50 Z2751 50),(R Z7480 u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3739⟩⟩,⟨⟨⟨Z167,Z4082,Z167,Z167⟩,⟨Z1121,Z5057,Z1121,Z1121⟩,⟨Z1901,Z7069,Z1901,Z1901⟩,⟨(R Z3128 u57 57),Z7616,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z328,Z4354,Z328,Z328⟩,⟨(R Z1330 u10 10),Z5364,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2170,(R (R Z7308 u21 21) u85 85),Z2170,Z2170⟩,⟨Z3341,Z7705,Z3341,Z3341⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4626,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z6741,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2361 48),Z7402,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3561⟩,⟨⟨(R u111 Z768 111),Z4935,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u96 Z1606 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2836 u115 115),(R (R Z7503 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4154,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1191,Z5158,Z1191,Z1191⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7104,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z3157,(R (R Z7644 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨Z360,Z4422,Z360,Z360⟩,⟨Z1362,Z5662,Z1362,Z1362⟩,⟨(R u111 Z2226 111),Z7329,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3397,Z7731,Z3397,Z3397⟩⟩,⟨⟨Z632,Z4690,Z632,Z632⟩,⟨Z1504,(R (R Z6781 u21 21) u85 85),Z1504,Z1504⟩,⟨(R u48 Z2463 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3642⟩,⟨⟨(R u50 Z901 50),Z4951,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6950,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u113 Z2936 113),Z7527,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z986 u67 67) u115 115),Z4994,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1783,(R (R Z6978 u21 21) u85 85),Z1783,Z1783⟩,⟨Z3009,(R Z7560 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z276,Z4230,Z276,Z276⟩,⟨(R u96 Z1232 96),Z5242,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,(R Z7132 u118 118),Z2022,Z2022⟩,⟨(R u111 Z3251 111),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨(R u74 Z501 74),Z4494,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1398,(R (R Z6461 u21 21) u85 85),Z1398,Z1398⟩,⟨Z2295,Z7351,Z2295,Z2295⟩,⟨Z3455,(R Z7771 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R Z666 u73 73),Z4760,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1546 96),(R (R Z6822 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7452,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3699⟩⟩,⟨⟨⟨Z152,Z4052,Z152,Z152⟩,⟨(R u116 Z1025 116),Z5029,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1847 116),(R Z7027 u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z3080 116),Z7584,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z309,Z4298,Z309,Z309⟩,⟨Z1284,Z5344,Z1284,Z1284⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7165 u118 118),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3322,Z7690,Z3322,Z3322⟩⟩,⟨⟨Z531,Z4556,Z531,Z531⟩,⟨(R u32 Z1414 32),(R Z6726 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u111 Z2337 111),(R Z7378 u118 118),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3512,Z7828,Z3512,Z3512⟩⟩,⟨⟨Z724,Z4923,Z724,Z724⟩,⟨(R u32 Z1578 32),Z6856,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2795,(R (R Z7489 u21 21) u85 85),Z2795,Z2795⟩,Z3760⟩⟩,⟨⟨⟨Z187,Z4100,Z187,Z187⟩,⟨(R (R Z1143 u85 85) u118 118),Z5070,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1922,(R (R Z7083 u21 21) u85 85),Z1922,Z1922⟩,⟨Z3133,Z7631,Z3133,Z3133⟩⟩,⟨⟨Z335,Z4374,Z335,Z335⟩,⟨(R u74 Z1339 74),Z5368,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7312,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3357,Z7711,Z3357,Z3357⟩⟩,⟨⟨Z565,Z4646,Z565,Z565⟩,⟨(R u96 Z1456 96),Z6747,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7408,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3578⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4939,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z6930,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2864,(R (R Z7508 u21 21) u85 85),Z2864,Z2864⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4178,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1195 u85 85),Z5194,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1977,(R (R Z7110 u21 21) u85 85),Z1977,Z1977⟩,⟨Z3182,(R (R Z7649 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z379,Z4438,Z379,Z379⟩,⟨Z1371,(R (R Z5981 u21 21) u85 85),Z1371,Z1371⟩,⟨Z2230,(R (R Z7333 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3427,Z7737,Z3427,Z3427⟩⟩,⟨⟨Z639,Z4706,Z639,Z639⟩,⟨(R Z1513 u85 85),Z6795,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7431 u21 21) u85 85),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3649⟩,⟨⟨(R Z931 u114 114),Z4966,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6955,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2958,Z7532,Z2958,Z2958⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4999,Z992,Z992⟩,⟨(R (R Z1791 u33 33) u51 51),Z6982,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z3032,Z7566,Z3032,Z3032⟩⟩,⟨⟨Z283,Z4246,Z283,Z283⟩,⟨(R u96 Z1241 96),Z5289,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z7138,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3255,(R (R Z7672 u21 21) u85 85),Z3255,Z3255⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4510,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1402,(R (R Z6477 u21 21) u85 85),Z1402,Z1402⟩,⟨Z2312,(R Z7357 u118 118),Z2312,Z2312⟩,⟨Z3463,Z7778,Z3463,Z3463⟩⟩,⟨⟨Z671,Z4904,Z671,Z671⟩,⟨(R u96 Z1556 96),(R (R Z6827 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2718 113),Z7460,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3706⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,⟨(R u116 Z1030 116),Z5035,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7056 u21 21) u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7600 u118 118),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z316,Z4318,Z316,Z316⟩,⟨(R Z1305 u73 73),Z5349,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R Z2133 u73 73),Z7294,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3326,Z7695,Z3326,Z3326⟩⟩,⟨⟨Z536,Z4570,Z536,Z536⟩,⟨(R u32 Z1425 32),Z6733,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2341,(R Z7388 u118 118),Z2341,Z2341⟩,⟨Z3528,(R Z7846 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R Z747 u47 47),Z4927,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u32 Z1582 32),Z6866,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7493,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4118,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1148,Z5075,Z1148,Z1148⟩,⟨Z1931,Z7091,Z1931,Z1931⟩,⟨Z3141,(R (R Z7635 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R Z347 u67 67),Z4390,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u74 Z1343 74),Z5397,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2198,Z7319,Z2198,Z2198⟩,⟨Z3378,Z7717,Z3378,Z3378⟩⟩,⟨⟨(R u74 Z593 74),Z4662,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1472,Z6768,Z1472,Z1472⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7415,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4943,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1639 32),Z6935,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R (R Z2890 u104 104) u118 118) u128 128),Z7512,(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R (R Z2890 u104 104) u118 118) u128 128)⟩,Z3857⟩⟩,⟨⟨⟨Z247,Z4194,Z247,Z247⟩,⟨(R Z1200 u85 85),Z5198,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1993,(R (R Z7115 u21 21) u85 85),Z1993,Z1993⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7653 u21 21) u85 85),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4454,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1376,Z6115,Z1376,Z1376⟩,⟨(R u111 Z2234 111),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3433,Z7741,Z3433,Z3433⟩⟩,⟨⟨Z644,Z4726,Z644,Z644⟩,⟨(R Z1518 u85 85),Z6804,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u113 Z2519 113),Z7435,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3661⟩,⟨⟨Z936,Z4971,Z936,Z936⟩,⟨(R u50 Z1726 50),(R (R Z6959 u21 21) u85 85),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2984,Z7538,Z2984,Z2984⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34416 ok34416)
