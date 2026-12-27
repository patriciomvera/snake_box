import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25150 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7895918111459421437968) (lf 15839051814) (lf 90117)) (node (lf 103915460010125) (lf 7896044219945569435678) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 9372026966613175435342) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 137455329034273) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9961448981879765196810) (lf 6715317487938654404632) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12148056213) (lf 7822338313941447966760) (lf 12148056213) (lf 12148056213)) (node (lf 14564368585) (lf 90169483206670) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 738671712278839310) (lf 1056881) (lf 1056881))) (node (node (lf 10256777044239291965458) (lf 7822347312344609701912) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12684992669) (lf 7379508373079091216430) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 108862456250394) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 7748398204264028389396) (lf 3391789) (lf 3391789))) (node (node (lf 270361) (lf 7379535384781250838556) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 9371900851529957670964) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1157555957527330858) (lf 1957999) (lf 1957999)) (node (lf 3277175) (lf 1107978974740693018) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1630359) (lf 6641602564839673528336) (lf 9224480015829785559082) (lf 1630359)) (node (lf 131403519221931) (lf 7896161313535881281566) (lf 131403519221931) (lf 131403519221931)) (node (lf 12544200349672429731860) (lf 111061479989322) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1702428837122097210) (lf 9127018504) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 44533509398537) (lf 8043492068447412797464) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577388695) (lf 9298239969427482083368) (lf 16577388695) (lf 16577388695)) (node (lf 67626072629275) (lf 1157555955648282638) (lf 67626072629275) (lf 67626072629275)) (node (lf 3482023) (lf 747687707626749966) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576596) (lf 7600770212876601507868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 499745) (lf 9371783754641110941742) (lf 499745) (lf 499745)) (node (lf 663585) (lf 141304022384666) (lf 663585) (lf 663585)) (node (lf 3506497) (lf 90170020020246) (lf 3506497) (lf 3506497))) (node (node (lf 161631833538599) (lf 7822338307344378200092) (lf 161631833538599) (lf 161631833538599)) (node (lf 130306960629963) (lf 9372080996614564446262) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203773485231) (lf 1157562556476244038) (lf 140203773485231) (lf 140203773485231)) (node (lf 3416479) (lf 11141414950) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 7527082309176361648144) (lf 9224480053213180903534) (lf 110512261243017)) (node (lf 7583703087) (lf 8043555127638289121320) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215151126) (lf 17248092168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711438235534573660) (lf 1098987169856929800) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1812127763) (lf 7527046284777389129752) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 6863008545114027376684) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 945844442366623764) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 1098989369282871310) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 9297915703657241051164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2105505) (lf 7896161322331974303790) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 141303217422446) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457359) (lf 91269531746326) (lf 3457359) (lf 3457359))) (node (node (lf 6789194545579406164104) (lf 9371927859933582409756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057660081) (lf 14094180434) (lf 132507057660081) (lf 132507057660081)) (node (lf 6420151563962208682000) (lf 134153707487302) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 42334217707533) (lf 7896107262643771342864) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 7379517376979811090472) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 891801246301208588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243729007) (lf 891789696731136012) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 98966516727957) (lf 7822239225953552613400) (lf 98966516727957) (lf 98966516727957)) (node (lf 4094124077) (lf 7822338316140471222316) (lf 4094124077) (lf 4094124077)) (node (lf 16980353229) (lf 945844442500841494) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 9932324884) (lf 3359007) (lf 3359007))) (node (node (lf 17044242358287) (lf 7895990175650529263644) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167328839) (lf 7600896326860307644468) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040943787) (lf 1071947981584711718) (lf 16040943787) (lf 16040943787)) (node (lf 3408225) (lf 91270471270426) (lf 3408225) (lf 3408225))) (node (node (lf 1417261) (lf 8855220868584682405918) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 8043708269816829296716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69827109511223) (lf 17248993398) (lf 69827109511223) (lf 69827109511223)) (node (lf 6862891436130552741904) (lf 130857722740846) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 73733) (lf 6346436645261274316816) (lf 9224443984833743274022) (lf 73733)) (node (lf 6936768500368374268044) (lf 9297996769550045495326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1522263958689046546) (lf 9372026969911710318676) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1693423836756377656) (lf 5460866824533992112136) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 11745239183) (lf 7895909108658213191704) (lf 11745239183) (lf 11745239183)) (node (lf 103915996881045) (lf 7822347321140702724136) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711884953) (lf 1157516373229092878) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 738672811790483470) (lf 2105585) (lf 2105585))) (node (node (lf 12282175639) (lf 9298122867041077215256) (lf 12282175639) (lf 12282175639)) (node (lf 4228341807) (lf 9371756733043346669614) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 115459526115354) (lf 17114587343) (lf 17114587343)) (node (lf 3522863) (lf 108861583835156) (lf 3522863) (lf 3522863))) (node (node (lf 1319065) (lf 7896044218846057807900) (lf 1319065) (lf 1319065)) (node (lf 1486237360290619402) (lf 7822320307239519846454) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826438094895) (lf 909835987185123398) (lf 69826438094895) (lf 69826438094895)) (node (lf 3424633) (lf 13556596762) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13745036271621) (lf 7600833256674315042832) (lf 1126034060549767238) (lf 13745036271621)) (node (lf 131403384971431) (lf 8855419026968287068190) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 725157614459142152) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204713140411) (lf 945846090828759048) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 82209907429036952849055752) (lf 9371657641756916432920) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 7379481350381815316524) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139091) (lf 1125988427059118094) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244303) (lf 11007016974) (lf 3244303) (lf 3244303))) (node (node (lf 50029859676187) (lf 8855148809891132719132) (lf 50029859676187) (lf 50029859676187)) (node (lf 401441) (lf 8855337970971087274030) (lf 401441) (lf 401441)) (node (lf 1827025) (lf 93469495533610) (lf 1827025) (lf 1827025)) (node (lf 3211591) (lf 134150485131286) (lf 3211591) (lf 3211591))) (node (node (lf 15503532199) (lf 7896134290838605381660) (lf 15503532199) (lf 15503532199)) (node (lf 1062970472298815690) (lf 7822347331036307374138) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773255855) (lf 13557309514) (lf 140203773255855) (lf 140203773255855)) (node (lf 3539325) (lf 891806195714146346) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2885787659) (lf 9371756716550672252944) (lf 2885787659) (lf 2885787659)) (node (lf 3288670225) (lf 7379481348182792060968) (lf 3288670225) (lf 3288670225)) (node (lf 119311441748119) (lf 1125988426656464904) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711438235534327868) (lf 738668413609689100) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 15944596496389) (lf 7379481339386699038744) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622825) (lf 7822239236948668891180) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 1071945231933227028) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 1099009160492466190) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069845) (lf 7527046286976412385308) (lf 51129237069845) (lf 51129237069845)) (node (lf 5167980549) (lf 9371909855430677545006) (lf 5167980549) (lf 5167980549)) (node (lf 16040911047) (lf 765703206922960934) (lf 16040911047) (lf 16040911047)) (node (lf 3227987) (lf 93468555034646) (lf 3227987) (lf 3227987))) (node (node (lf 1400875) (lf 7822176178857304195102) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 8855365006862502707272) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011597390000) (lf 134154512121889) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 7526956208386795044880) (lf 13557334090) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 112711552868493) (lf 9371864802941729341456) (lf 112711552868493) (lf 112711552868493)) (node (lf 1491124) (lf 9371765736944066543656) (lf 1491124) (lf 1491124)) (node (lf 5973401673) (lf 10805673996) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889967) (lf 1125976880844062732) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1237015) (lf 8043618169236979400728) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 129753177833494) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 1107966880112656404) (lf 3211559) (lf 3211559))) (node (node (lf 52228882915343) (lf 6862999529118679597084) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023060679) (lf 7527172400960118521908) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091627) (lf 1125991177113255974) (lf 139104396091627) (lf 139104396091627)) (node (lf 3514795) (lf 1343514) (lf 3514795) (lf 3514795))) (node (node (lf 1351112876781576204) (lf 8043591150937750011934) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5436448841) (lf 9372081008709192351820) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672231) (lf 141303218012270) (lf 140204444672231) (lf 140204444672231)) (node (lf 7895909104260166680592) (lf 1108016361223667822) (lf 7895909104260166680592) (lf 7895909104260166680592))))) (node (node (node (node (lf 1171593) (lf 7527028265980833103888) (lf 130853293113386) (lf 1171593)) (node (lf 1433647) (lf 8043681222930297585694) (lf 1433647) (lf 1433647)) (node (lf 119861130461395) (lf 9372026971011221946454) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302812229816) (lf 738668413341253640) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 927837191354318991) (lf 6420178589958019465240) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11437512784544570728486) (lf 9371873823335123632168) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 51133398212635) (lf 891801246435426318) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 7453160223793056235534) (lf 3227907) (lf 3227907))) (node (node (lf 963870386419859607) (lf 6198817663272125448220) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309023) (lf 7822239238048180518958) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 15839010842) (lf 778321) (lf 778321)) (node (lf 3359031) (lf 1098989369685524500) (lf 3359031) (lf 3359031))) (node (node (lf 11544101029) (lf 9297996768450533867548) (lf 11544101029) (lf 11544101029)) (node (lf 128657491853515) (lf 9371864823832450269238) (lf 128657491853515) (lf 128657491853515)) (node (lf 132507192090831) (lf 13288874054) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539321) (lf 1998874) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926082057) (lf 6641611572038928285712) (lf 16376283218) (lf 40134926082057)) (node (lf 1071953480082866342) (lf 9372026940224896368670) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1098997070630109332) (lf 88519813054472) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 138004481663163) (lf 134151425556488) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 114908697043081) (lf 7527028270378879615000) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639449) (lf 9371729710346070769708) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356811) (lf 90170759217172) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440913) (lf 1125990076326559758) (lf 3440913) (lf 3440913))) (node (node (lf 32437673615379) (lf 6346436651858344083484) (lf 32437673615379) (lf 32437673615379)) (node (lf 1548465) (lf 8043699246124900122670) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 115459727441953) (lf 1810641) (lf 1810641)) (node (lf 3342663) (lf 909817294749253654) (lf 3342663) (lf 3342663))) (node (node (lf 10920724719606218145800) (lf 7896161312436369653788) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1062970472097464460) (lf 8043735281518988918842) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9372026984762365821102) (lf 141303083515978) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3441023) (lf 1071950180809293866) (lf 3441023) (lf 3441023)))) (node (node (node (lf 5033287691) (lf 7896026197850478526480) (lf 5033287691) (lf 5033287691)) (node (lf 11879702697) (lf 8043564134837543878696) (lf 11879702697) (lf 11879702697)) (node (lf 135804116164807) (lf 1157506477490077708) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180221) (lf 9076437672385918910476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46731190509573) (lf 7895990173451506008088) (lf 46731190509573) (lf 46731190509573)) (node (lf 67624059232283) (lf 7896044227642150830124) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369885) (lf 90170020077590) (lf 8389369885) (lf 8389369885)) (node (lf 3195163) (lf 6272568606372032331796) (lf 3195163) (lf 3195163))) (node (node (lf 85837127663781805736280076) (lf 9297933718055750565916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 696397) (lf 9372062977818008420398) (lf 696397) (lf 696397)) (node (lf 15503777959) (lf 1157533967026012198) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 1098987170796453910) (lf 3391829) (lf 3391829))) (node (node (lf 1342104577746755594) (lf 7379472335485979164702) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 122609439694991) (lf 9298113886230101524552) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664330421) (lf 1126015366369067090) (lf 139104664330421) (lf 139104664330421)) (node (lf 8043465042451602014224) (lf 129756466282578) (lf 8043465042451602014224) (lf 8043465042451602014224)))) (node (node (node (lf 112161729937549) (lf 7896161305839299887120) (lf 112161729937549) (lf 112161729937549)) (node (lf 1387141674337476628) (lf 7527172394363048755240) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 8120901717) (lf 1071945231396356108) (lf 8120901717) (lf 8120901717)) (node (lf 1153061709118619886) (lf 1098971776962347020) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 47830836387863) (lf 7896107267041817853976) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 9371873825534146887724) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 1125988427595989014) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 11007066132) (lf 3326247) (lf 3326247))) (node (node (lf 87971601760398) (lf 8043591149838238384156) (lf 87971601760398) (lf 87971601760398)) (node (lf 1646665) (lf 9371846808334429126708) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 909820594022334506) (lf 139104396091565) (lf 139104396091565)) (node (lf 3285391) (lf 135250937036826) (lf 3285391) (lf 3285391))) (node (node (lf 103915460059301) (lf 7600878300367170224158) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965201) (lf 8855401038958056620110) (lf 7583965201) (lf 7583965201)) (node (lf 136905775440055) (lf 137454792163361) (lf 136905775440055) (lf 136905775440055)) (node (lf 6346391609265000529936) (lf 1126035157779693686) (lf 6346391609265000529936) (lf 6346391609265000529936))))) (node (node (node (node (lf 1237135) (lf 8043537100045640073232) (lf 134156257673258) (lf 1237135)) (node (lf 61026049810447) (lf 7896134291938117009438) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 9372081028500401651824) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 81372987424776) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 44531361898509) (lf 7526983234382605828120) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639127) (lf 9371900844932887904296) (lf 12416639127) (lf 12416639127)) (node (lf 67626341195803) (lf 17248141326) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326211) (lf 90169483149326) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252200188107194376) (lf 6715326497336932417564) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341855) (lf 7822257252446690033710) (lf 8523341855) (lf 8523341855)) (node (lf 761889) (lf 16375881754) (lf 761889) (lf 761889)) (node (lf 3375425) (lf 130851816718356) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 7822320292945868685340) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436448781) (lf 8043744286519220420662) (lf 5436448781) (lf 5436448781)) (node (lf 140203907735759) (lf 1071965573770756166) (lf 140203907735759) (lf 140203907735759)) (node (lf 3309947) (lf 1126035154961088538) (lf 3309947) (lf 3309947)))) (node (node (node (lf 13490135177) (lf 7822203192758487072784) (lf 16510779510) (lf 13490135177)) (node (lf 1450033) (lf 7379472340983537303592) (lf 1450033) (lf 1450033)) (node (lf 65426781003847) (lf 891801246032773128) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372081034554964132026) (lf 1098969577670623240) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7674638256168252833928) (lf 9371702677753190219800) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 7600869300864496861228) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051474) (lf 765700457271476244) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178773) (lf 8781397854696597929998) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 7600815248872875294748) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515681) (lf 8043708253324154880046) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 15839035425) (lf 2105561) (lf 2105561)) (node (lf 3342667) (lf 1071946881334886422) (lf 3342667) (lf 3342667))) (node (node (lf 101716168335525) (lf 9371909845535072895004) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435743043599) (lf 8855419042361449857082) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323012656) (lf 141303620386890) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 5756068777307456864272) (lf 909835987386449990) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 1155085) (lf 8043618164838932889616) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 7600869298665473605672) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 90170759151628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 82472767504396) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 83418980840616371454885892) (lf 7822230218754297856024) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16845873339) (lf 7822320301741961707564) (lf 16845873339) (lf 16845873339)) (node (lf 14832853149) (lf 891795194289332246) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 82473304375316) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489035404) (lf 7379481341585722294300) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 7822239241346715402292) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 11141390374) (lf 15906726091) (lf 15906726091)) (node (lf 3424599) (lf 137449020801046) (lf 3424599) (lf 3424599))) (node (node (lf 1053944579064430763) (lf 7379481342685233922078) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8191291231262545068174) (lf 9371909869724328706120) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554908508340) (lf 15973228654) (lf 138554908508340) (lf 138554908508340)) (node (lf 6198808649475800924176) (lf 15973253230) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 25840603766799) (lf 9372026932528314974224) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443187381) (lf 8855337967672552390696) (lf 16443187381) (lf 16443187381)) (node (lf 8120901657) (lf 1157506477624295438) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 1098989369148653580) (lf 2105473) (lf 2105473))) (node (node (lf 47832446984211) (lf 7600977376260437671960) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091067) (lf 9298122878036193493036) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 91270269943834) (lf 8523603999) (lf 8523603999)) (node (lf 3195179) (lf 1125990076729212948) (lf 3195179) (lf 3195179))) (node (node (lf 999887088878010510) (lf 7896026204447548293148) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 114362699792520) (lf 9371864822732938641460) (lf 114362699792520) (lf 114362699792520)) (node (lf 1135039063399415980) (lf 11409825834) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3457393) (lf 134151558971418) (lf 3457393) (lf 3457393))) (node (node (lf 130303739125901) (lf 9297978755151535980574) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948557) (lf 8855419053356566134862) (lf 16174948557) (lf 16174948557)) (node (lf 135805189939383) (lf 1157560360137310318) (lf 135805189939383) (lf 135805189939383)) (node (lf 7379409277394614468624) (lf 108862791794726) (lf 7379409277394614468624) (lf 7379409277394614468624)))))) (node (node (node (node (node (lf 155653) (lf 8043492064049366286352) (lf 130853024677926) (lf 155653)) (node (lf 130304812884133) (lf 8043618172535514284062) (lf 130304812884133) (lf 130304812884133)) (node (lf 50033618231379) (lf 9298122900026426048596) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050110474928310) (lf 137455329353850) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 9961593097067841052682) (lf 6862891440528599253016) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16443154597) (lf 7896125290236420390952) (lf 16443154597) (lf 16443154597)) (node (lf 16711885013) (lf 90170759168014) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 81373390077966) (lf 2105599) (lf 2105599))) (node (node (lf 10671562903) (lf 7896134288639582126104) (lf 10671562903) (lf 10671562903)) (node (lf 16980091053) (lf 7527082325669036064814) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 141300532297754) (lf 14967038159) (lf 14967038159)) (node (lf 3440941) (lf 93468420816916) (lf 3440941) (lf 3440941))) (node (node (lf 270353) (lf 7527109337371195686940) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 9371927873127721943092) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574799) (lf 141303620124714) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309943) (lf 1125993373518610458) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1630375) (lf 6862963493724590800912) (lf 15839313990) (lf 1630375)) (node (lf 131403519221927) (lf 8043735266125826129950) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704738771155) (lf 137449759055994) (lf 134704738771155) (lf 134704738771155)) (node (lf 1702429936633724986) (lf 747687707224096776) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 82208726765350394861289480) (lf 8855148807692109463576) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1107986675685179542) (lf 9372026945722454507560) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 104576584825608357357961242) (lf 134151224279054) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 891802895702867982) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576584) (lf 7822131141761518780444) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466993) (lf 7527172397661583638574) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 91270471270433) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 765694402843852822) (lf 3522881) (lf 3522881))) (node (node (lf 100617059377319) (lf 7896125283639350624284) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849485) (lf 7822338323837052616762) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773452495) (lf 945866983227408458) (lf 140203773452495) (lf 140203773452495)) (node (lf 3441021) (lf 134151560003622) (lf 3441021) (lf 3441021)))) (node (node (node (lf 900812294652559497) (lf 7822230214356251344912) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288703017) (lf 9371720700947792756776) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215052822) (lf 141303082975240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711438235534573628) (lf 16375676936) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 5570224147) (lf 7822194189957278826520) (lf 5570224147) (lf 5570224147)) (node (lf 12416622761) (lf 7379517379178834346028) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 10805739540) (lf 8389369947) (lf 8389369947)) (node (lf 3293463) (lf 1098993767329447950) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 1153024871049330848) (lf 9371900848231422787630) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1925351) (lf 16375906465) (lf 1925351) (lf 1925351)) (node (lf 3490127) (lf 1062940781591183382) (lf 3490127) (lf 3490127))) (node (node (lf 828759099802173604) (lf 9372026939125384740892) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912858300615) (lf 9372026955618059157562) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731837136) (lf 17248698450) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 6641512492847125954576) (lf 1107994370991112262) (lf 6641512492847125954576) (lf 6641512492847125954576)))) (node (node (node (lf 42334217805837) (lf 9371846788543219826704) (lf 42334217805837) (lf 42334217805837)) (node (lf 8855234388183685070992) (lf 7527091329569755938856) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 909815644810723340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634616894) (lf 945832893064888332) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 116558702772373) (lf 7896026202248525037592) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094124061) (lf 7896125292435443646508) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1157540563022135318) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 129752304402452) (lf 3408159) (lf 3408159))) (node (node (lf 34636696870935) (lf 8855220867485170778140) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 7822257255745224917044) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 1157555957258895398) (lf 16846250187) (lf 16846250187)) (node (lf 3440993) (lf 108862657576986) (lf 3440993) (lf 3440993))) (node (node (lf 11068316686594672508940) (lf 9371729702649489375262) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436465229) (lf 8043735291414593568844) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 16778535034) (lf 66528440148023) (lf 66528440148023)) (node (lf 7379400270195359711248) (lf 16376496292) (lf 7379400270195359711248) (lf 7379400270195359711248))))) (node (node (node (node (lf 1409392645) (lf 6420223621556246741008) (lf 1098987172138631210) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 9371783745845017919518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1522266157712302098) (lf 9150566962934502342742) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 136905775554777) (lf 738667313829609480) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892722831) (lf 8043483061248158040088) (lf 13892722831) (lf 13892722831)) (node (lf 134702322458773) (lf 8043708250025619996712) (lf 134702322458773) (lf 134702322458773)) (node (lf 9150562459341049888920) (lf 765700456868823054) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3162371) (lf 6124994650483552600078) (lf 3162371) (lf 3162371))) (node (node (lf 14429659287) (lf 9371909843336049639448) (lf 14429659287) (lf 14429659287)) (node (lf 4228341791) (lf 7379517380278345973806) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 141301337702426) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 1098987170662236180) (lf 3391797) (lf 3391797))) (node (node (lf 1319057) (lf 8043618171436002656284) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 7896107283534492270646) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648379043718479918) (lf 1157536168196784198) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3449251) (lf 134153975185434) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666230281) (lf 7822194185559232315408) (lf 15839346762) (lf 22541666230281)) (node (lf 131403384971407) (lf 9150566932148176764958) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771093) (lf 1157503178686709768) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067032763) (lf 11006967816) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 79724190736521) (lf 6420223625954293252120) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 7527055302971760164908) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 725162013311025172) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260687) (lf 129753379094542) (lf 3260687) (lf 3260687))) (node (node (lf 32437539397651) (lf 9150296715071022415900) (lf 32437539397651) (lf 32437539397651)) (node (lf 1056817) (lf 9371846805035894243374) (lf 1056817) (lf 1056817)) (node (lf 2105567) (lf 108862658322502) (lf 2105567) (lf 2105567)) (node (lf 3227975) (lf 747687708163620886) (lf 3227975) (lf 3227975))) (node (node (lf 127005875364007) (lf 8043708243428550230044) (lf 127005875364007) (lf 127005875364007)) (node (lf 990906280989769868) (lf 8043708259921224646714) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9372026984762366017742) (lf 17248632906) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3359103) (lf 909820594223661098) (lf 3359103) (lf 3359103)))) (node (node (node (lf 5033271307) (lf 7379517363785671557136) (lf 5033271307) (lf 5033271307)) (node (lf 7583703081) (lf 7527055300772736909352) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631495) (lf 725157614727577612) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067245805) (lf 6272532573176966791180) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004497941) (lf 7527055291976643887128) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 7527109346167288709164) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 1125988427461771284) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 1126034056791670798) (lf 3473689) (lf 3473689))) (node (node (lf 33537051025421) (lf 7822194192156302082076) (lf 33537051025421) (lf 33537051025421)) (node (lf 696393) (lf 9298140893534214635566) (lf 696393) (lf 696393)) (node (lf 16040911015) (lf 1157518573862993958) (lf 16040911015) (lf 16040911015)) (node (lf 3277139) (lf 8781415873493153955862) (lf 3277139) (lf 3277139))) (node (node (lf 32438747504683) (lf 7895963155152276619294) (lf 32438747504683) (lf 32438747504683)) (node (lf 122609439695047) (lf 9371873840927309676616) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104933028053) (lf 141303620452434) (lf 139104933028053) (lf 139104933028053)) (node (lf 7600743184681767469072) (lf 129755929411658) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 112711552966797) (lf 7822347307946563190800) (lf 112711552966797) (lf 112711552966797)) (node (lf 1523892) (lf 7527109343968265453608) (lf 1523892) (lf 1523892)) (node (lf 8120901719) (lf 17248124940) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889951) (lf 11007000588) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 17044108140563) (lf 7527172385566955733016) (lf 17044108140563) (lf 17044108140563)) (node (lf 8389107765) (lf 7822347323339725979692) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 141303083089942) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 1125981278890573844) (lf 3227943) (lf 3227943))) (node (node (lf 52231030431771) (lf 7379508363183486566428) (lf 52231030431771) (lf 52231030431771)) (node (lf 127008023109831) (lf 7600959377255090946100) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127639757) (lf 1157562554328760358) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539297) (lf 15839035418) (lf 3539297) (lf 3539297))) (node (node (lf 97318390292645) (lf 6863008537417445982238) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448785) (lf 8043735292514105196622) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672215) (lf 17248977132) (lf 140204444672215) (lf 140204444672215)) (node (lf 8043483056850111528976) (lf 1126030759733182574) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 1237129) (lf 7600815242275805528080) (lf 16375955498) (lf 1237129)) (node (lf 26941189349391) (lf 7600977379558972555294) (lf 26941189349391) (lf 26941189349391)) (node (lf 14363033811) (lf 9298239996915272777818) (lf 14363033811) (lf 14363033811)) (node (lf 1153058410315055288) (lf 78074452492296) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187857) (lf 6641539518842936737816) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570728470) (lf 7896161319033439420456) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 67626206978075) (lf 909815644944941070) (lf 67626206978075) (lf 67626206978075)) (node (lf 3260675) (lf 7748308128972945932302) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 6346391615862070296604) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 778273) (lf 17248911386) (lf 778273) (lf 778273)) (node (lf 3424567) (lf 8781596016378737475604) (lf 3424567) (lf 3424567))) (node (node (lf 12080971941) (lf 9371783744745506291740) (lf 12080971941) (lf 12080971941)) (node (lf 128657491869899) (lf 7896134305132256542774) (lf 128657491869899) (lf 128657491869899)) (node (lf 140203907735783) (lf 17248600134) (lf 140203907735783) (lf 140203907735783)) (node (lf 3187075) (lf 134156391399450) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10268844169) (lf 7379481334988652527632) (lf 1099009165055869010) (lf 10268844169)) (node (lf 1071953480082866318) (lf 9372080983420424912926) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098999269653364884) (lf 90170759118856) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144052860663447770) (lf 1107975677414391816) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 7674566190327676371080) (lf 7600815246673852039192) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 6862999537914772619308) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 141298251235348) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457297) (lf 7305658328797149446158) (lf 3457297) (lf 3457297))) (node (node (lf 50029859659795) (lf 6862945485923151052828) (lf 50029859659795) (lf 50029859659795)) (node (lf 1548449) (lf 9371864819434403758126) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 1343521) (lf 2105565) (lf 2105565)) (node (lf 3195211) (lf 945846091768283158) (lf 3195211) (lf 3195211))) (node (node (lf 10920724719606218145800) (lf 8043735265026314502172) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1062970472298815628) (lf 8043744288718243676218) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9372026984762097385646) (lf 1071967772794011722) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3473791) (lf 134151828439082) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2885902347) (lf 9371765723749927010320) (lf 2885902347) (lf 2885902347)) (node (lf 11879702673) (lf 9371729708147047514152) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 1157507577001721868) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 738671712144621580) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 46732801187861) (lf 9371729699350954491928) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450011) (lf 8043618180232095678508) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853205) (lf 90170759233558) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7305586274501646270484) (lf 3244315) (lf 3244315))) (node (node (lf 85837127663781805736230924) (lf 9371720694350722990108) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 630789) (lf 9372080992216517935150) (lf 630789) (lf 630789)) (node (lf 1108016365720617126) (lf 909818394999078950) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 8781596017478249103382) (lf 3424597) (lf 3424597))) (node (node (lf 1342104577880973322) (lf 7527046288075924013086) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 131405532717199) (lf 9371900862525073948744) (lf 131405532717199) (lf 131405532717199)) (node (lf 138555110105300) (lf 1157562557281550418) (lf 138555110105300) (lf 138555110105300)) (node (lf 9297843639466133225488) (lf 1071972171041849426) (lf 9297843639466133225488) (lf 9297843639466133225488)))) (node (node (node (lf 112161730035853) (lf 9298113855443775946768) (lf 112161730035853) (lf 112161730035853)) (node (lf 1387141674337476628) (lf 7600959370658021179432) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 5973385241) (lf 141303619878924) (lf 5973385241) (lf 5973385241)) (node (lf 1153061709118619870) (lf 108861046964236) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 47832447000599) (lf 8855337958876459368472) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 7896161321232462676012) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 1157562553255018518) (lf 8523604055) (lf 8523604055)) (node (lf 3408169) (lf 1071946881200668692) (lf 3408169) (lf 3408169))) (node (node (lf 999887088878010510) (lf 6863008536317934354460) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4899528713) (lf 7600977391653600460852) (lf 4899528713) (lf 4899528713)) (node (lf 132507057627309) (lf 945849391041364010) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342703) (lf 137449960325146) (lf 3342703) (lf 3342703))) (node (node (lf 95119232770189) (lf 7822239229252087496734) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 9150548944137946316878) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 137454792482938) (lf 136905775308983) (lf 136905775308983)) (node (lf 6420178585559972954128) (lf 7748398214159633039398) (lf 6420178585559972954128) (lf 6420178585559972954128))))) (node (node (node (node (lf 1368207) (lf 9297915697060171284496) (lf 1108015262114693162) (lf 1368207)) (node (lf 61026049777679) (lf 8043708244528061857822) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972369429) (lf 88520216551438) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827377979451) (lf 738672811387830280) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 26939175854089) (lf 7600770210677578252312) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577405111) (lf 8855401018067335692328) (lf 16577405111) (lf 16577405111)) (node (lf 67626072694859) (lf 129751901806606) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 765690004797341710) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 6862900449926877265948) (lf 84122774184073) (lf 84122774184073)) (node (lf 516153) (lf 8043618181331607306286) (lf 516153) (lf 516153)) (node (lf 729169) (lf 17248976922) (lf 729169) (lf 729169)) (node (lf 3408193) (lf 16375775252) (lf 3408193) (lf 3408193))) (node (node (lf 1324087980348211239) (lf 7896107269240841109532) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12249052440094493458444) (lf 9371909859828724056118) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203907735727) (lf 1157555959406379078) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342715) (lf 765703207124287526) (lf 3342715) (lf 3342715)))) (node (node (node (lf 13490266249) (lf 8043564121643404345360) (lf 16779214970) (lf 13490266249)) (node (lf 3288719405) (lf 7527046293573482151976) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 909815644542287880) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135045110511911098) (lf 9224119709167897591816) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1543675923) (lf 6420241640352802766872) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051466) (lf 1157518572655034388) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3277077) (lf 93468018163726) (lf 3277077) (lf 3277077))) (node (node (lf 85231410240267290920763402) (lf 7822176177757792567324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2105529) (lf 9150512897748741242926) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 15839035553) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 134151425671190) (lf 3391821) (lf 3391821))) (node (node (lf 92919941079177) (lf 8855419025868775440412) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556239) (lf 9150566947541339553850) (lf 61028197556239) (lf 61028197556239)) (node (lf 1657395039200477232) (lf 1107996569813041226) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 5829855753602429288464) (lf 945864784405479494) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 15944059559941) (lf 7527172381168909221904) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686381) (lf 7822230227550390878248) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 141298251169804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 8781325796003048243212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99516339658901) (lf 7379517368183718068248) (lf 99516339658901) (lf 99516339658901)) (node (lf 16845856939) (lf 7896107278036934131756) (lf 16845856939) (lf 16845856939)) (node (lf 14832804045) (lf 891801246972297238) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 8781325800401094754324) (lf 3440925) (lf 3440925))) (node (node (lf 990895282853224596) (lf 7527055294175667142684) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 47834058006599) (lf 9371765743541136310324) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 17248337958) (lf 15906726059) (lf 15906726059)) (node (lf 3391835) (lf 134156257509398) (lf 3391835) (lf 3391835))) (node (node (lf 128654538801323) (lf 7600842271570151194654) (lf 128654538801323) (lf 128654538801323)) (node (lf 8781587041621250719886) (lf 9371927884122838220872) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135043461982617780) (lf 17248927854) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 6346382602065745772560) (lf 1999012) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 43432789811215) (lf 9372080975723843518480) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058213) (lf 9298059825442386935848) (lf 12685058213) (lf 12685058213)) (node (lf 14564384981) (lf 725162012908371982) (lf 14564384981) (lf 14564384981)) (node (lf 1056895) (lf 16375709708) (lf 1056895) (lf 1056895))) (node (node (lf 47832447049751) (lf 7896125281440327368728) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 9371909854331165917228) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 141298384551962) (lf 14967070935) (lf 14967070935)) (node (lf 3244331) (lf 7748380189865518874644) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 8043600157037493141532) (lf 1318945) (lf 1318945)) (node (lf 118760746303624) (lf 7822347327737772490804) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080994218401956012) (lf 17248370730) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3482023) (lf 1125991174495322138) (lf 3482023) (lf 3482023))) (node (node (lf 97318390243469) (lf 7527109338470707314718) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 9150566958536455831630) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371723990) (lf 1126030759531855982) (lf 1144050661371723990) (lf 1144050661371723990)) (node (lf 7526983229984559317008) (lf 111061815083046) (lf 7526983229984559317008) (lf 7526983229984559317008)))))) (node (node (node (node (node (lf 141838208024580) (lf 9150296708473952649232) (lf 16375922726) (lf 141838208024580)) (node (lf 130303739076749) (lf 8855274911780210950174) (lf 130303739076749) (lf 130303739076749)) (node (lf 1522266157846528083) (lf 9371909876321398472788) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13872528070710259286072) (lf 137455329091706) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9961593105863934074890) (lf 7379400274593406222360) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16443154581) (lf 8043699242826365239336) (lf 16443154581) (lf 16443154581)) (node (lf 14564368537) (lf 141298251186190) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 8781316789903305113614) (lf 2105597) (lf 2105597))) (node (node (lf 100615985504407) (lf 7896161310237346398232) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 7822230230848925761582) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 111061479538714) (lf 17114587351) (lf 17114587351)) (node (lf 3457325) (lf 1098971777499217940) (lf 3457325) (lf 3457325))) (node (node (lf 1319071) (lf 7600896313666168111132) (lf 1319071) (lf 1319071)) (node (lf 1486230763086635018) (lf 9372026952319524274228) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826572574767) (lf 1157560355573907498) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375481) (lf 13288128538) (lf 3375481) (lf 3375481)))) (node (node (node (lf 891803995751956616) (lf 7379472327789397770256) (lf 130855172161606) (lf 891803995751956616)) (node (lf 131403519221903) (lf 8043744273325080887326) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307530389) (lf 725156514947497992) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204713140459) (lf 891802895300214792) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 82209907429036952849072140) (lf 9150296712871999160344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 6641611587432091074604) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 141303619895310) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 909817294212382734) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161560200) (lf 7895918118056491204636) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 466977) (lf 7600959373956556062766) (lf 466977) (lf 466977)) (node (lf 1827037) (lf 91270472278054) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 10066542614) (lf 3547567) (lf 3547567))) (node (node (lf 127005338443943) (lf 8043699236229295472668) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886871693) (lf 8043699252721969889338) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 945866981079924810) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473789) (lf 1107976778805067814) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1006739467) (lf 7896017190651223769104) (lf 1006739467) (lf 1006739467)) (node (lf 3288702993) (lf 6641611585233067819048) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748167) (lf 1071945231127920648) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227422780) (lf 1099009160089813000) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5570256915) (lf 7895981166252251250712) (lf 5570256915) (lf 5570256915)) (node (lf 12416622745) (lf 7527091331768779194412) (lf 12416622745) (lf 12416622745)) (node (lf 6241869853) (lf 17248190484) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 15838855182) (lf 3375385) (lf 3375385))) (node (node (lf 15944730714125) (lf 6862963500321660567580) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884297) (lf 8855401021365870575662) (lf 5704884297) (lf 5704884297)) (node (lf 1917158) (lf 137449960644730) (lf 1917158) (lf 1917158)) (node (lf 3539279) (lf 8781397859094644441110) (lf 3539279) (lf 3539279))) (node (node (lf 828759099802173576) (lf 9372080982320913285148) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 131405666967755) (lf 7822338331533634011208) (lf 131405666967755) (lf 131405666967755)) (node (lf 9445818464107209818288) (lf 141303083581522) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 6715299469142098378768) (lf 1126008769500627014) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 95118293082253) (lf 7600977371862391160848) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550856885) (lf 7822239234749645635624) (lf 12550856885) (lf 12550856885)) (node (lf 1777753) (lf 945844441829752844) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186097745982) (lf 9395453964) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 116560313385109) (lf 9297978751853001097240) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107771) (lf 8043699245025388494892) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 10805755926) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 1071938082556821524) (lf 3490079) (lf 3490079))) (node (node (lf 52228882915351) (lf 9297942725255005323292) (lf 52228882915351) (lf 52228882915351)) (node (lf 127007486189767) (lf 8043618184630142189620) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250155) (lf 134151558971425) (lf 16846250155) (lf 16846250155)) (node (lf 3473761) (lf 111061680865306) (lf 3473761) (lf 3473761))) (node (node (lf 1351112876781576234) (lf 6862999530218191224862) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 5436465225) (lf 9371900864724097204300) (lf 5436465225) (lf 5436465225)) (node (lf 69826975031351) (lf 17249026170) (lf 69826975031351) (lf 69826975031351)) (node (lf 7600761199080276983824) (lf 135255769251958) (lf 7600761199080276983824) (lf 7600761199080276983824))))) (node (node (node (node (lf 106501) (lf 6641584550441164013584) (lf 111062083518506) (lf 106501)) (node (lf 8707709976289488486540) (lf 7600959365160463040542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1522266157846519826) (lf 9298140915524447191126) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1153058410315284696) (lf 76974940848136) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 113811198713999) (lf 6198817661073102192664) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 8855364989270316662824) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1157518572252381198) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 6272568603073497448462) (lf 3195139) (lf 3195139))) (node (node (lf 118209782161559) (lf 9372026936926361485336) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 7527091332868290822190) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 1318938) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424565) (lf 9224263830953043476500) (lf 3424565) (lf 3424565))) (node (node (lf 99517413531813) (lf 8855274910680699322396) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053962173398221003) (lf 9371846809433940754486) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1648386740299874350) (lf 945864784204152902) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3473785) (lf 134154512121882) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40133852274697) (lf 7895981161854204739600) (lf 16376217674) (lf 40133852274697)) (node (lf 131403384938639) (lf 9298140884738121613342) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854716114) (lf 725160912994074632) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578791643) (lf 129753379045384) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 97316511015053) (lf 6715371531134182948888) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639543) (lf 7600842279266732589100) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066955) (lf 88520618360852) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 134151425605646) (lf 3293455) (lf 3293455))) (node (node (lf 50029725442067) (lf 9297870667660967264284) (lf 50029725442067) (lf 50029725442067)) (node (lf 96718788214909369626001440) (lf 7600977388355065577518) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826977) (lf 111061680865313) (lf 1826977) (lf 1826977)) (node (lf 3260743) (lf 765702106673135638) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981531660455) (lf 9298086840443081441308) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1062963875027697804) (lf 9298086856935755857978) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9372026984762366017710) (lf 129755928674337) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3383707) (lf 945849391242690602) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812062219) (lf 7527091316375616405520) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 7600842277067709333544) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068499) (lf 1157503178955145228) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067245757) (lf 8781289767206029213708) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 46731190542357) (lf 7600842268271616311320) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 7600896322462261133356) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 88520752578582) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 738672812193136660) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069837) (lf 7895981168451274506268) (lf 51129237069837) (lf 51129237069837)) (node (lf 5704851461) (lf 9371927869829187059758) (lf 5704851461) (lf 5704851461)) (node (lf 16577781959) (lf 891803990382395425) (lf 16577781959) (lf 16577781959)) (node (lf 3293523) (lf 1098971777633435670) (lf 3293523) (lf 3293523))) (node (node (lf 1342104577880981547) (lf 8043537107742221467678) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131405532717255) (lf 7896161336625625464904) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028021) (lf 1108000967859552338) (lf 139104933028021) (lf 139104933028021)) (node (lf 7822104113566684741648) (lf 1126010968523882570) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 94568470151309) (lf 7896134284241535614992) (lf 94568470151309) (lf 94568470151309)) (node (lf 1523894) (lf 7600896320263237877800) (lf 1523894) (lf 1523894)) (node (lf 5973401625) (lf 129751767588876) (lf 5973401625) (lf 5973401625)) (node (lf 140204578824415) (lf 134151425589260) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 30238247673875) (lf 7600959361861928157208) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009373) (lf 7896134299634698403884) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 141303619960854) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 747687708029403156) (lf 3260711) (lf 3260711))) (node (node (lf 86441664234464075638292494) (lf 7527082315773431414812) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 15503909063) (lf 7822320306140008218676) (lf 15503909063) (lf 15503909063)) (node (lf 130307900154029) (lf 891806195512819754) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211631) (lf 130852890460186) (lf 3211631) (lf 3211631))) (node (node (lf 97318390292621) (lf 7379517371482252951582) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965257) (lf 9371900865823608832078) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 135255769227382) (lf 140204444672183) (lf 140204444672183)) (node (lf 9371648630159615164432) (lf 135256306122870) (lf 9371648630159615164432) (lf 9371648630159615164432))))) (node (node (node (node (lf 1368201) (lf 7822176171160722800656) (lf 135251339690026) (lf 1368201)) (node (lf 25841409253391) (lf 8043699237328807100446) (lf 25841409253391) (lf 25841409253391)) (node (lf 14631469267) (lf 9372026973210245202010) (lf 14631469267) (lf 14631469267)) (node (lf 1153058410180837560) (lf 738671711876186120) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9346855575561) (lf 6862900447727854010392) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 8043735271623384268840) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232909905947) (lf 945844441963970574) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 82472901722126) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107210772) (lf 6420178592157042720796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228243487) (lf 9150404811357684154414) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 130852689133594) (lf 761945) (lf 761945)) (node (lf 3506487) (lf 1098993767732101140) (lf 3506487) (lf 3506487))) (node (node (lf 12081004709) (lf 7527172387765978988572) (lf 12081004709) (lf 12081004709)) (node (lf 1679437) (lf 7896161326730020814902) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 129755660951622) (lf 132507192058063) (lf 132507192058063)) (node (lf 3219847) (lf 1108016358136594458) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11342585993) (lf 7527055287578597376016) (lf 1999084) (lf 11342585993)) (node (lf 1071953480082833550) (lf 6420241649148895789096) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098999269854716052) (lf 747686057956655112) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1144052860663447738) (lf 1125990075923906568) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 7674638256168252850316) (lf 7822176175558769311768) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 7379508371979579588652) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675210) (lf 747686058761961492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490065) (lf 7748380186566983991310) (lf 3490065) (lf 3490065))) (node (node (lf 50029859659787) (lf 7379454319987958022172) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105533) (lf 7822347324439237607470) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 1343649) (lf 1810593) (lf 1810593)) (node (lf 3244363) (lf 11007082518) (lf 3244363) (lf 3244363))) (node (node (lf 1333096279248805896) (lf 8043744272225569259548) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1695823) (lf 9298122885732774887482) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 1157555959674814538) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3506559) (lf 1107978977828323370) (lf 3506559) (lf 3506559)))) (node (node (node (lf 5033385995) (lf 7527109330774125920272) (lf 5033385995) (lf 5033385995)) (node (lf 16174686383) (lf 7379508369780556333096) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164759) (lf 88520081489932) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664527037) (lf 1098959682334261260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 83417800140907063963435012) (lf 7379508360984463310872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67623924883483) (lf 7527172396562072010796) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853197) (lf 1157516373765963798) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 7453160227091591118868) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 6715398554930970476572) (lf 121506572181645) (lf 121506572181645)) (node (lf 696325) (lf 7379517383576880857140) (lf 696325) (lf 696325)) (node (lf 16040960235) (lf 1157536166049300518) (lf 16040960235) (lf 16040960235)) (node (lf 3539285) (lf 16375791638) (lf 3539285) (lf 3539285))) (node (node (lf 102816082665643) (lf 7822194193255813709854) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532684431) (lf 8043744296414825070664) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105268) (lf 1933473) (lf 138555110105268) (lf 138555110105268)) (node (lf 9371630615761105649680) (lf 1126015366570393682) (lf 9371630615761105649680) (lf 9371630615761105649680)))) (node (node (node (lf 918828892453732493) (lf 9371900831738748370960) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622757) (lf 7822320299542938452008) (lf 12416622757) (lf 12416622757)) (node (lf 8120901705) (lf 1125988426924900364) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118554334) (lf 8781541968785162420236) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 30238650327059) (lf 9298059816646293913624) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685107373) (lf 8043735273822407524396) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 11006124058) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 134151425654804) (lf 3424553) (lf 3424553))) (node (node (lf 122056529404054) (lf 7527091322972686172188) (lf 122056529404054) (lf 122056529404054)) (node (lf 118761216090310) (lf 7822338320538517733428) (lf 118761216090310) (lf 118761216090310)) (node (lf 139104127393965) (lf 1157540564364312618) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408241) (lf 765703198936973338) (lf 3408241) (lf 3408241))) (node (node (lf 130303739125925) (lf 7896026205547059920926) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948559) (lf 9298122896727891165262) (lf 16174948559) (lf 16174948559)) (node (lf 140204310323415) (lf 141304023318650) (lf 140204310323415) (lf 140204310323415)) (node (lf 6641539514444890226704) (lf 93469628776486) (lf 6641539514444890226704) (lf 6641539514444890226704))))) (node (node (node (node (lf 1630351) (lf 9371702673355143708688) (lf 9076870034442821681194) (lf 1630351)) (node (lf 91277957943850287122137102) (lf 8855364983772758523934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995624981) (lf 88520619204628) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727731871803) (lf 82472499068936) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 44531361898505) (lf 7822131139562495524888) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282290327) (lf 9298122875837170237480) (lf 12282290327) (lf 12282290327)) (node (lf 50033349713947) (lf 141303083024398) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 134149948260366) (lf 3416479) (lf 3416479))) (node (node (lf 6789122479188201341064) (lf 7379409283991684235292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516145) (lf 8855274920576303972398) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 135250735710234) (lf 1056857) (lf 1056857)) (node (lf 3440961) (lf 135249863294996) (lf 3440961) (lf 3440961))) (node (node (lf 161631296618535) (lf 8855337961075482624028) (lf 161631296618535) (lf 161631296618535)) (node (lf 130306155323595) (lf 9372026953419035902006) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507191861423) (lf 1107994370789785670) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375485) (lf 891803996690890790) (lf 3375485) (lf 3375485)))) (node (node (node (lf 92919001391241) (lf 8855220860888101011472) (lf 137455329968250) (lf 92919001391241)) (node (lf 3288719401) (lf 7600833269868454576168) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003799) (lf 945844441561317384) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052309766652090) (lf 1098971776693911560) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1812111379) (lf 6641602569237720039448) (lf 1812111379) (lf 1812111379)) (node (lf 12416639145) (lf 8043591158634331406380) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 891801246838079508) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 8781415869095107444750) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 7895963154052764991516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1450145) (lf 9298086850338686091310) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 17248911524) (lf 2105553) (lf 2105553)) (node (lf 3457357) (lf 1107975678353915926) (lf 3457357) (lf 3457357))) (node (node (lf 97318121808009) (lf 9150566931048665137180) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197523471) (lf 9298140900131284402234) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107185) (lf 1126010968322555978) (lf 132507192107185) (lf 132507192107185)) (node (lf 6198790635077291409424) (lf 13288898630) (lf 6198790635077291409424) (lf 6198790635077291409424)))) (node (node (node (lf 24740957921293) (lf 7600959357463881646096) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 7896017203845363302440) (lf 11879653521) (lf 11879653521)) (node (lf 9076798002144061571222) (lf 747686058225090572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872510601273245884) (lf 90169348931596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 117108525703317) (lf 7527091320773662916632) (lf 117108525703317) (lf 117108525703317)) (node (lf 137451571470506) (lf 9371846803936382615596) (lf 137451571470506) (lf 137451571470506)) (node (lf 16980353237) (lf 1157533965952270358) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 1098960782382776340) (lf 3473693) (lf 3473693))) (node (node (lf 990895282853224588) (lf 7600842270470639566876) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 179225630408775) (lf 7379535397975390371892) (lf 179225630408775) (lf 179225630408775)) (node (lf 16846282987) (lf 129753513467942) (lf 16846282987) (lf 16846282987)) (node (lf 3318163) (lf 1099009161029337110) (lf 3318163) (lf 3318163))) (node (node (lf 128655344107691) (lf 7822203200455068467230) (lf 128655344107691) (lf 128655344107691)) (node (lf 8781650092566125297806) (lf 9372026963314640552008) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023543) (lf 1999009) (lf 2023543) (lf 2023543)) (node (lf 6420169578360718196752) (lf 16510124150) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 43433863553039) (lf 5829873772398985314328) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058197) (lf 9371846801737359360040) (lf 12685058197) (lf 12685058197)) (node (lf 16711885015) (lf 1157507577135939598) (lf 16711885015) (lf 16711885015)) (node (lf 1056893) (lf 1099009160358248460) (lf 1056893) (lf 1056893))) (node (node (lf 10256632915856673923090) (lf 8043699234030272217112) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12685058205) (lf 9371927868729675431980) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 93469293232154) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 1098969578475929620) (lf 3309867) (lf 3309867))) (node (node (lf 270367) (lf 9297978754052024352796) (lf 270367) (lf 270367)) (node (lf 972891882211819656) (lf 8043708256622689763380) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1135037413930401964) (lf 129753781903402) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3506545) (lf 11408850970) (lf 3506545) (lf 3506545))) (node (node (lf 130304007577765) (lf 7600896314765679738910) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948497) (lf 9298140911126400680014) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371723958) (lf 1157562559160598638) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 7600770206279531741200) (lf 8781596026274342125606) (lf 7600770206279531741200) (lf 7600770206279531741200)))))) (node (node (node (node (node (lf 1409359877) (lf 9297870661063897497616) (lf 137450094542886) (lf 1409359877)) (node (lf 130304812884109) (lf 9150422816960100646942) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470404365078758055954) (lf 9371927890719907987540) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 13872528070710259286072) (lf 1157562559697469558) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9961593105864873598986) (lf 7526974227183351070744) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101716973625493) (lf 9371864816135868874792) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885001) (lf 747686058359308302) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 1098959682468478990) (lf 2105593) (lf 2105593))) (node (node (lf 118208171548823) (lf 9371900836136794882072) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341815) (lf 8043591159733843034158) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 141300800765978) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 7748524305053594992660) (lf 3506477) (lf 3506477))) (node (node (lf 1319069) (lf 7822257242551085383708) (lf 1319069) (lf 1319069)) (node (lf 1486237360156401674) (lf 8043618185729653817398) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129856700463) (lf 1157562554597195818) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408249) (lf 134153706717210) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 7527046280379342618640) (lf 16376184902) (lf 1122313)) (node (lf 96218744414351) (lf 9298122870339612098590) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 1157502079175065608) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204713140443) (lf 909817293809729544) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82209907429036952849072136) (lf 9297870665461944008728) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 6862972516317008347180) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 1157560353694859278) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 945846091231412238) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 8043492070646436053020) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056825) (lf 7822320302841473335342) (lf 1056825) (lf 1056825)) (node (lf 1827033) (lf 91270472015910) (lf 1827033) (lf 1827033)) (node (lf 3342661) (lf 1071939182068449302) (lf 3342661) (lf 3342661))) (node (node (lf 127005875314855) (lf 9371864809538799108124) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306960629901) (lf 9371864826031473524794) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407143362735) (lf 1157540566511796298) (lf 131407143362735) (lf 131407143362735)) (node (lf 3506557) (lf 1125991177314582566) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1812045835) (lf 8043591143241168617488) (lf 1812045835) (lf 1812045835)) (node (lf 7583703085) (lf 6715398561528040243240) (lf 7583703085) (lf 7583703085)) (node (lf 135804250415315) (lf 1157560353292206088) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227422780) (lf 639588114645499916) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1220629) (lf 6715398552731947221016) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 7600878308063751618604) (lf 16711622837) (lf 16711622837)) (node (lf 6241820749) (lf 129753177817108) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 16375726094) (lf 3408153) (lf 3408153))) (node (node (lf 33537051025429) (lf 7379472334386467536924) (lf 33537051025429) (lf 33537051025429)) (node (lf 630857) (lf 9150548926545760272430) (lf 630857) (lf 630857)) (node (lf 16577847527) (lf 141304022728826) (lf 16577847527) (lf 16577847527)) (node (lf 3195219) (lf 7748398205363540017174) (lf 3195219) (lf 3195219))) (node (node (lf 828759099802157192) (lf 6715371534432717832222) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912858300559) (lf 9371864833728054919240) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731607728) (lf 1157555960211685458) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 7379382255796850196496) (lf 945866983428735050) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 112710479126669) (lf 8043699229632225706000) (lf 112710479126669) (lf 112710479126669)) (node (lf 12483739828) (lf 7896026211044618059816) (lf 12483739828) (lf 12483739828)) (node (lf 5973401685) (lf 1157540562351046668) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711701987074490430) (lf 134149814042636) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 954862087519273109) (lf 9371765728147973521432) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094074925) (lf 8855355984270085161004) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 17248206870) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 134150350913556) (lf 3522847) (lf 3522847))) (node (node (lf 34636696870927) (lf 9371729701549977747484) (lf 34636696870927) (lf 34636696870927)) (node (lf 13893181639) (lf 9371783757939645825076) (lf 13893181639) (lf 13893181639)) (node (lf 15772246187) (lf 1107976778603741222) (lf 15772246187) (lf 15772246187)) (node (lf 3490145) (lf 115459727441946) (lf 3490145) (lf 3490145))) (node (node (lf 11068316686594672508940) (lf 7600869293167915466782) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436465169) (lf 9371927886321861476428) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 130857722298401) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 7822122127965194256400) (lf 137454792507514) (lf 7822122127965194256400) (lf 7822122127965194256400))))) (node (node (node (node (lf 172037) (lf 7379454313390888255504) (lf 1098993769208496170) (lf 172037)) (node (lf 8707709976289488437388) (lf 7896107270340352737310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410953392339) (lf 9371927891819419615318) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410315284664) (lf 8781280757807751200776) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892968591) (lf 6346391613663047041048) (lf 13892968591) (lf 13892968591)) (node (lf 65424633159703) (lf 9298086847040151207976) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 891790796242821134) (lf 51133398278219) (lf 51133398278219)) (node (lf 3219847) (lf 7305586271203111387150) (lf 3219847) (lf 3219847))) (node (node (lf 118209782210711) (lf 9372080980121890029592) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 7600878309163263246382) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 2105370) (lf 778329) (lf 778329)) (node (lf 3473717) (lf 7748542319452104507412) (lf 3473717) (lf 3473717))) (node (node (lf 98967590600869) (lf 9150422815860589019164) (lf 98967590600869) (lf 98967590600869)) (node (lf 128656686547147) (lf 7822338321638029361206) (lf 128656686547147) (lf 128656686547147)) (node (lf 140203907735787) (lf 1157540566243360838) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506553) (lf 1933338) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926016521) (lf 9371720687753653223440) (lf 1126034060818202698) (lf 40134926016521)) (node (lf 792729753094504590) (lf 9371927861033094037534) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 990910679573217428) (lf 725162012505718792) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204578660539) (lf 1071946880395362312) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97316510998665) (lf 7379454317788934766616) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639465) (lf 7822203208151649861676) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356819) (lf 141297176494100) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408145) (lf 1107975677817045006) (lf 3408145) (lf 3408145))) (node (node (lf 50031738724379) (lf 9371657643955939688476) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 7822338317239982850094) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 111061681578058) (lf 1810649) (lf 1810649)) (node (lf 3293511) (lf 891802896239738902) (lf 3293511) (lf 3293511))) (node (node (lf 1384489) (lf 9371873816738053865500) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 9371873833230728282170) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855513644349823500462) (lf 129755929387082) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408255) (lf 11409850410) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2885804043) (lf 7822239221555506102288) (lf 2885804043) (lf 2885804043)) (node (lf 11879702701) (lf 7822203205952626606120) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631447) (lf 725160913262510092) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067180253) (lf 1098956383799328780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801155093) (lf 7822203197156533583896) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 7822257251347178405932) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241755165) (lf 141297310711830) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 6124994653782087483412) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280084) (lf 8043555121041219354652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 598021) (lf 9372026949020989390894) (lf 598021) (lf 598021)) (node (lf 16577781927) (lf 891803996489564198) (lf 16577781927) (lf 16577781927)) (node (lf 3342675) (lf 7453376400973216923670) (lf 3342675) (lf 3342675))) (node (node (lf 1342097980676988938) (lf 6862963501421172195358) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 131406606491851) (lf 8855392028460266979400) (lf 131406606491851) (lf 131406606491851)) (node (lf 136905641074869) (lf 1126015363751493665) (lf 136905641074869) (lf 136905641074869)) (node (lf 7895891089861657165840) (lf 14094205010) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 112160656195725) (lf 8043708236831480463376) (lf 112160656195725) (lf 112160656195725)) (node (lf 1482805) (lf 8043618178033072422952) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 129753177751564) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099734106334) (lf 7453250294686092181516) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30238650343447) (lf 7822320290746845429784) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 8043708252224643252268) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 1107974029086474262) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 891802896105521172) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614550765582) (lf 7822230220953321111580) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035945575865450695) (lf 7896107282434980642868) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104396091597) (lf 1157533967294447658) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244399) (lf 16375906330) (lf 3244399) (lf 3244399))) (node (node (lf 130304007577771) (lf 7527091324072197799966) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416017) (lf 8043744299713359953998) (lf 5436416017) (lf 5436416017)) (node (lf 136905775440087) (lf 141303754883190) (lf 136905775440087) (lf 136905775440087)) (node (lf 6198817656675055681552) (lf 137455329378426) (lf 6198817656675055681552) (lf 6198817656675055681552))))) (node (node (node (node (lf 1630345) (lf 7895963147455695224848) (lf 1071986465095663658) (lf 1630345)) (node (lf 61026049810471) (lf 7822347315643144585246) (lf 61026049810471) (lf 61026049810471)) (node (lf 14631485651) (lf 9372063014101892137072) (lf 14631485651) (lf 14631485651)) (node (lf 2056315) (lf 7305577260705321746440) (lf 2056315) (lf 2056315))) (node (node (lf 26939175854093) (lf 7379409281792660979736) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639143) (lf 9298113868637915480104) (lf 12416639143) (lf 12416639143)) (node (lf 52232909840411) (lf 10805690382) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 8781325797102559870990) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107210760) (lf 6641539521041959993372) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341871) (lf 9371765740242601426990) (lf 8523341871) (lf 8523341871)) (node (lf 761937) (lf 141303216979994) (lf 761937) (lf 761937)) (node (lf 3350935) (lf 15838904340) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 7600959364060951412764) (lf 1368103) (lf 1368103)) (node (lf 5167996941) (lf 9371900852629469298742) (lf 5167996941) (lf 5167996941)) (node (lf 132507192058031) (lf 141303083483206) (lf 132507192058031) (lf 132507192058031)) (node (lf 3244411) (lf 135256305745946) (lf 3244411) (lf 3244411)))) (node (node (node (lf 11342651529) (lf 7600842263873569800208) (lf 16376512622) (lf 11342651529)) (node (lf 1071952929991475342) (lf 6862963506918730334248) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 765700456466169864) (lf 1761367) (lf 1761367)) (node (lf 1144052860663316666) (lf 8781397851398063046664) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7674638256168252850312) (lf 7895963151853741735960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 7527082324569524437036) (lf 8120639529) (lf 8120639529)) (node (lf 999920078253867210) (lf 1157516373631746068) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522833) (lf 91268994875406) (lf 3522833) (lf 3522833))) (node (node (lf 50031738740763) (lf 7527028272577902870556) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 7896134300734210031662) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 2105508) (lf 1777873) (lf 1777873)) (node (lf 3293515) (lf 129753379160086) (lf 3293515) (lf 3293515))) (node (node (lf 97318121824421) (lf 9298122869240100470812) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028197556295) (lf 9371909862027747311674) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 134153975898186) (lf 1974385) (lf 1974385)) (node (lf 3539327) (lf 1125993376337838122) (lf 3539327) (lf 3539327)))) (node (node (node (lf 5033517067) (lf 7600896307069098344464) (lf 5033517067) (lf 5033517067)) (node (lf 11879686313) (lf 7527082322370501181480) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 141296639623180) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 738672811656265740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 83418980840614172431630340) (lf 7527082313574408159256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107371) (lf 7600959372857044434988) (lf 12685107371) (lf 12685107371)) (node (lf 16980353243) (lf 765700457405693974) (lf 16980353243) (lf 16980353243)) (node (lf 3293467) (lf 7748308132271480815636) (lf 3293467) (lf 3293467))) (node (node (lf 846764701413179532) (lf 6862972507520915324956) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459212463857270788) (lf 7527091336166825705524) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16846266603) (lf 1157540564095877158) (lf 16846266603) (lf 16846266603)) (node (lf 3359063) (lf 135249997512726) (lf 3359063) (lf 3359063))) (node (node (lf 129205167055019) (lf 8043555122140730982430) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 9298122893429356281928) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136355885252788) (lf 2105580) (lf 136355885252788) (lf 136355885252788)) (node (lf 5829873768000938803216) (lf 1933476) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 1171471) (lf 9298122862643030704144) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 7896107275837910876200) (lf 12416622741) (lf 12416622741)) (node (lf 5973286937) (lf 725160913396727822) (lf 5973286937) (lf 5973286937)) (node (lf 1153061708850118878) (lf 1062960572129689612) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 47830836371475) (lf 9371846792941266337816) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685107357) (lf 9371900847131911159852) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 11007172634) (lf 8523604047) (lf 8523604047)) (node (lf 3457321) (lf 1107975678219698196) (lf 3457321) (lf 3457321))) (node (node (lf 122056529404046) (lf 7822239228152575868956) (lf 122056529404046) (lf 122056529404046)) (node (lf 972891882211819656) (lf 8043699249423435006004) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1135039063399416012) (lf 11408850977) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3441009) (lf 11140382746) (lf 3441009) (lf 3441009))) (node (node (lf 103915460059277) (lf 8043600158137004769310) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448465) (lf 9371909873022863589454) (lf 14027448465) (lf 14027448465)) (node (lf 140204310323383) (lf 141303620681838) (lf 140204310323383) (lf 140204310323383)) (node (lf 6862900443329807499280) (lf 9224137740059081523238) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 1368215) (lf 6420241635954756255760) (lf 9224443987032766529578) (lf 1368215)) (node (lf 97318524510351) (lf 9371873817837565493278) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704933397) (lf 91270270689318) (lf 5704933397) (lf 5704933397)) (node (lf 69827243499579) (lf 90169080496136) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 44531361882121) (lf 7895918115857467949080) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388711) (lf 9371927866530652176424) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694811) (lf 1071945231530573838) (lf 67626072694811) (lf 67626072694811)) (node (lf 3449251) (lf 1107963581577773070) (lf 3449251) (lf 3449251))) (node (node (lf 7969714099905612644488) (lf 7526983236581629083676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516129) (lf 9297996778346138517550) (lf 516129) (lf 516129)) (node (lf 729121) (lf 137449758998554) (lf 729121) (lf 729121)) (node (lf 3473729) (lf 134156257493012) (lf 3473729) (lf 3473729))) (node (node (lf 161631833489447) (lf 9298059818845317169180) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912724082829) (lf 9372062982216054931510) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 1126008769299300422) (lf 140203773485263) (lf 140203773485263)) (node (lf 3391869) (lf 945847192219435046) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110511187435657) (lf 7379508356586416799760) (lf 1126034063234121838) (lf 110511187435657)) (node (lf 3288719377) (lf 7822194198753371848744) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 10805641224) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 1062958372837965832) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 7379472332187444281368) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 9371756731943835041836) (lf 12416639129) (lf 12416639129)) (node (lf 6241869909) (lf 909815645347594260) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 111060204470286) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957988797898440714) (lf 8043537106642709839900) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2105521) (lf 9371873826633658515502) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 130852890878062) (lf 1712289) (lf 1712289)) (node (lf 3490125) (lf 1125990076863430678) (lf 3490125) (lf 3490125))) (node (node (lf 101716168319113) (lf 9298140883638609985564) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465414) (lf 9371927876426256826426) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507191877809) (lf 1157562556744679498) (lf 132507191877809) (lf 132507191877809)) (node (lf 6346364587667236257808) (lf 1071965573972082758) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 42333143965709) (lf 7822320286348798918672) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9371756729744811786280) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 765700456734605324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 765688905285713932) (lf 2089087) (lf 2089087))) (node (node (lf 117110136316053) (lf 7600878297068635340824) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 7600977387255553949740) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 909815645481811990) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 90169885802516) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 7822203199355556839452) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 179226167279687) (lf 7527109350565335220276) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040943819) (lf 141303083221030) (lf 16040943819) (lf 16040943819)) (node (lf 3375457) (lf 9224443976037650251798) (lf 3375457) (lf 3375457))) (node (node (lf 128655344124075) (lf 8043564129339985739806) (lf 128655344124075) (lf 128655344124075)) (node (lf 8781650092566125265038) (lf 9372081006510169096264) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69827109511255) (lf 2105588) (lf 69827109511255) (lf 69827109511255)) (node (lf 6641530507245635469328) (lf 16778559610) (lf 6641530507245635469328) (lf 6641530507245635469328)))) (node (node (node (lf 43433863667727) (lf 6346382606463792283672) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443220149) (lf 7600977385056530694184) (lf 16443220149) (lf 16443220149)) (node (lf 14564384921) (lf 88520215707662) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 1126034056657453068) (lf 1056889) (lf 1056889))) (node (node (lf 10256777044238889312274) (lf 9371864807339775852568) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 16980091061) (lf 9372026947921477763116) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 108856349040666) (lf 17114587355) (lf 17114587355)) (node (lf 3326251) (lf 9224119715764967358484) (lf 3326251) (lf 3326251))) (node (node (lf 270365) (lf 9371765730346996776988) (lf 270365) (lf 270365)) (node (lf 118761216090248) (lf 9371873829932193398836) (lf 118761216090248) (lf 118761216090248)) (node (lf 1135039063399170220) (lf 1071950180607967274) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3252619) (lf 134151827439642) (lf 3252619) (lf 3252619))) (node (node (lf 130304007577741) (lf 7822257243650597011486) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855378520966094717072) (lf 9371927887421373104206) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144050661371592886) (lf 141303754948726) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 7822131135164449013776) (lf 1098993768940060710) (lf 7822131135164449013776) (lf 7822131135164449013776)))))))
set_option maxRecDepth 524288 in
private def p25150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x454e3418b97198a10a46ef51518d121a148a485790d0e377c2ea818d1a6d4536386878b0f451b3e35286cea297057c4bf51498aae156c8a2c3351abd36c6097861d1a41357e16e826c8b670b7413345b18b66150c2d84d418a720d0419d812100260492675c051070932766d083b71bf902266a08c43011236c2621c6890d0a15542bb4089a28a02246a0474b881a1cbe002874b0ee21a4a34bc5470b55022634486850d060cfc34b85430a8e152c2a485770b6237bc1178d971abe0cfc19d8335003200440448ceb188644048a646978d121a1c341833f06760cd42d585b30aaa4524675914b1b2e0ee464e801b002202246af8c43220245346f785fb0bfa10dc14681a10dde1a5c397914f86e60d7a8a6c5390a560cec2ee843f051e118415188e303422144016909d8de242741af514b867e008c00e822ea2930cfc00f8019045d451e24d840a9a8337dc83c8d40a28b450c34486831b6237a42b085ab0b6215241158d97077232728a1c6890d0a156c2bb514189b205724a8d14105ca0b844a85141928a0bbc4c8511fa23e054a892c52b0d06449289fc52b02ed44f626f815aa273148c89c8662a277148c86191398f561d7a894c18709b244a289bc2510346071289ad1150ccd44ce17b815b830e056a898c18705ee0d0a897c07d00f62242896c24f041944ae394835ea25313f42a0507b842a41ea659c52b0a5a0d0a2e4c6890b9132c66598cb10685449e44d80791199283638d832c93b3283403e807b13b1283650680791649445688a832c82e706140b9512587b20f7c2af85aca2471a943b551218d3e1e2288fc5230db21e843b04a4794d20c5c523511d865a078c38d911b8f421c0288cc18709c601ac0ae47518f421d423b3c6a30ece148a39fc7690e7d445e15385e5065a430c88ac7190f571eb43d55113871612da35ec7950d7944467ea849d1f991c2e3d0870aa21f0714011837ca21b09cc196870b0f421c6a885c4870c2544260a087490da71dfc36951078aae15f2882c5570af5316e62d8c590685440e12b82fb031a08226a3cd451a8e0d0a880c189024614e41a141c7831a071a87fc15304e61b6c87ec78b0e1943ee2b28544a1f315442a250f785f6095c1a1411d8312047265bc5570a8932d665a8cb7068543d66a48d4b06850a1e14381b9032543ce14080e0997732e465d8342a0ef0e1483b81d0a1e3152c2a241238312048a0b8c18502e11a9e35387950e6543be39a8748a1db1d743cc50eb810e43a686a872aa1cf414439950e5a0c61032871c5490a8943862b38544a1bf15842a250dd85e2430286dc5612199436604390d78dd643563bf86a8a1a7157c86650d18ace0e4a867c55d219b151c2a2468f8e521a3c3998384a19719a42a38602a18f159486350c98abe1512863c2db03bd43162ae85448ccf19ec27b8666a18719ec33350c18cfa134419681530e3642fe3d086d8a17b1a042dc90bb865a1de43bd871ea17308140ca47978efe1e5a85bc1f300d939b685b8e53050a39b285bc283050239523abc7ad0ead42d683b8deaa0f7329c83d86f8a1670a2c0ca50b18dda1b063b886c0991b085c10d8c8ca15f127c8444d3d8a7a0d0419f806901691d1e69e855d0e8e151284cd09906b942b63ae872ea1570e2483b81d28e8f1d1c6874ca7809e08540e947479a7a157434286830c661d1c31a82db059a123465350a5817a002c6e5cdcb000a424683886d29b9702f48484ca78d121a146d58d7b00ae329c0e88d8583c215e46eb4ca78d121a1437e86970e6e0e1c1ca85771bad1d1e8528d3d0a8e157434286830c6a0b6c319848d032e1a2419f8dcb018a329c6f08439211210341da87470b621a3c11786e903420a3c00c8ce68d371a6c37f4ca78d121a0c10885b1076a0f4c8448d85042a329a6e5cd3d0aba1a1434186330966372a852d0a51a7942a637e90a7800a1a5634b8694a14b15246c950a3871241dc82f5069a0d20d72850c69b0de1427e3788361213b1a6c39846d1818205840a080870da2426e3ca86a6a1331cbc3ae86eea12f1ca43478733071142562069093a0c60d82844c43906c2412c831c7290f2a1d1a39ac77f0e6934f6342868320c634f43194dcb9b961a1c34285390a66422269ec6850a6634f434385391bbe42262e985d5050a10ba3c9c6890d0a422235cc7930d7142460a2813ea11f004c0e2508d8eba1d32845c7710e9542260fa8578a10f086c0d04d3da0c61a14341863509660b6c69e5085817a420e0a2800b01b1420634386850852174a83fc38720fb001439a90718efe1a4269ec2cd091a1a243428d3d1b02345c83885771bd141ee828819ca0e336d402986890d0a0e546f587370d2e1bf40e881e10af237a269ec6890d0a34f42bb82cd1af612341ca90710dfa1a5c39b8deb1b552d462f28b509bd7015c1c34d3d9a7a37ac83cc6870d0a0a0c2ea50778dfa41d63ae8736a0e701541c45071842e41340e980571a0d41be1db906d871241ae1b09069a0b61cca833c6870d0611442fd506583c2073a831c5571bad418682981d2a0bf014c0e9505d8dfa074a82dc7950e511bee3bf86faa0b32ffc2c28bf8a0af413482ac1a120a71be4828c7950dd1413e1db8360a09b014c10b81d2a097031420650499af6085c6ed50478d0e1a1434185ff04ca1752822c54f0bf9410e6e382171aad) (q (ReplayFast.packedGroup 6 0x11e415c8117004e02e443c802d06fe2f7204cc6830d12026c5c2853906820cec04c8121050a33b204cc78700761a0c3438689182e19e429e8341067e042c608846b013221e405c811b007a2a8c15b8c6b198a181c0a2816c81331a0c3438689182e042c608846b01362e143b086e30d0a3064268817f007619e408386af06360adc1568aa304960d9c082811b146213d4291816f013a026461346af8f0e1a0c344809b170a1a1c60b810b182211ac083871b0d0a3064178817f0cf20cb430285e304960414518830b08eb09945e1436786820cec29c8125004e1a0c3438689182e11ac3b086af0d0a3064268817f0cf201045ee83ef0a46029c27a8077227e28c2083c6890d0609241228aa315fe350408d86b281371c6c37186c70d0a1a0c3448c1905e205fc01d8687182e19e429e8341067e0acc1b3890d0e02143c235847518222f743648107021a28c41258311065a05bc03b80b510f22d3c04d46c98a720d0419d86c902412d3e34486830a720cec18e8249012e2a8c0b780411462041c091409b8d061a243438c170e0211d45ee846b1822143c3638367121a0acc38d86e30d0a3064178817f007619e46298107021a28c41258311065a05bc124809b1546010461347018d061a243438c1705661e1c37bc6790c1105b63b086e30d0a1a0c3448c1909a205fc01d8687182e19e429e8341067e178c1258105146213d4291816d00ee026405a88788d932e846764367856605fc23c80cb022904263bd86f6820706048a540a38f161b22050c71d065900ee01d80a121ba1a0c344853d0a560d0419f80b7002605e48ad403b8d061a2443c80a3020600ec5ee83ef0a5600441a0801302f228c400a8017004e0284486833f0676070c1b3822f169e01e40848c8918fa323462385471941042634486830206005419f801110f2009c051803b17ba0fbc19d81c306ce08bc5a78017021241221b3c6830d120284486818100b21a1460c81c903e62bfc177824503c602a438087a10d5d042634486830a7a44942d8410381461a0c344810302122e740514103867e0cec5ad40a38d061a2443c80a1121a060402c8aa3005609248af8ba718561a7c35880a901460f9c03b8c0106ce040a615c02b0d061a1c3448c17057211e40c0853d0a721b2408b80e906fa1a24341852b06820d9c00e8c01185605e403d8a30a2bf028429e8539002e0dd4021515d8302046405490ff8d921e2c35850dd803a004400d8dff8a7a14e419f833b038a0df45d34c478d121a0c29c852b067611841518c1101e6092a084cbe917b9040e34186890a7a0cfc1a080b710f214e41f7837717b9028602c86850d061a2460c8687182e19e429e8341067e45746a081030026042408580191bfe031c518824b0bfe304405b89c302fa0ab4188846b09ea178c43c84d105e2437488f80a1188d1eb610c8d628e231eb43884dff9a8243fc6ff515d867e0cec19a915d220137fe34186870d12305c084810b049617fc60885e31bfd45763448683020600448adca3122b3339c64c81611a1d1b363b486cc848309042dd5049a092356a116c6890d06152c11685aca2ab364c6d583b71bb545460868122a29b0bc40a946b3867e0cec0e346a18d421aca081c52b0682040c0ba46e18f5a1b82683c49f0936341a8a5c11914d2054a2edc2850bb5450e3438683228545268a68270a287115c2fd4dc59b2e371421c8deea21f02e443c50ff8d0e1a1406e80db0bb5310634286830a7a14e41bf8bdf005a31026d3c28b01c200dc0c94ba1850a2e825f4cc4106e6364a5d3c6890d0624345518bdd0062310235bc6a50d6d2e8634386850ba92e7e0bf90fe8e1709cc38586c6973b14f429c833f067600ec8874b5b804607124bfcdd70d121a1419f83350afe25fc6ef914320f20822429c6850d12214c2bf4a698db21e84363497f8d0a1a242bf81f90aee155c2ac897f1bc91de6350877892ff185c341868517d214cc295833505ba12ec5d3861d17cd214e19f8335228608223bac0c70869092e6eb86830d0e2e7c34285390a66092c3ba847108f22e5c473842d085e037c2ea47898942369a3bad14b018e1a0c3438b9f0d122e743428ba10cf214f41a0833f0f1225fc0bf84d105e22e6c3248323056e0ae43cf87a714d2239c34e86a30eea1b7c2dd815307da0fc402c8b8d10a6010405c4789a296031c3448685229215dc2bc86830d0e2e7c5ce867922a218243c387890f1e1a7434f86a30f3e1ddc3668b5b11ce060408c802722aa214c8abc24d07e216ea5adc6850d062e8433c80dd01b62e5c5ad84c922a70bac324515185720acc47380db16b5452e3448685229215dc2bc86830a660d0419a914b12fe01ac0af514b8d061a1c5cf8689173a1a145d086790a720d0419d84d105e219245cd879f06460adc15c869d14d2239c3ba81250b7601041f68b8c97370bc426886090c921e1c28bc7a10f3d092e3448685229215dc2bc86830d0e2e7c5ce8ba10cf214cc1a0833522a229a415b824b22a6031c5cd86090f0e1e2434e869f0f3e1ddc2dd851707e2192442982f100d2452a5cdd153018e1a0c3438b9f0a7a14e41a0833b08d611d423c8b9b171a239c090845306e9455629e8341067e455a8a9c6790d0a1a0c5d08687173e10048a88a69056e45548a9515780d202e28aac4710992182421087510f0d) (ReplayFast.packedGroup 6 0x270e6f28d0f05aa415482f49938a9214f429c801306f925fe19f833b211d259e02b86850d062cfc59e861b0c3242aa4b1c6610b19178e34386830bc51a7e5fb858517e1178e34f85e30bc2177c58945e38d061a1c34f824b0bc62d22486c1e10af11db63ca876c9077427c0d0479f981a186c6074775886e0d820bcc61f0c3a05e236dc92f17fe041e30d8bfc811336ac044833505ba150c3448685067e015c36d87750aee15e41ca911903c2073c37e875d0e6e0e146f581070f3e128411883b70aa2340a3bac6db011214cc29584bb066a0b7419f883b0aa2153411888650eea19846f7483b8db60224299852b09760cd416e853d07ae2434497883b1bd11b6e02b8089066a0b742a186890d0a0cfc6fa85770af20e5488c81e1039e1bf43ae8737070a041c36d8c9c811336ac299852b0976379402b8581066a0b744b181d30dfa1d7439b8d0f09422c6c8518deb0b4e0e54044496385aa343a497c6850d062eac5d786191759243e13680190545243616a8d1290f7015c83b48658d0605e45a6861d164120f62c1883d00f627823bac6851bfa1dd443248799af608646ed48659636186458f485d8f2a09b43748853851a068241dc3b71b2d161e85a81d0820f0e04299852b097637ac1c2879f020e042e2c485870075041e344810b0b062c744b1861f020d1e7e68b84a11bf91dd668b82d51bf91c6e41a886500fe1fea386c2db0c691c0637b880300fe20ea37bc07b00fa277a373c6890d06287c50e858513b51b8e2a1853d0a561ad42a483d88dbf2c945e5858517911b6e2a882308db3276442e46c981820584354c087000a41c435446b58d121a0c19f85b10b56152c11746b382fe033415a81188d5f00b4122805d22b91a9612c80b48d4713fc33b469f962a2d445a3437b87fa098405b437986f214dc1bd469d860a196a2dcc6810b71057e0c3815e8cf3075489646458222004c162812488eb0bc4323410d821a0afc23a46398aa2152411a415382fe0bb402e81528c0f0014848813a8bb710a420a447588fe0482238cddb042e356a15bc2b7036911ae2a6906688bb0334265810282f305e46ef43678ed21ad2159c24d07e202920bcc2b30d0a1a0c1a0852b002600440bc915914650ace34186851742350448786850d060d0429e8539067e0dfc6208bdf10f62fa400e80b6855b134422e914c8287050c4e08993026e24ba0a1c143141604a45df41c18d0a1a0c299852b0976155c31a41518d4a1b9a0a7d0bb0b75050e0978127145d042e34189670d0a1a0c5a98b4d1b622c82083c12f1a41026e16a8b20813302643f68063105d026602f806112a500ee34486830a660d0419a803b013205744e1409980761a0c344853d06820cfc19d8335013203a408380b9220221e4486809b12fe017c613811318a22e84639409b8a7a00ec04d82ac820f026c01d853d0a66041c1d5897e820f041c0bf86850d061a2460c84d105e2009c0a18c0903820acc0a8803b067e0cd40318aff021641e4107410b80760e54083907910a5041e34286830d12306426882f1004e050c60481c1021624343438c1708f20ae4083814e85671b6434e87870d061a2401381431812042c4868687182e11e415c86f6829f05fc159410b8382026407486850d061a2460c82f109a205fc3438c170a720d0419d812101be031c5c2814f0db61a7c386810a8383026c04c80e900761a24341853d0a7214cc2958341067605d4518812702522f0c60a84bb096e18c40e0890d024242046398db907560e5c4bf41438136026407486850d061a2460c82f109a21a1c60b86790a7214cc2958341067611c41b38175146204a460a84bb096e185c20086450f461a7c3a98421018e03340a143678d061a1c3448c170d0a306404c80e905e213440bf86790a720d0419d8367121a0484063814f08bb1b7c35187a70c910d9e238817f05720334159c11914d2053a0a1c1211219026e04c80e900761a2434286830a560d040ba8a310136305409484ef18ae050c48680ef04960acc0658b8506ce34842b182650c710d9e34286830d12306430e847485671a0c3438689182e0ae423c868518320bc4268817f007619e429e8341067e053c36c869d0d8e1d8408c8523004e027c88741438d061a24295809901d20d040ba8a31025214e419d82b28137026407486830d1214e41a0833b0136050c48682b382422e8468d414381361a0c344852b013203a41a0817514621a1429980f11822050c1598c09081e12e42b1863485671a1c34284190565050e34186890d0e026c342814303823024159c0cd1a36176c65741c18d061a24295809901d20d040ba8a310a7203c40778c110496103c22e85f90a89050e19a85670ac60b7204dc6830d1214ac04c80e9068205d4518809b013205840748143007614e419d81c1189a051463c82b30246369c65242b3813200ec0b08c4d028a31e40a190f2838303a419f833b066a004400e801b220237fa04dc6830d1214ac04c80e9068205d45188161007614f419f833b066a026c3d1869f190a004400d80b92202070443c890d154630ac5d342ad8a660eaa04dc6850d061a2404d416d88aa0a842ff410b856609ca083c5390a661dd204cc6890d06026434e879f0d0a026e60c82f109a219e432440998d061a240bf803b0d0e305c29e853906820cfc3638099121a))) (q (ReplayFast.packedGroup 6 0x37842a48ddb0aa2356c04d8077067e08d434185de86db026c03b8551067e152411a854d0d062d246ad8ddb0b1a3782083c10706da0222083c107013601dc0448551067e152411a86890d0610140858b450b062d22202c4050111041e04d80770112154419f8549046a15343418107080a356c6f0821b0bbf2cfc2c6c6610e8e3792202c5491bb5041e04d80770aa20cfc2a482350a9a1a0c1b58d5b1bb6378410d8b490cc21c346f240898112153c083840488b318d425c4405813602242a5852b00ee14e42a78459067e1014119852b0a7a026c03b854b07be07342a5869f1bb5101629c852b0112153c22c809b00ee150c3428683068214cc20286350c6612dc89f81070a8614ac29e809b00ee152c1ef838f0a9e1a24342858d035607542bc86f1039b07346c9458d813601dc2a181db0f2634f435a8a1900f221b2202c0890a9e163420285df0a5614f404d80770a960f7c34286830a6612e486888510f121b6a2c6c0890a86177c0ef81ab0a7214ac2a784590a9614cc25c852b0a7a026c03b83df0d0e1a0c868858d10a2381c5348bf68de31a1c3418bf717e62e4c2f08dee8d6b01f403f88008bbf14e429580890a9e116429e809b00ee152c1ef85430d121a1429984b921a221442ef86f103aa15e408386b51be91bc629c852b08b21a1434186f1167e2cf459c86190809177e2958533097214e422c86890d0e1a0c10886f1080a1e245fd8bf917fe177c2c28df88de31a7c35a8dfc880b36845d58e06820f364c5a68de0811310142a3874d011210dc2fc826d059a041c6c9809b039b0ef46ed410781361eb40e68d7a8113026c20285470e9a1eb403b833f046a14ac29e83df0d0e1a0c2ff828d05421e4c39481a10de21ba438b87950ee61be44c986830a861a1431a852b0a7a026c03b83df0a6612e41c9808910a236040838d869327026c1669047194e360a4bfc3350e8e0b72394c7291aa11e4e3448683166e2d145a485831bb51d3604d8077067e10142a382350a5614f41ef85330e1a12e486888510e9a1e4a428c851173a366a3c9c52b0a6612e459c87891bc91d362958533097214f403b83df0d121a0c3a68d511ac6355c6b583bd1a0e41623a6c21b1bb510162028de08d6b14cc29584b9169d101629c852b08b2026c03b85430d121a1419f8793045e1ad43d685e3051a10145d08ba7175a013c84386e90f2a1be40e781e1175d10162f1828d0a5614f404d807707be150c34486870d0a1a0c59b8b451692160c6b18d9b1b8e06841dc86ef1b6a1d741c9874d091a101420c85d31bed1eb63d68215043636023d6c7ad1a951ad63c9809b00ee14e429584590a861b8c35a83b515462d6c146897f17322e9c5d6821503421ba43ca86f91326064404d8215009e41924c9c5430d121a144c98baf8af237125d6cd510872355a5d3cd75087235ba5ccc09b1b26356c58e883a96b70cfc04d8077045e178c58ecd7b042a356a551c09b00ee1e4c2a186b5076a1a14341833b05464514319848d0e8e35446ab908919f528ce1b089f5a0b61be24c9c5430d121a1419f8335041608241d285768f271e4c2a9485187760ef46c547938e1a34dc2a187930a7214ac22c853310a2169c4fa8993002612e45f490d11b8a2a8a4fac8510b4e1c3469b85390a56116419d82a313e91c362a186850d061c324faca330a861e4c299852b097243444fa8b990f1237d24fac52b0a6612e43418ba7175a1e2460748518a8634dc3448683067e0cec0ef85b1076a21441518265002607140c948518682026c03b8543227e0cfc29e8d3703b607cc05a90c70f2614e429584590bc62144088826905023502428c341013601dc89f85390a5611644fa8dc510a127d65d389f5163a0a3c67190af199d27d66a8828f19b92146428807913e92a8e295853309722a8c5ad8bd4975b14ac29984b90d0e2e9c2f0878918152eae21c8dd2974f35ac1478cf29743366c21c8dc6973b0ee46da424b8cc2092c6ad828f19cd1e2668387891a152e16299852b097500ee34486850076304c30d8bb896b734846e9849d1b7d026e04d8b539bae150c5a8c7931a6d1b7e34486830dbd2d3e342868317ea2fdc30c8bee95471a143418bd917aa18645eb479fa13206822c6c6850d061e7c0bc8bb70c322ed2083c6850b1a24bc0bc81068eff2a8c1b0476f8efe1dba5a6c4391b852d1e83e8388963b355c8578cfa962b12748444b138cc2188a57fc05509420e223cfc6850d061e7c5d94695800a1a543774aa38e5619843bf876f0b191a7e34486830d3e2cda04dc09b00363262534cb930bc22fca519ca331b1e10f466e4a33887210fc6714a319b5645546878a2f80ae428a487c43b1439026e04d87471ab5026e04d8d7a8eeb42b41b0472999aa10ec6ab41cd8a861a243428d9306c21ca43ca86f91b0a073237fc43f1439026e19a82dd121e1a0c29c852b013615442a78de51bb6343c6f08d930cc20b54136829d08c2339c21f8bb688e31bfc31187170f35026e19a82dd121e1a243438683067e08c404d854d1bca376c68784711ab6364c16a905f13862c8458e86f9051a160c3ca85ff0e521dd204dc33f121e08c419a82dd0136379250fc28d04d9026e3418ddb1a1e11c46f08661013528761b08a0b800a1ca43ca868c921f243c64c49e18f2a44aa487c54b0a8e0cec19a82dd121d) (q (ReplayFast.packedGroup 6 0x185c19a82dd02150cee28b8718821709b408580230a71042e0858d7b0c2e14cc295833b05460d8c10b84bb10c90d8e29c8d7b0c2e14cc295836308a61a421b1cd550c2e1a0c299852b096a355c24d8bbf05aa33ea085cd7b182a185c29c80890d0e1a0c299852b08d61ba42fd829f096a10dc432810b042e410c2028d5519aa126c1b180c30f120d1c5ed49678b0a259a5a5c0570709259e30d8b4a8eb71eac86145399b26026c6d580890a721b7e65b8de48a7314e429e8375182a14ac04d83d717d21b7c3a183b70eb6259a5f4cc151bb52ca62ac83a5071d1d6e5f480150eb5026e2ac84590d121a1419f83350af215dc1d2809b04111cf639e87b28dbf1a2434186df02162ca42c18b2a982b022434486830aaa16b2609c5550b55304616086128647060c38f871d0d42028c05383230231303e26f82f702b9303626984ba8903120423d836e9817282c1ae4c0984d609a4166828d20ad30061db838496932d243954bff99ce33941a14bfd8c8e2fee28b8a0c97f342a40e8492f83c224ba3c0c78103a12fd62c686d502792fce17d824f06852fc66338c6506852fbe6858d0906852f7e85481ce97bb0fe42e44bd584f620f25cfc43f173d1bb608386ec97930a0c0c94bc3a24218224c9c0bd13252ede1b98e20976b09d41514baf818610f41478100975b10e41af4bab862e2e9e88a866497430b0c0e24b9f851e21e25cec28304d12e6e011801d1d41287e50f8738973300247114b938012003c70a4b5b81821a6243cc0bb10f12d4e31d8b4f8d4618d25a6c63d0c660be432e4b498df607425a2c0bb1dd91e4e05d8792895f123421b8416895312a425785408f131e242064b3d800e1632347c3b70d1e413a59bc389163b43bc205476b893a1daa551c24b0df929a6397840894630a3c0d04a1f8d36073a372c6e50659286610a81a093c341540e749c3859a287a4c9c00b214d25fe10a81ce925f06bc0c841bb8376063a486c3b920d60e1243cc113000e03fc436c6c10b1921460038698907b0b64135464d8aba18ec32683428f5b12240724289851206523d0c4e5060a057a3cdc7870f2b145c3234793800e429a3c5c0091c351dae1c490ef0ed51e268778dea8f0307840ca477b8aba438a3b9c7670f691dc64f0868c8ed71274825476987720d823b2c5b90ec71de438f47618626445a3afc17f223d1abe1f786ae8ebb162441e42ad82fe0ab23adc45920911d661748b9e8ea719f45cd474d82fe430222ec47308b91d1e89791268e8711646bd46b388e61aca23ac67d08e91d0633f915284831a041204725858643da304c67f0c11198e33d86628ccb19ec33246058cfe1812321c67d0c8502a60c180a8814b060c05245bb8d0216ea08cc181023104560c08114822f060408b46498cfa1922320c67d0c81191e33e86468e131c9438447178ed21d0a372c7690dc91a6638b86988daf1d7436b46c38eba1b0a39ec77b0e811cee3bd873c8e0b1dec38247378f161d62394c78b0ea51c4e3c587128e471e843ad47218f421cea36ac7710da91aee3b886ba8a471dac291471f8eca148a38ec7630a451c663b085228e1b1d7c291432d8e420cb2345c71f0659001634580048d331a64002468d8d1a0012053c183014d05be0be816e8d471a0c35146f58d0e442a34ec6850d391a960c586a48cf30bd433c42b383060aca378c68122ad1ba604491428dcf061c8a040b9831602e2059c18b016502de0c580b6816b062c05a4159830e05620abc18702ad05760c3815c82eb06140ba45c78d12171a2e2c6890b89170e34485c2824b0624092411f8312047a090c18902411976342865c8c2b1a1c30a46778d0619da309c6870c25184634386108c1f1a1c307460d8d0e18320bbc18502ed19d634186748ce71a0c33946718d0619c2337c6830cdd196e342865a8cb31a1432c46578d0a195a1bdc18b06f504360c4810c8dc70c0488c41b383660cb438e86db8f161bd2364c32d0a46448c39146b58e320cb21f0c32d0e4a1c8a1edc3e10a520f6a356c04d0d911a7e0b089da8d27188c87687368d2312ec20b45e38ab607e40ee458d8d260012202c92f02f2101222cc0890a8a156c6eb44058d0a1a0c36d436d893e102a1a0c49f0819092e3ae86ac839b10fc1b0409ba0f2377a044c0890aa2026c2a58b530a861a1434181cd0c6a18cc1b682cd091a35ec6ed821914610736044833f16a6026c03b854b04661544295853d07be153c341824b1bb607346f08de50cc22cfa125c0890a962d4c43c809a81132d4c19f809b00ee08bc2a186890d0a02242a4854d0f5a356c6bd8de10e8e013c125828d03421ba43ca86f91bae24340e7408981360d045a98077067e08bc044434196a6026c03b86e31ab62c741b68d7b12fe287c4e1416d8d220012044c52b0a7a026c03b83df068244fc04486870d06154c6ed81cd1a1e1b9c0b0816d19cd092e2a480890bc6114c6ed824b1bc90db604485430d0a1a0c2598632820f1dc43c04089811215346f0809b011215442a4836d0f5a041c21b8077067e08d42a6833b0bc60084151436d8a86026c03b80890aa20cfc2a4823503be041c21b854d0d0e1a142028d5b043637842f182650baa377a083c09b011215442a481070f5a150c34286830a6614ac1b6836b1ab6376c2c683bb1b560e4c4bf84588bbf1e6c311458d8a9a) (ReplayFast.packedGroup 6 0x16042e28bb90b06062c42c824d0b0a19840c28a03030e262c5de82f109f20c640c488e90cf605ec1138235032e06cc53781a3170e03bc15586b50e220a520d9c24d00560ad40d942278b02062c42c853f067a17145dc824d030e262c178818911d20614501817b00ee007411386e5170e36546f68d5d107603c41508ce88dcb03bc15586e502dd37fe0c281870c3e186c4b34619830a061c30c8881910228226fec55d21e137e614f826c9bef0aec1514df58b4a08d42a786769bdf13640ad4d6b9ad63b324bfc04f12fd24760bf818302fa1f5c01f891c824b0b1406f8485024937a62b085ae99cb159c1c7406b80d633926f2c2c70b9e185205cc259017137862b0822b03bd377e02986988ed701543b546a78776086c35340038006058407e4335866a074a1a0c341093e44226edc39107e60e4a6ebc5570c9618ea6e9c59507ea171a6e3c3bb168d371639c83889b870a0c2ec4dbf843e0d0a6dcc5631699315e0ca8c5703251a0e02a83b70d06413a629c3f31546105c62984149b6b107c2054db18abe0e4a6d5c53f0a6a0ea46c74da78316061c0378c609b433684022804d18a93686625804718fd1a5e33486969b2f062c0c2833d0122006c1184d87887210ec6774d7b9a1a35ec0238c689af7361c6cb8d7b0316061c85b8d3a9b2f361c6cb8053009231546cd8da1040a014c6884da18316061c199833d1b36082c1d2806e9b2f365c6c34d9b8316061c0364d9799fa011c6becc5f031634a46838d7c9b27364c02b80511915364e6b8804f1925363e0c5818700dd362e0238d049b0f36140c581871b0e012c02a8c55216e33da6c3cd850316061c682804718c642dc6974d859b0a35c40298d049b0b015402b8cfc9b0735b41b98c369b03028c0504cb186660ce419e8cb09af7062c1d28c888aa314ec296854f0aa21182612c18b031206bc0158043184935d619c8333067a316a046c3f7011935be14081928763150c0df834303e20ec40ee4d6b9d02058476f4d639aa60a3c66f4d5b84d2355e179826c9aab0ee450e4d518576064a6a5c24d07e216e26a0c2b908f2045c231d0ff014d117e231852708bd34f603c831502dd34de1f584c70e39348615e9136889f0ae4302436d82e205dc2278501082d080e062836c8403080c0fe834283f707ec10083429a37153c2a24d178abe0f4c1c74d1388761022687c3f709fa0f7a685c4e502b5341e1d2820500e1340e26b865a811307cc0ed808903b90236129808d016933ee0f981f50765339e27f862f0ce516ae2d585b519bb09542e4408983e6022466e8ce703292cde24d8b3699e70cec3234ce785e6339a676c56103b5339e128834299cb138c0af4ce3837e064a66ec1f301120b0c0ca4cd58032333e20b841508f61182662c19105f6064a635c55b03e20cc40ca82ff18d50ec61798194875b0ec429883ac995f17f4301847d0c2914262848674994b11443014ca18966105a64ec1df05ea076a64cc3bb071132260fc807098af0af4644410f821e315a353c3890d4e021a646c56703b9322612b82f5068530be00a8c2e990b061c0c490f298fb013c34c489f831606140c489030f9e01ec44f4c798af215ec17f84e10cb116761fa859d04aa171a639c54318d715f42bc83f90b8d319e11481de98af141c0b94c5388f631462818540989b151c33485fa988f18bc1364c4389660e42620c50102e930ae1418266984f1a540cf4c198ac60e4260bc47d0c252ff628a851d0a3e186c1868bfc982b11542094c13859218525f9c1050241091e12385b897d31224165812497b72f6c02f806310492f6e4a380610fc52f0613080b8977f12240904b858b2e171a5a8c4890c292cb617f85450aba196a590c4b308292c7e114810a9547135426d8414807700ec5f9464d80761932254c03b095128be01d91288e4b00ec3924a1f807644c22a0c03b0a810d0e01d834293af07bc0ed49cf891a0ed41c949678a5628b2440c1291321219658f8b210c322c6a3c4c4f9063244e23a1c92501de2222374c91901e2220236fc7ab0cc91b7648989d7025e273a368c07b00f211c2344c6a10db91a1e3bc878c8d0b0b540e946838942425a2bfc2e50d9114f61dd8b2c807700ec6eb452b977a049c4df445388a6105a22cc4a105aa28ba202d1210e390cfe02686d0866b2a8c043422d940227ac0798894838300b48ae409b877241a4675408983e6064201dc09b1b5600ec3418d7a807707042aa822d01120ed401d82110d121a1462184050af1070601d81c10459022601d8089038108b619f822d0112026c8aa803b04221a243428743066a15e42bb840583c20e5423843358e86015c19f803b08b208b410883350aae14ac0f081cf0dfa379483a8389091a0b74202452b8e86015c19f822d0076084434486850afe0e541c287390d36074c1668557013637945c28404845b026c29e852b07ae0f642aa822c867f116401d82110d121a1419f82310aaa02246218579076a0e540f084710e851a0e2ad8b508a73015c855447180ae11c2044c0890d121a0c60945338aaa1512238ca1f070911ae0b0808686c711c40e941c1867e007401182348077026c044803b02f3156c2a2410b8ab607e40ed403b8076022436f403b97d2042c30b86890d0a0cd416e81c1007605e430c8bc10b0a2c7a01dc685007616144b38b1a8217)))) (q (q (ReplayFast.packedGroup 6 0x2e1a287c187044e262c0c28a03066614d417482f116ca4194295431b831223a40c3898b030a280c29d817b065a2834366851718260c1c5d884cb08e60334364816502290c1e2e5852b09a2191a116c18b10b209343728bb8844f06cc0c5818502f6061c6ca822d024e0b8c40182270a1e147428a847308da11e45118a251456092415b8143060e0c6c4da83e0863714ec0c282b5056227344f485cf18250c1e29d8339030a1edc3d486630bba18442e58a2c856f14ec19c85eb0c2509260c28187060e0c344fb85ed0285089e0c2822d024e062c40182e31b2a06cc0bd8187063627340158249056a14440a1822714521a041f88599060e27dc2f68a2b056e02a45e186b0856f0ad4124802b028a04643658109056d166615a824900560cb43c883671421089e0c58185100605ec29f833d0b8a166460e8a1b0122277c1f386f70612306c11345119b2a0ad40c58185024e200c124802b05c605ec29f833d0cf60c343c883e1065a05143db8367015214441f88665145216042e2431b830a08b4093818b100636540d9817b030e0ccc29a89bd12f60c6c15582b9056227dc51589e90dca28a41f885ed0286415c2ee85f3144a13cc33187b50ece37b4832c5cd0cb9415e29d83390c2517b629d83390bda184a4bdc22d024e06140d9818712f60c24183830d13be27dc0a181a320aa36042d0905720b314b431d8672a0af19a46f94d818a5a0cf46c050558a5a0ccc29a865b0c4a181433b90438bee15126c0c6750462159431d4c1d8a7e0cf42cd85c492f708b4093818b030a200c4bd89b5849a26d24bdc22d024e26f40c282e3036614ec0bd83e10f5225ec4f48c1d1456304c2e68ded145b191c5164c1d845a049c0bd89bd05c60b4a4bdc17b045a049c4de82e30142028c6ca80cb12f604625d9c1191423051405449bd830a1a044dac6e5145125ee1168185024e36540c58803005a2844013853b0a7e0dfa220c059076508b66ca818b030a05ec0c383330a6a062449387eb061608b44df865d088217342e5897101ce26cc16f82b1019e307437289bb049a44323c8c02b0492360408c44418a6a0ccc0c3822d137e196c32e8185124e0c2c0c587eb1b2a14fc19e89bd057211e42e489bb049a0fc422086250f220b8416f894f12e215144bd893f005618243c682830d42083c02c80a892f70ce4199833d031a082c0e181a503bd1e460c3818b0fd6093423c82b90ee719fc0bd82d28e6f03a40cb82a28c0b16942a24441830e062c3f5833d0a7e08b44df8d95137a0ae423c85c91376093433f85350666196c0c28927061605ec31e85651af20b3c169c3e10f221822116c185030e249c1858d9505ca08b44de863f057211e416986370cfa061c0c587eb0a5a05ec29f833d0b9226ec12683f107c21e4430290bd0bba160433b42d3836637ca116c63f036608b4149c6371be508b631f852d045a19dc339855d0c7508b6172867d030a061c493830b03161fac6ca81b302f614fc19e81890bba17b42f5897b022203bc1558cf10cd217144dd824d0d6a1c4414941b38a5a06140c381890c2e06cc33986750a8e0b4c2f685eb022208b422082d51b2a1dcc09389b512f603ec39b4773830a062408889f7144a03cc39bd0df19ad11060c281890a6a0ccc30b865b031605ec0c3853f067a280c42c8bbd131623a45d98b870cfa1344178846d09ea0aac18885c9177209341f886c8845b185c29686730bba19d429a83330cb606140bd81890926127c24c87731106220433e90550252410c1168a0108da1c7439b8440a0ab06140c48111030e246c4b9904981de33a23b9c185030e4122169c1b30a6a0ccc30b865b030a061c1698773209304dc097861d12591dce30b852d0ce6177433a818b030e263c3b9904302521f841f883e7131a16644c24773910611e415c85350666185c32d88810cfa1264249817b0ee5281e0c581850fee0934502498f830a061c5038129131d22060c281871101410e0c581850fee0fc41f38a050b3227f2441c185030e0624441812911290b4e30b852d036619cc2ee85350666196c0c5818502f614fc19e81890b9241241698a0310b22ef44748bbb177219f417882b908f2093482186b70d9e0f840b38163208f0acc0a2811485a7062c0c2817b05a20b4c6ca8127145628b44019047145141260c5817b030e06244c589bf137a1fac44589bb05a20b4c823c67d057211e412683e120871e443024e07937a049c5154ded824e13445164d95830a061c0c488a1024e222a432c67f057211e43b9c4050c0906ce29a83330c2e196c0c58185030e14fc19e81431bfe186442c81b30ee609346ae4773830e262c29a83330c2e196c5de84d105e2061450184f9063219ec0bd853f067a1dcc1f087b7218617744328d5d8b922ee2432c17b031223a40c588590a760ce41f886c908f2184c5dd4773830a280c27c8319031223a40c588590cf614ec19c817b05560ae41588b8717762d943728bb907e2184c6f285dd0be62ec48618bb308ce1dca372c53f067a17220d9c5350666185c32d8185030e050c6ff861913162ef41788a0309f20c640c588590cf614fc19e85810b8a2ee42c2824d07e221940d9818911d2062c42c8185140605ec19e8231046601dc3728b87034629bc01582b5044f029c350868a836714d419986170cb637fc30c853f067a) (q (ReplayFast.packedGroup 6 0x30c2149c53f067a2e12116c5690a89089e12683f10ec906ce33085e682d715640b3c3a50721059634480a882c70ad43c8414d8772052e10a8470828f0eec10c8470826b34440c28187066614d40d98147026a04dc097814d02ca16040b1814302960c3432d8665125a1ebc26182e50f29058e0b28581029a061c0a38135026e062c0c2812f0fae1b9449483f10d0205ec199853502ce05ac6a5877d0ece130c0b1892c82d7061c0c581850fae16942d189150122248403e8c9682cb06140c38147026a04dc097818910fa14b40b2816b0cee17d42fb8111124a24640798ce882d705942a181b30c7a37ca0b2c1b3066614d40b2865d0526061c0a38135026e061409785350666197449682e5098605340c587d70dca24a41f88681036605ec6798167830e06140c4887d08da11e449282b7125505960a68187028e04d409b818b030a04bc3eb86e512520fc41268681031221f40d9817b02ca24b426182e50c8e1e9c3b3847308da11e449189251256173c15b891702860ac45fe4165829a061c0a38135026e062c0c2812f0fae1b9449483f1049a1a040c4887d02f60ccc29a865b02ca17342e8892b1246151487d82b908f212fc312876702860c3419682cf1af1059629a83330cb605340c38147026a04dc0c58185025e1f5c3728929049a1a040c4887d036605ec29f833d122e0b7c1588165028618f418685630aca0cb41f083670f6e19942c28915046601dc1598059075e083448f80610db9059629a833302c7196c3128544829b051c09a8137030e0614097852d09d213b424b849509d624940a1892102ce061c0a38135025e04dc0c284eb124213b40a185350b46053417282df125a2cb448b414d826a051c09b812f030a061c276814309d624842d48915061216040c4887d09d2249415b892b0572062c3eb86e512520fc4126817b217904d60c581850a7e0cf409a87f702ca051c441814d131e11e40bd8185030e04d448d84c502c605ac0a184ed0ece1e3c15c860882d7051c441814d131e06140c3813512361314296817b02d6089c33b85dd10c9089e29f833d0b92061409a858102c6051c441814d131e11e40c3891b098a05ec0b587670efa281450385b8838f1b3c35b8bb282d7051c0c2813509d2125c24a84eb140227f40b5859f0b4615120b5c52d02cf19dc33a85f502ce05a62b1854482cf14b429f83d708a2368a0a6c163030a04d40a3818702ce05a40a684e909da280415b814282c7061409a853f067a1a040b14169830a04d40c3891b028e220c29d833908e611b44ff8a01056e050c3728a0702d2184c30a8de50be6172c4f289eb11020bac06582b106261d320b4c18503161fdc0c3891b0a7e14d402c805f076627ea0b3c18503161fdc29f833d02cb0fc40b1414d828e06140c38135123613140bd87670f4e05320b1c5c9140905360a38185030e04d448d84c5110606cc0c2818712360ccc29a818908ea282432e85cb0b9a27fc07380cd198d04d60a38883031606140bd8187066614d40c4812909de1f8409a81430cf61b944c683f1029a196c32e863d0ac6058c4c785cb0b9a261c4b480e7097e11cc0678719197e1d4424e842082c7061c0a381290dca26342778185026a050c33d818b0fc20fc429a8333029a196c31e856311060ae423c817b1b5218242488404829b04d40d982928297157431e4135830e051c094853f067a04d42e4898c826b061c0a38129110606cc29d8339030a062409a814b029a263c2f682b712e604440778cf10cd2184a0a6c5810316061c09487e112ae01e41f8824d0d0213bc441817b08f21d940c3818b030a0ccc29a84c31322196c31285450b46024464b414b828e04a40c3813512ae062c3f084ef110614b433b8675029a17744c7847902c6130c4c886250a8a113c2fa85f70f0a26244b986e101f634f209ac135028e13bc09488830a5a061c19e814b0cee19d42ee814d131e11e40b184c3132218942a2844f0bea37d42fb8785131201dc4b986e101f605ba0b1c1471106062c0c381290fc20fc4277817b10c905360c38129110606140c485ed056e25cc08890488297168430241358316061c0a381290fc204cc09a88830366061418e831902ce058c18a83110286255c4b98c1d0bda26344c783f11a8200ac01490a712661bbc82a81a3033636046b485a10cd241620a3c2270a7e0cf40a38d5c82931e6c30441478312089c474822d177611e415c831b030e262c0c58859030a280c19c817b067a09341f88149022a0ba4176814702962d94569915d004e00ac0e38a6e82930624474818b10b20614501816702c60c541888d4116362e1c013802b1a4229ba08ac16507e20934364832d029205341b386cd0566058408a4165849a05ac0b48165065a0d9c3669046845b0c6c113818911d2061c0c58859030a280c0d9853b0a1e08b415a82ab056229bc5c38b650dca17b45dc814307e213e4609818911d2061c4c58185140605ec2e785cd176214ac265847319e50c6e1138185140606cc0c3853f067a1a0433d867d18462ee40a1852b0c4a1714183c5930a8908b611385110a1e08b40c488e9030e262c0c58859030a280c0d9853b067205ec1968a0d0d9a145c18d8a6f00561acc5d883070c290c6e11385110a1e08b40c5885903661b9418d83f1177114460c28a03030e0c6418881430bda) (ReplayFast.packedGroup 6 0x41fa218c4330a5e10c21d1c3a30a8117d625984eb02d60e8c6dc45ed883e3a1a2f5c74f040517160f6822103b5102e397840a8b73085c60445a98cf61d82113c183044d058e0c181628b4b01446aa4335809e0cd22d0c01d19a9167e0be8788829f0aa40a74599830634da1a0c0c50681161e05d8b3c8b0b01444864583813e19322bac4770d5d0ab617882ac8a570af46a8451580ae161a288c0bf1b690c762ad831c85a31734168450f8aba1a5a277c2bf17e513ae2b18c42899b1584633447589a211d2261c567072101ae180806a892f120c6f2449585962d42248c3fd178111e61658bbe88db159c0ef444f89ca1a7218ac28318560b343c0430b83ea065217fc30309ba196a172c2d71b7d0b4e150826885a30bfc16382b98cb214bc30a424d849e08ba124c181056228320e3c2050321059e12881a3045d053e18b846d01e617940cc8117052a1c4436241438c5e13fc33a4135805a0fbc0e38522822b1344324409f826a37740b382d1029e027c17682e905e22b4c5b28bbd0ba215d45d883511749027e0b38185029e280c0c38d0d026a37746eb824902860c6404f8315031223a415c84790316216433f817b022a2b4c12282d2822b059c0a7817b1a1a0614501818b10b20b440c488e9013e0c5433f82b9030e04d46ee8dd70492050c18c8479022a2ee427c85710ae6113c5d284d10c920fac19d414f85a2027c0b383150cfe04d46ee8dd71a1a062c0c2817b030e14fc19e8d95024e0b8c15c88030492050c186814f09d609342278dff1bda11d43ce87a90b8e1eac1f08581047e19944ef84f70b3a286a126cd0d02ce05ec09a809f062a0b441718d950572062c0c281271006061c6ee8dd70492050c186814f09d619fc2b78571142a1b7403a805f048a31d434582d50e0a079a0a7c67f049a0fc40a742d1813e059c18a867f026a37746eb8d0d031606140bd81870312262c3f5888b124e11e415c8249028613e416882e105ca0b7c4a789bf12e215d42e889a513662f0c69b42d185a206140c38167124e343409a8ddd1bae09240a184f913160c2c04f83150312222c15c847903161fac33f817b0ee609141268491129e13ac22785730c86269428b83eb099a1c62168c185030e343409a8ddd1bae059c12481431316249c185809f062a062444582b908f219fc0bd82d11bfe0b4c248c18703161fac4c58d0d026a0914126894f0ae213aa124c52d0921059e09a8ddd1bae34342968185030e059c124861f0286124633a82eb0ce5092609a8ddd1bae378a0b3c09f026a34340c581871106263c23c82b902ce1f841248491130618243c3878d0a2e1de4378898d0ade22042618640892306140c3891b09de062c3f08883057211e433f817b07d613042484249830a061c0b3891b09de062c3f08d0d1106027c4c782b908f219fc0bd84930492260c1f584918ece1e3c30442499a1a124c0c2818702ce246c277818b0fc2220c04f898f08f219fc09a817b04921e1c3c785170ece0fc44c6856f0ae622044a8864884933434441809f131e0ae423c860882cf3434441809f131e0ae423c867f026a062c0c2817b025213143fb8167110209242508499092227ec2b78a0507e21d8c378449187d6017c38c8721073509260c2818b0fee04d46ee8dd71a1a061c304878d0ef21bc4502856f0ae201d44fd86dd00c231d20b3cd0d1106027c4c782b908f21d4a04fc1351bba375c6868339030a061c199833d0312092424a888302ce04a426284910286027c440861905e219043d190fd092e27fc0668ccb01ce0a2c6a34497830a173c4f280cb056209ca04fc185030e343409a8dd7092a059c0948491028613b433d818b0fee1314441817b0312172c2e680e713fe279423980cd0562027a0b3cd0d092a220c09a8dd7031606140bd818703121f8448d849109de050c33d84970b961734073898712d212fc23982b1019e027e66584a1093e32fc210855902ce1d543a88c4f0d9e1c6404f8118892f06140c3891b063213bc29d83391102186426184970c81125609a8dd71a1a14ec19c8185030e04bc09b84910286187c276830d092a24b41728643092f1e743d586630bba184a24ac1850312061c43e85cb0b9a039c4918917019e332a124c53b0672184c6868495092e13ac3408d95026a37746eb818b030a05ec0c3850f024e0b8c4018249049a12440a185111bfe172c2e68a2313d20334158910c8a2306140c38d0d026a375c09384910286092417185dd1b2a05ec288844f1bda19243ce87a90f560f8433182ab09e627dc2f98a248a2306140c381890b9617340738a23019a332a287cddd1a1a125424b84eb0d0204d46eb818b030e1fac1268de3030a061c68681351bae12440a18927061636540bd82d11bfe172c2e689b312e20ac4067910c892f125c09a44eb830a061c4dd81271451125609a84951772125e24b9056892b14ec19c86131a6a06140c38d0d026a37746eb849102860bac6868135067a37642c28b1b092a15142a78405046112562ac855b0929125e29f833d05d6171a24acde31bb236a46bc85850b061162248c52d0cea19cc2f48532862b343418a8bba889f34340c2818712cd10160fa81dc863b07d40ec431ba1061ae40024315830a061c70343118316061450d886f00f22ce2175c5470a650b3e2288416856f0f4c6d842b3812a))) (q (ReplayFast.packedGroup 6 0x5246bb8109030605f40c087bb02fe21f40bd856510d905260c1810902fa06043dd817b1aee05fc43e851f0a320c94190855b0bc607740f182c10576229430d86171b8e0524453461b82fa060444988a502fe21f428f8519064a186c453874117861e8a30dc30118cd18260c1810902fa06043dd817b1aee05fc43e88950a42147c1948325115237142ad85e303ba078c16088a50c6e186c2b888a30b761a1c304461b82fa060416082bb114e186c2ea8e008c6f06040bf817d10fa0c046e386e70c6d371e0c0817f02fa21f41808cb29b8b06040be8109115205ec6bb817f10fa060c3dd88951b8a21b60ee81e3060221b466a4dc582fa06040bf887d0aca113c453861b1be121b615d8ce28e1f18746f844ef818221b2138c25904a6076a0f1c1df03ba094c18083428213042427780c706520c94190817f030605f401c80330fae1fe406d80dd04d61fd43ff82f704e21c3c38283450ff61b8c27187f102ba01640f144ef823600440b84109821213bc082852702e930c6009812094df0ff46184805821a056426c84108fdf00cc3eb4479802611e20f5c1eb0f1b06f40c841098a3e0ca4192818302fa009c0098037006611e43f788050c121e3408481b490db21b45374427884e10526aac2bf1aa936e615d83429b6b03148534db18aaa16f463c4d9585761d9401d90c69b030a6c13b82689abb038407284df02b9355623f9150982721e42c3828d0d7609a41378c1281bf037c09049f7809a03044fb4d519aa23dcc7b3849b1ec9354688884a1093e3f1a357c6e10829136e26d86ae9a83159c0ed4c158506063a22bc4570a9a0a843014125982a115415082d3002604940884d378a8e37a2689c29f0a9e180a685c26d1bee09aa679c73319e31db44b14ce99dfa107c7ff4cd584b201941074c23836e308a628c2df18a132ce272815c9913113c272810b02b9319e22784e50bc60572629c4e302b9314615786b49887036c0ad47098e121eda618c2610169308e0f58190983b0a0c1348c5704d5306e2ec85d3090e0b1c3094c138226001c06b46af88f61aba34ec55d0d391eb63d685d698130aec16085d497fb1224165861297e7085410c8ffc97bf127c4914bc1859a09b25dfc045140928b60618a2c977b1cc43a7840c876306f41d845a989e616a24f5c0c513d5245e0288916844f1a0411346a780a21a9a2cfc67b0b3d15f62ac857c8bef158c2fb42ad8cfa0ab23b2c5650ec904d60c1813497770d9c0524bb980a6013475d4bb390ca19225d2c0091c552e1e1108342970b155c87c430384ae0c0c1064973842225ca5adc64b0c652d460048e34969f192c88340898aca022259ec64b0af128b61a7843b145a29a259cc28f14312cb60b0821b0f292c7e1379084963b1c2c08c4a6f82fa060407e434f86aa0d3c33f4a2d86961d32432c00d10c918863cb862087ef0fdc0b54a098ab62822515c49d20e528a60248e64944b0a0c0ca4a2382c20d0205bc25d016d286e282866e9423192c5a78dd68afb07e42f1816b074a18ac2be4a0b801238ca504c1f9074a15ea342c2190d09281e0268a058d2a421a4b4c64b12d1280e82890869403192c2ec49ff83ea06424fec535097127ee00490a693ef05840a049eb893a2c7434449e98432074a4f2cf8b00a23a723abc5890c45110e3ab844293bf015c1c449cf80a2371a4e6cc110bad1a160298684937f0b5465349bb8a0a19d237bc04d02c226ec2c6463f809e1bda310c63f0c41248e026816112461632284c5090bf526f636787b68f3700343cd49bb8d820402083c107036526d62b1839282df430c0b7815182a21eda4c4c217214e1bbc37e898893230b34236498f83e642ca4c6c2171313073c497819c92f707cc0ca49738aca077a17fc5d705fe17524b4c6770c65022604481f31b35259e1638c168de3158c3784957877624aa4a8c05321524132499c21b010d24ae10c86ac8f131504254842708211bde85387888de31bc425884ab0ded249e10c8bde92471b540a046f187261bc41c8468980aa1a2248dc05507721e046e249198582185248bc3b920d9243621b876891d30ee4356488b8e5210823a6ca0b0e990e168348384910300344404883808a3a62440c00f1ca5219602386988cff1d34831867e8fd7107c78247b5883e3c6a3cdc047214d1e56875835c8f23003c776478f884610423c4c6fd12fd1e1e02690a68f0b424c2044781809a1a62324c7310e9e19223bec43b21ca1d323b9c37306b91d9616d81dc8ec7127402a840a8ec30a7c300475588760d823a9cee100a63c0a3a8c21717bd101e24e86190e9e101a3a6c43b06bd01b6036807109c6056a390c343196614ec22d471189fa303237bc3a30a820f0c1c746f187960e8a372c2c70c290fde1d283f716511b8623d84348dbb030c21d9094835b0a7c0d646cb85f60bcc64646b7805620fa1d1c39f074517b62f68ec28cb318ac32c46b185f2342a32cc2f90cb11abe1c98ddb18a11496292852708691a76334863289a7104c26984168d2f06240c380e089a7134c21a4207840e07fc1a143f789fa2c7c64483f707bd1a2624e83868cff030c689464d853e09a2324d04b139e0d82321c2d5209918f6166826a89b7134c26d83908c4b120c306461980aa2d6a206c361139e1032302c2db04d517de25984eb18a60e4a219c49d00aa) (q (ReplayFast.packedGroup 6 0x15342a241a9867a0ccc1048bc906720cf40e281a90a89075629a853f01f20eac199833d041a08240f0801503aa078c6ee81e7002235646bc863f192d079e00a80110ada14ec296818b066614fc0c48013002e05f40f390cd07be0dd41c9804309660b740c6826a83cf05f429d852d06720ccc23082a319420b7461541e3801e003462741d5867a0ccc6428208837702ec05e8ccc835b027c19982dc82fb06b40be8caa836b30fc1b98d90835b05f405f8ce0834f00240078c2c82fb030c05d8cc081f303e41028dd482ef27640bb883300fe1fe20bbc18b030a1b6207cc0f906660cf410583a51a5d03e60f083950a5a14fc29a838107520eac10281f90ada15cc07c80231a5234ac00d817719060f641dc84710422152c2d7414d891a0b3404f414b896a0b7404f40f98a6a14fc1c083ab075215cc2b681f9040a07841ca817d01f209340a683b51a4a34a40a58c82829b16bc2a48d251a52320c0a68d2a81f314d429f838107560ea40fc820503c2062c0c281a7002202441088019003a34946948c331a56334c02b81cf00120dcc37c86fd20b64144853835f01f206820d3c3950a7e14d41c083a9075608140fc817d07aa0ed41ca80111a5230cc695805706e60e120bec3810a5a062c0c2853f067a08c40be8091003a0f5a0bec1e102ef34a469f8147190505ce0b98d991922051c6b6417386720614199833d0312059c6bf90f51916335c1dd821b0b0a233407889da82cf059c64f8c87042e0edc23841678772051c23882151ac1057600089e082b3095c0e24157837209d40c94155834e09a20a4c29f1aae1932087c4ff082d04362a781ac8213105c20a847b0a061182082c55716a5037e17c80dd8cae340c213865a81b719dc3518505082d02be23f84850825023624280de80e34114689847d0dc9019e2e382eb0b91019623d84dd0a8101060ba801902ed00f61f983ab075a13842bc40038022000a019c35b0781000e02080030a420ca40bf818302fa009c01980650fae00f453789111252019c36d87770b75019e1948325036900ce020803300ce0414285817280cf05fc001817d0082060c3f740338082000c0bf818302fa019c01987d7021e1fa2033c0170082000c03381c902fe060c0be80650fae247449080af06b6323c0388915045e019c0c1817d00e2013c14680810d561b0414e818102fa336407e80c119fd01c610a80151a990196020810502e10106001818102fe05f4046887c8073150c2bb4003811a000a01bc2590411000e0088109006600e408482bf00ce07240c1817d0fe200dc001810d02ae0564400833105ee0c1426f84d90fee201c3ff88051006072c201861d0fe6373c6e485830465000e01b818302fa00e43f8810900ce0724146811b01b6037400181670fe6072c3fb82f702ba010427187fa800705f40c187f1030205fc0c78cf51902334402984ef0182000c35f90d50da602040e5813a806f00e4084806703020a34032811b01b6005401b818f19ea32046688d2300a613bc10a81a12162000a032c18302fa01943fd84e300721fc403381c900da44cc19887f703961fcc00a822e8083060c0be87ff008206ea032c039072a01c201cc109057e019c18086e300ca052401c852f02aa30c201cc18302fa1fec0ad80dd0ffe00e40ddc3450ff105260e48519064a0c840c1817d02ae1b9c0ae80c701b6200c27287f5100e06ec3fb82dd0c2e05220ddc519064a0c8430e8149a292191a084c181030605f43dd810900cb0c0403281490a620572084c18302fa06043dd8067039214841948325063e144c0bd8027111e042444a81cb1122059c1298233045e22342c08197052e0d0c17e81b10db606ec67a87b10eee0b5433282471152166c451410982fa06040c187bb00ce072417b8265021202bc00a8035045e063c4488c81042a348a0a4c0650d4904260ab8c0f01c9019e033808d80220232055c6db03690236009817080cf04246bb8181030605f43dd8149011a156c1388067030204240bf817d10fa0bdc6bb817b143e36e416082bd1126229444680ab111e0754448818102fa229444985210a320ca41928027036a1bcc36d85170eee1d0412088a70ae2228a055c18102fe05f443e82f70a320ca419081e50e0a1e943a08cb3114d019e0c0810902fe05f443e82f703061eec6bb85210a320ca4192832102f60a340138059015602bc03380650216287c6dc8899111e084415e90b903ce223438387030e7e1b6c640839b036201440d090d7010102360c0810902fe05f443e814905ee060c3dd8d77011a1394227865d0c5622840ae815b00ce263c2ed84c319ea34b424e8d30811b0604084817f02fa21f40a482f70a3e02346298898811b04240a4817d030205fc43e82f703061eec0bd808d111e096466a8a1f1b72338a046c395021205240be81810a3e078c0c187bb1aee07840ed808d19ca0ebc6d6451f830205fc0be887d05ee060c3dd817b015e019450f8db9057a063c69c41e3821205f40c0817f10fa0bdc0c187bb1aee05ec2b3856103ae22440f188991b5a379c1d780ab015e326c50f8db904360b042ea80151ac90ebe1cb8c6c83c70fec03384e3075d05266bb810902fa06040bf887d112a18240a481e3089e229c28f85610cea13fc38788a08a3f04240be8181029205fc43e8d7703061eec0bd886c83c7) (ReplayFast.packedGroup 6 0x15941d682fd00360ce41998535067a07141d7814b05b61d9469a81f5179219748218634875f0e142fc90fa875b006c19c821305460e1616d826c86e3084c666843f1a390d7e6428d2a8653011c4c9432585b6027a190cc85050a350a18fc41908250a4e6428cf684e342740d0419d8d2a0672126c3bb145508ce65e814518c1084e19c833d003e004c0e28d35179237720e7ca49101600b445540c985ee03220d3c0bd1b95016e0c58185030e016c38d818d155601744ad418d80f201f4509417d86e61dc20bdc69b02ef28644e18ca682e731dc6428c8282cf02f400786988137026c65340f98316061c6cd80f900dd05764a1887f019e252a0aac18b030e2f6c4ca885b00ba2b52094c02900e9049e1db838480b7062c0c2805b024e04a403187f100fe207a094c18b030a061c3ee807f0fad049e0c2818700c201ec02f891280b7016c02f812680b7062c0c3882900c61f92014c02900b6433c1234029867a14b429f815507ae04a41198029002a14ec1be815d036a05da0aec129192d05560118028829706140c4814b11b6225c07d88f08297051c5c580f113d9051e07980ef141d016e02d8129803600a202dc029004600a400f8d35190a364c02d817d025230bc63d8cdf1956336c67083b9000e361c50e41299a6a3214014801f00b605f429d852d08c214fc1ec8015030e051c0a58129187630a461e8c2d0772227c4d480cd0f0904a60a58c851b26055465f8c77077204a20aac14b1b26044c3c986fd113e21e4645828d062a328a0a5c43b087e37320a3cc391922367465e8d8d022610f444f412d8176304a02dcd35190a14ec29a8029003e14b42308413082e10d40148d3517920a0c135815500b61512095c54b0a6504a60048a1c819308546bf409ba0a6286202dc631048d00a602d8019029636140148d3503c2026c6b68cdb048e34042ae80c1190a32f406486fd03a20b348668d0a8193003c853409b8192016c04d8d8500520ce4123855d0a8a151c1518d791782091c24681e103160614199833d0a2a07441ca86fd1b1e41d41068389076a024414980390c5609b2064c05b0022026c6c280291a6a0784296809f059a091c642855d037615142a385a10192074437e81a7214d03260dd8cd719fa32e46b9800f0876107c203409b80b6052c69a818b030a362400c809b042202441da80111b0a30ec66f80c9190a32fa064c0bb000e0dcc605409b80b6006466f8d711a6a026c37e8c85197e36143c980111875026e0f08d7b039d016e6d48d79029614b429f83d9049a364c69a805b01360e546c783971895026e69a814b0052364c126852d0a7e0f646bc805b03c2026c24683870a2a1ce4166824718fe15742a28c850a8e31dc68580bd10a2004c614409b9b26078404f82cd03a21bf483a8d931a6a14ec296824718fe1574642868918ee325405e8417214e151400385471852004c230405b83c2062c0c2818700b60ee46a7897f042a1bf483a809b0fe61f740648deb02523402064c3951b1e0e5c630409b92fe1bf483a8215077206140c381890e8e01ec48a809b070e0e5402f8da68137026c31f80c9190a32f204dc12d1a01016e0f0809b024e051c43d847116961b441718309042a084c39987351a9e416c0ae805b02da04ac67c415d830a06243a3835d183e062c0c2817b03120dc401683ef186a02a40218367031a0cb415889e6828f049c0c481850e8e07841ca8d8f00be3174630897f042a1be482d905102cd049e0c2818712ba01e4490409b83c2062c0c28187106e1ff43f2821501360e546c7839718b9026e43d812719f100a60a58d3503c214b419c818b030e0ccc29f833d07ae08c46cb815d040a00a46b88d7f21ea322c62f82710436257441b805f013500a669a815d040a14b429f814b07ae365c6c9833d046207840c581870052051c0b98d991ac2327c63883b9042a0c7a0b9c147067a08c40c5818704e205cc6438c4b042e0c7e4ae805f106d05ce19e82310316061c0c482f7039e257446688370df2017c82d905118ba31840b3c19d184a0dc41ae40298a5a14fc1eb818b030a06246318d891aa636cc64983bd0436233441b89db00520254075832082bb0cf4199831e828f059c64881471b31026e19e82310a5a14fc1eb833903160ccc0c48d711afe43d46b68c8b04e205cc10d809b0026233441b802d186d00a60c58185031236246a98c93077a086c31f88cd106e276c0ae802901de0c8661d801319bd052e199833d063e091c0a58cb70a923762188c33906660cf45ff414b83c2052c69a8c85002e008400e8c2918f6364c6458c8718ee02ec003875082970cf419983110a9a052c2a28557063f36ac106414b862214b429a814b08a21a420a5c52d066614d40a543118a7e160419e80210b8e14b42c0867705ee14fc03b83dd067a08c469a853b067206140c482a3062223344ed8b3f161e03bc67785e116762e7430842f786720ccc19e82f686230ce4151818b030a0eec3ae8dbb1ac62c5a17ec53b0a7e0df217bc219043643d214bc18b030a1c041884271876e0eec64842478a5a14d425d81ac837706ec65580c11959090600d852d0a7e05e487c854b07bd06a60d4853f0a6a33ec69a41f983f234ea117c0c11245082e0618bde83ab00c43e641a981f20ccc19e820d0ada07540d48ddc82ef062c0c2817683cf))))) (q (q (q (ReplayFast.packedGroup 6 0x31c20b9c0eb0253062c0c38d75012f07e403a408f859a027c02d852d0a6a12dc19c818b030e0ccc19e81c9005201d41358c6f011e316c109853b190a0a0c65b855109a5023e166826d04d6084c29d8d0b18b232141418cb70bf2134a02dc18b030e023c02d80971a1a04a407580ed0622062c0c28c7518c612840b9822f1896186439c8aff076a0244115801d18e20edc6304173801e11ea094c129012e31a2094c05b012e35f40c5818701db01d485b81f881d7062c0c3812918bd025e0b980970096362a04bcd0d02e6091c0478097003614b429a84bb037603b4006833906660cf407584a11a8e380c6f981d783ea2892076c08f02e6091c29685350976025c00d81bb001a36f40eb8da301da36ba0ebc311018206140c4849f0e96285407888fc83770c44060800d031606241cb8dbd1b5e05b436980ed1b46127c3a5813f0282017c07887d081db0c4406080050d72084c19c8417082a10640768cbf210a09bc0bc8269026b17e415140978a5a14d425d800d0622025c1cb8d05192603040b081350c0e051465f80ed8bb636da04bc52d0a6a12ec006831106720ccc19e8097075e03b46828d1f17de126c07540ed81da04d618881351b460a5c6e84135862208bc105849d1b7903b664984331929025e296853509760034188818b030a062420b8415086e10640768c211b7a341464980c102c208bc3c086f70c0e22643fd849909261c9c155809706ae11dc09a40ed8a5a14d425d8417086e027c123800d03ae158414980ed18fe128407540ed801a016418882130666062414b82b3037603b41328d5c856716948718d0081d70c440c28189070e285447e873901d61a6214bc4a1045d0a4e00683111952347c06085a51be6367c2a4817883af14b429a84bb048e0c440c2853f0cea0f740eb8ca91bf6347c1dd81611425075e04f8213067a0a4c0eb82350aa21512149c29318fe327c2508be717c2162459842938316061414b871b0942063429e8d14835b10ec3a5417382e6345c686817304660ed40d6423399ca365a0d6c00d008e0c44060816d0da621943988173035a01640478232835b130c0d6423380220c44060801d091a04fc11981b506b908ce1af823282e7016402d852d0a6a36840b98cfd18fe130c2b38ce509720ed414983cd0cea345487c8cf904360dc40d086ef0496005c159808486e30c44146828f1a3a1534652429382e614b402d8cfd1a0214fc67283df076a159c02c8da1001a0a4c2138a1d219a0dc20b9c00d00b6023c188833302e60b74645809f063712341174173862201646d0800d011e130c246822f02e5078e0c581850d3212d439c821107120ed404841ab887a1d2a0aac18b030a061c4e9891300be1fc202dc1c9048e023c0d581e304220c6c0d5800d011e055402d81c906660b7404f848d18fe01240b9c1a702e5016e024805909be016a0aac1ab001a0ed423f83cd09c60854277808f03560164024800d079a137c29d853f002a0ddc0da815489df0c442af8d4f09de31f439881cd219a359a277c311018233e2271c31b192d137e0e48333067a078410481d1190a1bf421390a688ff0c6c296853f07be11fc10c82170046321a23fcc9f042a008c6b0431b8356003402480590392023c29d818b030a0ccc29f833d003a078c1088091076a0f4c00d801106ee0c6c10b8c451b320dcc0aa8c0b04123214213431b8092353c61a837302aa0d740f08b4883c701240068311096a030414984268357023c037831b080e312c0d581e308fe12d40298c54896b429c82e447f83160614108809107a6006c638821718b901be0c58187001e01bc23dcc4f190a3162238cd8f03c50c6e04781ab1b1e090602781e3214e1bf40e9821918e2157c65390f118b9078e18880c118a906ae0e48246827b1554871408f859a023c642813d1a52351416a8cf6827b32142968535013e12ec6c7826d051a35ec199833d19ca3234236820f042204f41888cf7018211c485386ef0342349209ec52d0a6a027c25d85670481023e2968535059a027c25d8213067a04f4672846d0356342c86d808f046906ae236826d0356438209ec187031601bc166847b04da04f423f829f04d6078c18d8023042614ec296846109a60a0c67b431b859a11ec136829f042606ec04f826b04de35ec246831106360b546658c75028a121400d8ca886370c4419c8333067a32ec62f814506360074645848582c22fd218dc2130a7614b4230841308320c6a23fcd4919f20b546b4413d9b1e078c18882cd013e35ec10981bb000a1ae40b686d30a5a14d425d826d051a09ac137848d08fe347c6658c75028a04f406a8161022632a40088c4888ff35ec10981bb214e1bbc0b686d308fe121400e8d97076a00440d084b505aa35b46c18c0a896b33f410b8d14890b121416a8c5518fe2efc68a448598be322c5df8d7e88ff084c0dd82cd013e35ec246831106720ccc19e855f071e0f4c23f82d51976317c645814502c204f223fccfd143231fa23dc09f0a5a27f2238c00d18b103b61888185031203b44f780eb11b903b61888185031203d4076889881f303e469d431184260c42213c2130375101e6c781a91b3503e60c58187216e03e21eac0cb11dd0f0617e833d218e18e487d43af8186030468443ad86720cf400b81c485fb004400e821306720ccc19e8bff036a) (q (ReplayFast.packedGroup 6 0x66414a439187de029a1c5c3e500650e1e1f783ed104e0984573437799120b720b7c4f900fe16240b7421da1861c2410e432b89fa0f72193c3ef08ee00b415880cb22b90c8e19183270656118c08c4371801a012c20543659696015c83e42f18852104a08ac2f102290d8e27b83e50ecd0cee0bf84d1067611d21afcc1907ad08fe11f88bd019a2aea11fc0d30196230a053c079047e029a165c2cb06be268425f89a486bf130426389b28597132c26784c517c5048e1658489024501a61fd806886870d0c1af88b701f622b21afc0ef01e2299a1a1c9cb111a03cc4e3403389e200ca120c2b104810cf61c583aa8383033c0e0433981e2045a0e0c3ef05620702199ca0d064b446c0f443219d6a2fcc7f9431185e6032217ec3b7042e14e207fc28f087e03fa17bc0c50e950b96023888285c700240068e0a8567103c2ec42ab85c60bb41748ab285272a4c2638a82848f12ac1c84241819e0462054c02f015108ce274840308ce222c38e421381821e02106ca3102c24362105c5010a0e105a080c1a121620402103c3bb19e60e22100c2d506c5056e272830502b507ee2098711082d07e61b9867e805300a460e41e780522e1a032c02900c9078e01484da837700a46ca41b580521e220d4c0290de1062e01485f6831300a41d141878052081a0c2c02905c905ce01481fa829700a41d8413580520802094c0291b7d03e60148c56807700a401d40ed805212a2075c0290c89038e014872481ab00a42a040c980520d0a05cc67b06260282034c0690171025e02883b91815025617383e0811f1d0c4bc405b876e2bfa014c3111a1a0304047802901920e9404b801d1af631a464b800d00b6051404a8cc2819300a429f85350191025e014853f0a6a025c064c0f90765027e2c386bb01a9025e6c88d0d1af6023c01483a5012e003c006847a812f0c440478029074a030463480970ee20c44060858d0d76027a04bc3110182163435d84370876370404b809f805206a41a58d35190a330c58f8194812f1a643938029072a0c7c1ab409586421a5a047c53f0a6a00a420383aa810710dc50e406f88520a142ec405b8622163436a8128805300a4006806e805300a404b813500ee0cf419980ed00b20c4404f8161011e082410680e3008a03040b686d30f361bbc075805b0ac60ce4642816901060e3424689f7090a0b340a2826d19720a344938a191992152c65a408380b205a4022831101821a3484d816100ee158c109853b0a5a0ce40c5853f03120ed43568083012a05cc06483df06ea152c86782a3029606d4021910304d103260c58189079a43e41b283ad01920bdc0218e3682e7084c19c8333067a0dac39040e380b6158c109852d0a7e12cc20b8169071a0dac08482eb07bd027e09a80ed008a025c02c805b005233f407184b3013e0b340dd40e380b600a4188813501da011402c8339030e0ccc19e8189075e2fbc34c874f030a05cc0718cad083e10220ddc4df1a322d3c68841858622158c21e843b1a3a079c6804135812e03b402d802906220ce4199833d026a31fc67e801d1a2e08cc02484eb1a020ed41d7890f17dd05ce29d83330a6a0624217842d050a357209ac05b005213ac6e0802900b6158c1c780ed008e0c4404b8135003a0f346458c9f02aa43e464341558182254410b868d059a21720a6c85304d904d6014831100b6158c1c884eb01da011c0608097042614ec296845b026a10f421d8d9d1ada324468b8d990d1a414409d8d4f0ea2085c07580fb034104ee689829f188d04d6014805b0ac60e4424680ed008e0c44060874a812f016c01483110a5a14fc2618ce505fa12346bd84b3076a025c64a82db0782431c13683df19220844114828d087620ec643409786220ebc19c8333067a025c34c8bef0e620f043aa8d0081db016c0148311080e315407684c319ca0bf424683b5012e312a076cc5508e20c4419c8333067a317c02980ed1896007468b823309d631841da890f17e103b662f8c5508e20ce4199833d0f021d3c076848d09662fc4288847a81db027c1668240810300ac0404097845e1ab41668972811f03ac0aa40299a1a016c1888213067206140c381890182023c023816d0da600a417e809702760e5c076814d18ee051448f888701e203bc87d89a312ea154409a414d872e0c440c2818702c203ac48f8155028a07d4663413b808e0c440608cbf19260514094c1610276053424240ed99060c440c2818702c2247c0a28cb0812f023c014805b012e3772075c18b030a061c075891f00ba1fea075c18b030a061c03180610fad025e02c853b06720ccc19e8097190a083c32580eb085243ec20985d30bde184a075c52d0a6a12dc1924097969e03aa014c05b005237745a7809681d742cc69d40978052289469d408f8672062c0c38333067a023c04b80291b0a03ac03a8c6318b60c44060816d0df6062c0c3807500b614ec29a80ed1896078c246849d18ca10546378c85169e10d2076c31112ae329c6388dfd18b9025e0c58187025242dc634408f80b6062c0c382cd011e03ac17e8173012e03b462540978316061c0dd80971aea06ee1888161013e12340c58187216e318c62e86a718e206ec10888e90ef631820ddc18b030e42dc18e8c6e82e703ac17e856506220304166809f091a062c0c38173216e318c62589cf21e2) (ReplayFast.packedGroup 6 0x2ba2052c4e7014a02ac1198b3281570d1426382a910c62dc45ec8b2b03060fac1738467061e066469386c8814b0aa4273867b0626029405584c7068a20cc41f886103320b9c2338d230d9228341cc8324815708cc41a40a5862619ec15484e7014a0ae40558233160502ae017818305520b9c05580b8857308cc59140a58306131c0308345014a119c5b782e70665029603083eb03061c7c3b386a10e76102c052839b160201dc03e838107b62daa155c2ab16ae0d145aa42ab85562b141a28ac285570abc17382b905562c341a28b0a85732e341a28b9085570aac425834510990aae18b867b03061ad450687ab2236430c0f282171f41029e0538b9715922e3c588884f16b219ec1738061062e060c1578332814f063c0538b05046706647d040a784660aa427382ab15e62bdc5708aaf105611a433d831307d206640c1802f1c560a4438a83670ece029c260801313aa310457a42ab85ce3e840cc8b4310720c4c33d82a9030600bc05c8a0d0db6446c0d881e903320184597423385522b645e98bc510be2db4173867b062601840c18332845b0fac3644153805e38aa0a8c2e70d9102662a385c30b8e097c1308255066e17c42a785ef0bd2177432584950c2a1194241848701320544293804082a3010c30b811102a608b44e483431532205427c823f02a234f2116c1d51c7206644708b951712213c4f982b5067243fc1c841d5845a075442f422d805e00ac477415380862c9c52788cf1622277441c802f01de38720a3ca9903322e5a097c8750ffe1f34427831701de05ba04cc5470b8615bc2e383370c96185424184870a4e1254327826104aa17c42a6854f0bde051c32c8411008202641af80908133171c02082db059a098412f804304aa150c2db83df071a40dc0a9812f013235bc7d9412f8222085c097822d194e1be43b6858b07760ef47a7422d8bda35bc744412f842e04bc1a683b1043b03044a8415399d235bc7d141478be209b2097c8c9028e2c2a04cc7eb201d017e04c8331066e017c30a852f045a197202fc05f09d2192c86785c28133017c27490cf0b8d018e19883370571017e02f822d0b920cc432b405f85a213a42ee85cb00ce0eb42a282390662096c12a82610ad2138c0c785c3089e340c2c0858f21b6434c2c880990cf6017c0318aab156e252451d8adf062e05fc17482af2269018e165812f05ba054c031412f859626945bb8a8517c61464433406396be29ac5d189830a32215202fc0750596063c2ee82dd00be04bc031838302a6215c5b08ba9130a087453641538c3e3f9a031ce7700c601843f0861f1f9904be119812f061a0c5c58d412f8cf6199c3d7812f217e262c5b28bb110b2034c0a9423390de26ac5be8a8b17d608760308506825f1ecc35087ab07c608cc097893f10320874528423387c625c44238b07043b018c03e80a4825f34e4628405f8cf6177402f894f15a62af45208aef02fe0c3427b875b18a1017e2ee84ed00be17cc10e812f046508764118acd158228dc553807d0626066410e423389da0c3430f90c30f5e1ec43918713094a0e0c55c8a3d155a2b1c15781990521017e276867b00be0c3430f812f21861ebc39184a509460e0c576840315d5017e568882315662514567846707d60aac02f80d30ebd04be276861f025e250c49887db030613ba04cc075059616cc2f9841304660b7404c4233950e269c28f8b78813302642818233157d140e2818e770a1e0e0c4e08c070a0e2a7a281cb6717062c245bf81cb0a05147e4348ae917ca146615780d30a2701743ac4233905e254c57e8afb15ee2bc40c183eb01a6100c1c18da50465143e4d78bed1522141e06982af0eb1140e1c18e6e89d3140c309852f0a8a15a42e485c3066215742744503866e08b42e444ef8cf60c3436f8c5089d713ac26084c7152913ae54284bf150113a6299865a89c713842b5865a863318ac681423f8632198a0aec23f02b9137e2b1838c89b7120c24b8c1104d1134e13686010bfe151c0a144c58aae2d6a13ec601137617f2122c27d1079059612281648987011c85242b38c560aca0aec5d717d205721bec5450a9a0df225cc3c7071d0b4e14282d2881310e420444ab850a09a2254c285013709ac13482cd051a026a140c281093709ac07c826889330a143264493891a245a242c2851c6111c62388ba488ff0d4c1aa89ea88f713ec25d4471801200a4721446387f615ea16cc55505b10dee00780091c310b6659483a5040a341c1e9837b0af5099e007800d00123822111c2a3036e03220d2c1a508c6055c11180c905ea0c440ca41a584ce0b640d2819085b3099c0ab82d90cea26ec33885270ec2289430a42d988c60b64133845a88c7055c133826b04f6032422dc251032110d61de892a84cf055c12780c9026a05cc33c803b04ce068c66242d985b20b6c0648157046110be05d86fe885b014464c442788a2134a205c24305ce0cb2203c55b13ad0fce27e83f301a90e8e2a383a287db013c4f443dd85b60aee13582bb04d90f5e0858a090b3a2ca21e6c4150826129c22380d4868301340b0843b06810aee15d846d007632321e0c26516a50ece334855d0a1e16ac2df8bdc87632edc7c241e3882e078c20a412586da04921d7c2f9196505960a9805d02c90eb612f8066874719a42ae85ac848f158c12342958552))) (q (ReplayFast.packedGroup 6 0xc5c33d83e309ee131c29186c90d9e0bb4170811912d62d7406386b080c301845b6835116d1018603080a70172090c05540b995b2209456e8aa915ae2b5423980cf005601f41f184f7098e0c8a055ce2b0302053a053c49100b2029c12180a4814f2b641a88ad4814b0abc17381e90e0e1c0c38290fd014a2f4c0678272814b060433d868b062e2c9c5918b2508e6131c1f184f70ecd018615788c9117e23dc47688eb047a0c5c173867b00c21f1c248805903d2446c6998a0c80c30f8c11e82af030601f40308bbb081500ce016823302a2018c116818d17fa08e4198833704b609541308c170c26183c0c780430a5e149c2328d33014a00cc05380d3055e02ac46488bf11ee0b9c05090fd017209ca055c0ab029f05740ea40ab829e02640558824829f0abc5e98b2715b22f3433d8317029e0b9c2058b8901421b3436d81170e6e06c2055c2410d8a028c3d5809915b62b7455484f30cf60c5c2cc80ab15a9026615782e70131034e0528b6d11aa2c045b7883f16e22ad418b84f30cf602e401582b50a8604640b180a305c216645ae8b690ade170c1d483190b2a0e4a053c0a703aa034c35b88d481a70abc0ae88bf0f8e221406984cb0a250576157802b019e218c41988250cf60c5c173910c814f05743e3883f014e20920aec0e702ba073c5b688d512d60ad4176805d08b9073e70a81cf1332033c44241cf81a60f520aec0e7117e2ad456e8aa902ba251c33d831705d2058a0e0c3451185054e15788ff1182232c18b840a806700b40318bfd031a08b41198337182e054412d818f04c2010c309852f0a4e11940a980328173031c0ad4033814a096c1308d3304aa0cc401982b5006202e40538849108620c442284f3062e070406380cd02b61f7a0e0c119068a1b1442087ab015502e64158821103e20b4417824109e60c5c36287ab068a209c055c56f0b86196c2c080b8814319ec18b80a0814f0ad41738099163a031c065815b0fcd0266067870b048100ce130825504b60cc411c87cf0f861f343df87c1055e0b9c01985810b2616f43ea865b09e60c5c30b82908067170c33b856f0faa1f2433d84f3062e0fa426386c8805b08cc0a88063045a06345fe80a701560cdc1308c170c2614bc293802d030606043de402d84c2095412d8331047208ec1a282390662096c12a826104760a5401688b71506297440b856f08820702016c26104aa096c1988239052a00b42b785bd14ae292c4588a3b102219dc15880cf05ce0fbc0e08a870aea026402c89370dce13aa016c5c30cb616042c985950a92185c149802d148a296452f8033101900b630b82a505260a540e78a43146a202418b802d0cca26f412042a5852622cc45c88ab0f7a00ce1f2807d062e00cc39e8664839f0b9c02182b1019e073c548881d06b600b471f41cf8526185c0218291062e073c526835b01ca385a148c67b174d08ee14a88b5149e296c51f8a9305620b9c11d8a810ade170c32d85810b26165430b8a99052619ec5d5423b902a00b41f78a5b056228fc030915d064e031c0ad893a8157018c5fe822d02a208cc0538295031a17242e38dd30ade15c42c085930b2e02ac297852708fa0a441528a81153222d45278a5b151228fc54983e90cf60c5c279823b05620d6c17383e101321edc3a284eb0cca0efc30b838109750a965fe822d05220a540c6834514ae292c4588a7f14762a1c54182b104760f9417380990b52132c531893705820c14064429389e213cc5484291830222d41a288b081572ff4116818d0c26183460882a50ca603541488293015606041a288b4852719ec1a28a9881570fa414a834509ce02ac54c8a4f14b628fc173823b05261b2214ac46f08ee22d2149c4c709d6299427d85a905250a4627380ab1502295c52588b114fe28ec5318a8708de06041f2823b05ce16a433d86c9150613ec275423380c6121c37a83370b8e15241ba415180c6063412f85c90b8e15c42a58150814f018c0c68bfd115e29540c082b1014e29c42b78bdd19ba170c11c833104b629242c085930b2a28e453e8a7305ce19ec18b86b50f56138432d84f70173185c33240a780c62ff4457822d14ea11cc0c0818d098e029c2e485c71ba615c42c98597017108b62e58624831b0b1c2e6860e82a30b240ca81c2817328e45398a7d1492295445784f707c619ec18b823b05620542053c239066e096c12a826104be305c30986f5149228e453b852708ca122452a880f115e0ac4173818307d6026453e80a58b2619da04cc67b062e13cc36440638bba17a42f785470a9e15342f885c70b8608e412d825504c2097c2b7809905a2018c30585cb0ca60dd406a84e7014a029c05580b91472295453a8a7d14c229dc40782a705ce131c33d8467030608b205cc0ab014e139c1f48345147e2a4c5328a99149e205452d84690cf6060c15382e70d9216a4275858909fa2a22055ca4706260c3c52940a789ce29c4540881114ae292c5438a63150628ec237818307de0a9c173830f0cf61b242d484eb0b1213f453f40a589ce063c11c80a705560aa405280ab0cf60c4c05c8ad5104e2b8c1c38aab08de060c0cc8233097e2b9428084fd0122063456f835b1d6508ce3b38715052102e6189867b09ce131c1a2882515b62aa40c183eb08ce44ec3b385890e2a2b5c14a850b01f62742055cadd068a) (q (ReplayFast.packedGroup 6 0xbcc166864b0ba6155c2bc80a9086e2d3c1fc82c70c2e058c26a862f2266104c1328dc305b603242de825f04aa09840d580cf022206c404881651e6610dc1a181bb01f603cc30988911a3605fa0b2c437019e104c246864b0ba6280416385570c2e066437481bb01aa184c27384b11a3615340b281c100c623843e288df11ca19ec1f3846706750706066806083771194243815c8363135427e9112835711e45f441998826033c04881111d263b5c7a98f470432231c58880cd12a905760ae80fb01e6226c44b887d0242229a0aec6e902ba13d4078806311b6237c472867b031b0f9419d415d93e227b44fc812189e20f9433e833a81532d3c2ab864b0af20fe42e98a01058e05740b1848d09aa02a41f980ed01aa13fc28084fb096218d48998cb70c26177468d90cf00ce0eb42a685f1047209541308091059a185c16d80eb024200cc0b2818d019a26e44b089a912f2249418b874302dd063646888e3116e05fe0cc832082cb3bec7808f131e0e0bf478740a9969e155c325857907f22804054833105e6171c18386348153280432585d30aae15e40ae81630a8a192c2e9860b08fa121c2448465169e13542ab857914020b1c30b81530c6a44cc05480c8820705fc06688f112162424481867b0c820d8c3d340a98472097c12a82610066056c0548bd715f2242454e8877136e0ad4018805d05da033408140a98cfa19043d187a50f521ca43508421015222244a6893d12c2060417782b507c20c5c4dc40a9819a23c446287cf116e01741f780a88067300c0198c0515e62a4c5a08905136219f417782b5062e2fec23a4163858e155c2628dd705e603242de85450bd2184c293896882bf17a42a2403f858e2f5c57c89090dea0df4621803f004e26dc0b2887682bb0a14500415b899613244db41538aae192c2bc8ce70b2628420a8c2a108aa053e13484170826125c269414789f6118429784ba82330e140dd860481cf031424e89ce81a709e413f80c8819f140402040cb850a10a407240c78436083205cc56309660e3205ac0c3035502ae2a690e0814f0f2c1e180d509060f32052c3ed043233c437c408d858a023201ac1c7006a341a050c373076e302a04fc251034608c204cc007022602ec04f406391ce03ec454406181e203cc4f9405f920e24142f288e08067060c0bf87e6805b19ac3368613066e171a001c05f00c606341168151046600b401985c90b8e374c2b785710b02164c2cb85490a96063c03080030132029c0508ab7068a2aea050c18d045a02940188477056a060405080ab0cf60c5c05a8ae115d60fa427b80b90d920ba416f894b0d622b3a05cc4cf02b6252a05ac67b030202e4366832d05d20b7c1a289490d622b2a050c477030208b40c68bfd018e039c08c86c501461b3c3d580a101572ba41a28af681430c5c05082df0156032c5658acd07d2131c05a40cb81960d1456f40cb860a053a055c30515d6053c56740a78132063411680a5006211dc15a818101560b9c7d08e2b0332029c06780a10196028c0638118819f08b40a382c10c1e195406440cb85ce060433d831701420924051911b023207a40f280cb00b2072c3d0898712ee0be416080c8815700c423b82b5030208b40c68bfd01562dd45c08b7b07d219ec18b84f7019e034c36482ed02b625ba069c4bd099e25bc89987a116c6016417081cb2239033e33d8181018e039c08c83050d8a1b343d5832d0cca0b8430b837716c502ae15a8181045a06345fe80ab0d8a028c3d580cf01ce0c14069831701420b841a28b7316be053e27b86650c2e0dda067c0cf01a70d145bc40cf81420bb4170834512da1ac45af40ab80620ad435984770232031c0c6815b068a25b204cc18d045a0294018809901562c141a28b02815700c423b82b5030208b41738e2b014e2cbc5a18b3507d219ec27b80ab0232031c065895f060a13940af805903d2446c506830d22662c62055c67b05ce1b1c36680a32236102c38e81e9061a133c02c8b19075e257a053cbfd00860b9c05c86c7223602ac0f4409988ee060404c40a5806211dc0c08243047a02665578aab155a2a9455880b907d2131c36780b480072ff40018243047a22ea001c22d17fa000c46783451195000e00180959c560dcc7de4003845a2ff400181c11181000e116818d17fa000c46c834511ad000e5fe82af05ce3e840cc8099068a241c47089010cf60c5c160800307c2283460b874522360254482409983320b9c1578bfd11fe23e446e867b062e0b040018153141a305c38b911b11f602561c5821503c901860a88063031a00cc2e48571031e08cc116856f0b8e152c2cb85931ba600b45fe8061004e029c1578099012a232445f88ef11ee23b447582e7098e13dc1f180cf1a46000c05240cf862e19ec5fe80a10d921b6c23281b1182202960cc88da8133090c11e8aa8812b06045fe818d045a009c05382af012a2f1456a8bc7164602e417380a3014102560c08bfd031a08b401380a7055e029405c80a3012a2c945e58ad705ce028204ac0b90d9e131c239818107c6025405a8b2a812b11cc0c082af012a02d404c8adc816b19ec27b8522814b010c56c80a50157016400880b4812b060436780ab01722f4c56c8317012902e62398240815719ec28e824117a5029e5b688d516022dc455a8b6b16d211cc0c082b5047a) (ReplayFast.packedGroup 6 0xee01d81de82df06140b7413b853e04ec13640ff822603fa0e5c5251819023e1418b9d016a0a7404782f904d5070e2a2862d037107060898efe8377015c0e9411f815e047a0dcc5fb1232180a075c3c501d503e61e380f8833b14a40ce40a78a9a029c28441b18cee2d320d5c1a703550406147810083571144017411b8236032a0bdd0a102f5069e2af90e2833b149c27d837f06dd031e25680c683330e841ce80d4831b0a3c51886ed0bcd061e147807a8307013c0298e9883030024714417f836e06e4064414b850a09aa04fc2bd1a42094404f814b038504060b08215020100ee10f803b062207720bac20b02e9052616b80c8827705242078d1302760b7486d814282df0b5c20380c882cb01448534163877a28cc1f6415f88722ef20aec4370925056e24684c282a7050c3178ce71a6e0b72097c2bd058609a2090c3fb0165045e1d28d1680d30adc68b83d3045631046768069012104560278215033904461dd82190a71040e1de81cc81f70a6413440f987a20352079c5590a89029616a80a481df014c0248e6081d70f3c06a40e3809a11aa067c00b0b19033637d83ec818f129c06a40b58baa17642418c108153093c129806c814710ac3d6409d809a031a04ac5470765023e15e822280ff014c100407d80a2081a038c29f00e101ee06086f680f3030c3a6406b81861df2033c0c50865018e062876280c30a2c07c405f89ae196202ec5610b89016602b8b468087094c11a404187fa118a01fc41f03f100b6278802c806f085410c9002806712348374031879228ba016c46906b60f94221870c8057192c50085d3058e00b417d805d005500be28286768057018c500864b0ba60b1c016805f007600fc30984650a4e306c4b38bfd0aae15dc17d8617050a370c035807b04ca0b6c0c380e30cee010401b8581008600cc778802f005622143f1899d132e266c4cf899903020fc42788078805f0444017803100c2016470e4061806238340a28e20805f02440338061005e384a03dc64b0aae15dc0168a01050a01ac2a28dc30ba600fc4b38063058e017c01d861308ca149c2978c1b17fa0bec30b863b011e0e942368209220600dc11c80430d4616042a480331de2025401588850fc626744cb899b133e26644ac898103020ad434083f109e21324184857e805701ec33e8115005601f43e3407b91ea03345e8402b8f461e9405187791a9623cc5e7802b0d6500ce019807f101e29ec53b8a7914e6134403d407f813a01fc1f7867d022a0cec3d287791a962a6c2788a8c813b205c4098121103500ce49c89350fb224ec49e894109e20f940c18032811f104c25b407f952e2a745478aa1099601ea03ec0cd10e221ac439885f09e2063203dc4f1044d019e3e787b90f961f1c09087d280c7017c32585d314020b1c01f86130a4e19dc2d1853280bf192c2e98a01058e00fc30985370a5e155c2bb802d098a061c19e8a010c96174c163802d0aae15dc01f89670c2618d42628c1b030e1b8c24682cd17fa185c031806703fa07bc127825704b2010c1328285019e0444048826700be3b647928e591772069a02fc4650376016402f815b02063bc202fc07d00bd018e500864b0ba600b42ab8577007e259c31a84c50dc62ff40318265019e04447ab40638c96155c31a84c501d231042e98a01007e259c5fe802d00ce07fc127825904ca0164048828500c63c72033c64b140200b417d80670ba5018e0318e51028a3a7a01fc64b0aae15dc500802d05f6174c163860b00f600fc064407d944203bc5ca407b873a0e8406a84b10cd61312031c061019a018a03cc467006500fe32585d30aae15dc65b85ef007d00ce33e84c9006500fe01681ff0c96174c2ab84130a8a00fc2f484c480cf0b1c064405d84b6032201fc4d5096e14a41d540338e32145c320402d969e00b426284d5091a280432585570c6a0bcc16680a90af20fe42e982c70c2e32dc05a861307e603542ee8d1b219e019c1d6854d0be217bc2738501096208e412a826101220a146e182db226606ac075803f0066017403080630302106c20e80cd02a619f4320879d0f461e9c3d580a30ece01e43eb823f0fd901e604e83e7022e0ad449c406380c601ec50b8079166901ee03d807d13b9018e435812f107101863a387cb0f7601fc3e0405d9d223a5c7458e8f05fa3a32019c0330836107402c80cd00c2242c48489030f9e19ec02e406180c619ec03080fb0b3e1f141f388de80c31eec453889b00bb0f9c19d4059811e1ba407d80f310f900fe048861702be00cc01f808f08763bba01fc3f90c2e132c02c851b08ce11bc239803f118a1f3c02e82ac806700cc030889d01f6238202cc3750756057402c82ad1ad6289a0afcedb1da23b3c76982fd1da9054e4d689c5125a25944be831302dd02d632585d30c1611f4243848908ca149c5a7802d098a135424685570c6a02a420085791402185c13282851b860b6c0209133036212dc0698111074a08e412f825504c202d476c80bf0a221d3c7b488651cad02d6021826702ba023c019815b02063c743a980b4805b2d3c2ab864b0af20fe42e98a01005a135427f80d50c16054c2a2402d969e155c325857907f20b1c6eb82f3019216f4016815f12d102a62ab80a90a8900b6293802c8153155c32585d3015218ec31a85e902a502a650082851402)))) (q (q (ReplayFast.packedGroup 6 0x3c9209bc165026d024e0498f2681b73b4405e8f2281273d2c76d8177017a0592032c0fd01be01440408039032e03a4140809d00ca024c1dd821b0d5a3ba40e18f80812740747ca817701820592032c039032e020406f80e90126027407e8557196e0a3c06d805100ca281206dc28101b605940bb9010813b18145da8384812703a407e80df007202040cb8299050202740288092813b00e404080df01d2065c07e829905020272049d01b0126070c10f8ee8813b014404983bb027a027477140938126036e06080bb1dc9024e0b28177202d02161e080b480cb01441dd821b01b6421c24686ef0dd6105c20a802f049641d43b7844b06d60da403280850472162c04983950b6e0ffa082c19302b2065207ec77b01bf0e041398081005200e404080df00423d541409039051e03f405d8f1a81fb0144502903681bf037c2a4819c81bf1524040853301fa2e7414180b501be09aa07ec081007203f42a480210a660a047ad80bb1e3d03f60b281770a9214cc12a901881eb18fc497811481033aa4148808101ea020408280391ed20eec043811900423cb207ac0211e71020601c81051ed2014414880c102c205940b6868d0dde435435e829301ea11440a7828d002e03f408c8e2f1f620854040819a81eb00e47b4816100a203040b690d505260a4407a8fe8852701441dd893285231dec082c1050a9a06761c0819c84e715340ce41059d5200e402881050522089c7ee8293091a114c13942939fb201f47ef42739de23cd409e8fd884af05e47eb42278a9214cc7eb413d851e04f20e1c0bb029904f605d8a04820b04147f640f580a203d2082c05100723f8c09e8f6900423cd407ac28f018228147ec40db885a1a9c39980f5140500e6011825700721534092811901b632dc14a40ed81b6114420982cf0a9a089c21281c281b71534862403980420a5c2a1829304ae0a84802864b0056041426d84230baa0a0c1e0826d059a036c06984c5091a03b42e0803904e60e540f085151f350a8612b8293052a0a6616d8d0a852f008412b8cb721f60a4c14acf431d6e400c7bb89571fe90a4e2a490c504ad06e620982f1084a19d40dc429188520bc422284ab050a273212bc02104ae3adc8038f411eee094c7fa425784ae40040eb9004835b07d418589ff1742156c12f8c788357069c0d540a7834e029a04bc34b012d02a619880a88347030c0d6403b8ab600ea04fc1a3013d012e02a804a8517156c202427f8ace078a139c5571679099601a82d884c30c0466a425989b244ca050c0090141095e0118fa084ab152486f425385aa0a5a11dc055018a08ea127c0e31ed1089606482250b7a0e8a124c49d1ed1091e05f814d8d2a0532121c055076e08348569075209e12bc1c4424180a6011c737402f805e18ca11fc43b0b4908f601784c484771a6439c8a2a84730eec67542338bb60bc40a58285056505762ed815d05e1089e22882cf084e104c29b832b0901021e0268086826f05dc7a44087842a021c11384b5026e2d1a103c0e321d21d5209cc20702ed000e8658c4d051a068410883a30b6a0fd400183d909fa1a72043c2150272426c0438131026614e209cc6f90e6604e46534231818a127448d41398272277a110c4ab050a32dc325854d016907be20f8f1083b3155c16d81ef044207620d8c0c11e6902560c580951f9d06a60b481a7041606c40d44095812a3da2034c01900d108b61de877502ed089e02782150d51076e8538176831301247234095880202520aacfa9034e3ec2080c047009a3922051d08d215a10e420640959f9e040404a81550312004411c81db00122e4c71882850145076e02980c50ac6076a0aac3dd018a040404a856302aa3ebc02981db9bbe36d40ed820d0459055600882e28203040404a414d842e053425a4101803a3ef204acea9012a3f3c1ee8faf046200240aa83dd1f5e08c400482271e6a10ec080822d84663f62113c2231e6a05560098e2a812b3aa411380951f7608b47d68155002e06020aac1a71fa601340aa80211e6508b62be8fd0812b08e411d800f001202540d3801706f638bc24285b8812b08542b18eef1c4a004c7978161047a3efc11686ef04961b0c0718baf076a02547e1423d8b720a147e0423b847208c6026823084730f747d74233a19e3f72113cfcf07ba3aa473580c5044e3eba118cdb502ed08b610a90cf1f86004c5188f2e844f1e6c0bbc6ef0dfa05da0c4c563044e0e3c1c984b10311089e1e880f90312091a111c215041a0ef412580e2843f014c0aa4095965202541c7420d8dfa1bbc10b814d2099076e21c86488087010c0ed420b8a9a05a20dac04700a6013472541ab994206ac2258445033106a60d485f50a4e19da0d8c4b30362158c1c98ddb06d60f2c0da41b1888a1e3a0d5cb21194212cc2b182cf089606c426e81ab0c6504060608100841308ac676407d843601f2103d07513bd01be03785db0296081c17c8d0282df086c4b1403b82de00ec135420780de176c178865308f500ce2ed803305e1041616d81048403104c01984148097012c02b8e5e806710dc01941ff895e2d1a0fec65505b907a634989de83cb12bc3b441df80ae1cbc8a3414d859a053204bc355012d067622882cf03f6104c606801703390776137863c83ab055c09a8c14820f041c39641d38872453a0e7c0d304d5) (q (ReplayFast.packedGroup 6 0x80a0b7c4390365049610b81a0822f0ef410d877e81fb0ef40278c0a814b0ef405240e5877a05ba067d063081102be02380ce808b02bc212827701c900967de80251f923e8407e80950abe434c7ee8045022e3f7c75482b700223f6c2468e2b029612ac14281d3059a02d4310872a822f3f7421c8fd71fb612a47d783d71ed239ac0628bb2808b434c7ee84391fae157c0228ea91de2045c05f8bbd1cd621947b44045a1a63f7421c8fd71de202fc20f800f0f0a29a41da8045165239aa035c06b1c6503f67e78fa11ed2063475482b7091a129c2568fd71fb6434c08b81251cd602bc21180cb08263bc422480fd098506367b48fd71fb606347d782bb04fe0f5c166848d1cd60034261822f1de23cd40d4c0cb05e212ac0098d54831b05dc2548ef1017a003c3c3406b80263cf2012cfc9004a3e8404a8f691f7a3f647ef80c500d63ebc10b80530c860b5425a86fd211a061e1aa820280d702547ef8f6905760b3403580131e6a0d040088ea880d7127c0628fd91c5600241b9806b1e6a04f400c8ea8827b0ef40268c0a804b3f247de8fcf004a3e82092c55901f206641c74025827a00947158f691fb23aa400983bd04363cd409282231f5d06161de8b2c824b0aec13f82cd091a0cfa013cead010a12ac14282f1085217cc2eb4025812a009c01281250aa63da47ec8fdf1d523f741de80a504ae3eba0b4ceb10cc23aba09ec095002200647158f691fb23f7c79a8009033a3ebc7ed8fd721c200ec09e855282ab061406481ed1a8104f614d827904d1019e1a88066805f007401740db81363e82055c1450131029e0fe80b4813700a4802408d9c4e015c70a8e2f0386386a021c0c113f500e602b80531f1100de5c28fd6805f008401b8039034e00bc0aa8f92805f00dc0aa8f251d3a02ac01c81a70046026c2b3827f005e029c14082bb04b2010c01b801706f60554087836d01b63de40468f9681b73e647bd8eeb1cd2011409e409b806e055474e8023006e3c94055802f014e0a0401b8039034e043c1b6801706f6036c04d804f1eea02347c04155805202aa04dc0db021e026a06dcf991f063dec775804f0279026e77080bb1eee02340a68f80806f00840538039034e02ac04d8023050200dc74280db1d7a159c15d827f059a096424680430986393206dc039014e026c0d380370156008c1408e85001e3ae474b805301b63b1201bc0ab014e008c140809b0072069c01b8567057609fc00b82cd04b212341bd8043045e396c2618eda806f0134055802f014e008c140809b0072069c00b837b006e3d147af8f4b1db6085416a80bd096900de01c81a7005e029c04d8023002e02ac140837b009a030485386ef006e41048048b39203d00de80880370335029e0178039034e02ac2a68451059e104c01484a7095a029c0dc8481084d026e055809b023f00a4763409b8156008c1408039034e026c2b382bb04fe005c166825900861234133822f1db2130c72c404383e6010c85b409b813602ac01780231e923d6434286f920a23d0484385b9051a09ec6af409b8072069c0118237009a00bc055828106da005c08f809b02aa08641bd819a82ab0304055828106f63fd4503828f2029026e0b080c1009a0dec04d8219029a22440e08e3a813703047fb9021051e281a017c03907ba05a4105802f01350506022804f1cbd026e2598ca103560dac26f402f807212cc0d48563034e02ac6508b21047a00bc2e881930606065201cc1d1007202ac04d902d03ae40aa04dc039028202ac8168283013640320a0c03900463fea047c08f03a902ae7548255039606340a08187015605540928f3482ab008479e40ab834e0d64055821f1eda0554026823881570aec055827f059a0c6c7b8421f843e15340798fd6843f3dc410f8fb4830f05040c68255039602540d38feb1fe204940558f3f1f6e087c7b9414186b209540d3836d039606341258291012a1774087808d1eda01340c380c102c210dc853858d082e1bbc36a848d14622ce40a0821113220552125c255039602540d38feb031a3dcc12580211e7d092e026824a831b09540e5809506da069c0c682930a9a11441678017095a06e45c942938012005c719418d84aa069c0e580950bba043c139818d011a0a460108f34831b069c078c01701d9023614780e9032e086c3309087031a1bac21b8797082e104c2468623059a09ac15d808d046e234c07889e284e7002400b8e3483973e8412a81cb1fad043e50d810f0cdd095601c8fc8849703041478a04847308540cd421d8432066a0e8c0391d7d072e2ac90f881ab2a8c06a419d85aa08720cdc0c105aa12d20b6c56321f105960048e2682b3058425086a6807300e400b837b05020e040378039002e0024718406f846601ba09bc4170396104a07ec2cd1a1503b60048e2e81bf003c7664093801e3bda043c00f1de502160078e808103002470840658046005c5cc40398042019474a8381010200e4043806501be024c2ab8ec7173a192c04240df8ef600e60408029070209cc01c805513c900e603280390102024c06dc197050203a47638b9d050609ac16682a3025e30540f081f501b6429c05d8e8281b71bf40e88eba813b1bbc37e898c81273b14032c3810102037c0328087805203b2032c0fd01be020401c819700ca008404e828101260eec09b80db010e) (ReplayFast.packedGroup 6 0x3440ce406b803a00ea031c0230075016e0178fbc80872e4c7528e81083e018a01dc0271f7900ce20f8eec804f3f64000c027023201dc01d804300020024046806b1ed201e402d86830e6610dc828807d006602040a7828d1f42421c75640818012010c0008077007602340358f6900f21a0c0408f3502b2043a040cf2b087e3e9203ec791010a056406f4079876e00047588fa700f23cfa035c009008600ec03b808d02a201ac7b484a1002602045cc807d141502360008201003e02347b48683086e105c09d80150f1610fc505408d802a2d4203bc0cd008501ae0098b508077010c0008009004e046400c8011003601ac1db8b930f162e640198b51020e282c6c0803b1fc501ae0138009002205942b3827f05760b5c5c982e300ee031c02281548087009c08c8009011a010c0508f6900aa06c403540a1811a010c1db800902a23da4050805b0e66416c3b68773003e004c7088e2301ca38ca050c05500d602f40504043811a00640218f6900b61ce430c8f3480870edc79f8f690c32010a050c0a11df1010e02180111c6902361ac808d004902860d48fee811b006c0468f69009a3aa2046c01b1f920024013856704fe0aec24682cd003e346c7b4808d01422c4c3cc81b1214d0286757822f1e790236758822f1e7d01e610d81850142038a03bc39f097101ae1db838103fe01e2004cfd91f9e009c08c806b00123da46a880770dba07f4798407786b20edc0f4808c80d70d647b481d7076e07f2004c11100d6040c004406b804e159c1c083591a360092004c02700120ef403b806b014501de7b88f3d009a28b2035c3bd00ee159c1ac8439177a1e141aa80ed0f0204b4080400981d20ef401383dd003e04c4026811b0012004c0358b99022e38d2098cf731ec2045c7b8412d87ee3daa088cea9070207b2051c3dd0ace10e43c283610832107c088872d211604b476681d501463be2096c2850956175c16082a2823703b434c8c0b06963fc42f58f7082233cec7f68fef01463e8a04bc097166d040608082e51cb9028e061828f01461e0c0b74107887e0a3c08381cc820703147b4408d876e0ef47524079830228741db8ea480b305ec09c873103c9010e3988772804f3f647d7807906b2010c1c083b7011a0f6c08880271ed20db412180590432040c11b869f1e55040e03c8043011a044401380591ed23cd44ab80f7802a11c202ccf691d12030402c808504663ab2050d09b0692082a013c08d0222010c02b80790402028401380f71f4610a43c881bb027903de0e884af0459009e0c5805704023a247508ead025a10a401381c31d01028602b83b7023608640508015053e11c4136813d059a058c19a80f71e69028610c83b7014208641db8f3f1fe2040c39590d5049d046e1008e89021e193414f854f04fa173c756410f84020d641c083db076e043c0b48eaf087e2fdc347840f1d5a0d4c2ed842f1d0104461ac8043070202341ed83b700f23da41b68243003e08dc750821913b6044402c8b990f22046c7ed4111826604c4088418b9f4e070425781d0825b3abc0c58ea0814311647b4408d808601e400c80110119016602b83b7143a12bc02c408d80ae02340048b93006638c2046c01b00ae02340198fda811b02841db838103a606ec046848d042e0dcc20b879f086e0a345e0812c8143015c050814d1c45066e33084a10395062e1db821703a212bc3bf40439f92010c066c21508e1010e10a80cd03da01e40c1818b0472087c0dc848d03c6010c1de82191256387c1b9877318161e5439880f702f6058c7b082cd1bf1010e0c18e111d320dcc02182d50182066c60587990ead078e70d8f211d120ef434289f50ee506e60c181e3037215647b5821d1d55087e11c8223091a3cd410f8eaf086a3dc211ccf731d6210d479f422383c615647f38f6b1d5602947f2421f8cc23da406082d51bbe177a0dcc1e30ab23cda03ccfcf037201e47d7821500ae081a10ac359002a00920e0c1c11f4d082e3998c00840f28b479a41fd88fe08ea0dcc01300f1034e069826883030ef450e40ed8d321cc421c8bad069629a203cc0791fa603b40c08f6d00cf019c031418180f23f4c7d880cd1e7207f47b640cd86b2075a03ccfaf00f20edc02b80cd1ed211c411d8e291e660304050413d876e03f602b8c0b068e0d9203cc0cd00f23f1c71380391e620024105407980f238a40c08f331ece0dcc060813d1d4e006c7cf8095033a3f5203cc20700f200243c580810372387a03cc183042a031407e807903720dcc70842159c3e3c84105c37300f1081e00d820700120dcc105805300f23cac062814c84170dcc7908f61087607e410b82711ede107c14684ab1dbd081e70d8e1f03fb014c51640cd8032060c0fe8e291d4e06047b38373077a08641ae8795027a1cac09880cc83fb38ac10380c5017e3a6476f81fd1ec212a47b7420786e600240c1801f18160ef40a68ea083fb0a742558f6e81fb1e2c70d8e8906e603f20f6c35903d3006c01241178872045a0ebc01f004907567768fa5083e10220e9c057076e277c39c81d11c463bb40dd885083a30edc4ef873320a20bf44e1812483772d14795412d80ae080420c904f0e561bec0dd82171c463cac0968eec83970b540f441c1845a3ac20dcc3bd0432081a0d9c007048d06ae58a8f6881f303e44da418d8e5e))) (q (ReplayFast.packedGroup 6 0x126c137802120163dfc02682671c7a3c147388373017a018c0a287710d7610dc18f80d8809b00640264075805e01ce0149026804300a47c882810052008405e8f1a8043014c24d827504f6017c009828104ce429c377802100fe06bc0cf828d1abd008613380530032008202fc02900260a0424d826f00be01cc7bf80471ce101ce7828f7f1e9a38f40558e7080bf126c137802900260a04017805f01de3e1c0178e731e163d440a280991c81017e009802900be01b602980491ccd017e051849b04de00a4140805f00da3b9c05d8f2880db030405e8edc80bf004c1408267029a3d547c882670d1a1af478d805f1c8a02ac73e405f85d640e407f8e428043429c0bb8ec480270a040cb8013015e25ec0f98d410d9609d409481e7015208d2009c029050201d402f897b002607cc13d811900da008409b8077016201cc223844d01a9017e03a80ad00bd01d603a808900ea2f54140805f038e081409780c904ba01b202fc05f00524062057c0292026017e02f802f00fa028a02fc05f014602b60e390b9037a06fc13d80c880bf01d40148281032e028c0e390b9040a155c0d78ba104be44142bc8395074e0284246805f04da0a340cf86ef20ea37ac81640219bde008203bc077005e051c09b4077882a149403b40a18d5e105a03ac0290502065c24d827b0146071c1028ba104ba028420a841309f601d2051c029206901d625d8def00e9028609b913d0dc201d6551807480cb03240b98064812f02f46ef4095819205cc3c6400d801a003c72a409380a60622046c397024d022e1018f8880f3065c03c40878052404a03ec07d1652022c6834081805e409a03ec26500f901fe09a819080fb2ca46838d0f02d501ee024800d0d31012e02489888087010c0258f8880d3004403440798326041415e832f0b65013602680d080ef00bc6674067805e0422031c0bd015d0136026814080b3006c004400388fe019a000cea900b23f3c03c80031f7a089c03b8001044e3f6c03182db0295018e04a822109560a141468f691fc216e403d8faa80033f6c113807d0002018c7798f6d010e107c028407d89560a3403e827301e2421c377908d030e3da203ecfd91ed20314503407ba10e439c1264051818a01f2001c0591f9e01e47ed807b00fe000c0288103077206ac7da80a30952024a028c05105b63da40a58093046101461dc81aa800701ec03f80271fb619a4001848d098a3f5a001c6690a8e157402883b907020d641c489170e6610dc828800280ff040c7ef80510772025a03dc3590012009202cc02f1f7a01ec02c8faf1fae009c7ed82db03b2073a03dc009005e009402883811ed201fc39c81671fb60574778407980123e8202cc009005e3ef401780251f42007e1dc805880133aa400f800900f202347dd808100f5023603c805a810315242998fd080f3039400f80791ed203dc1dc82130e6207347ee4079804e0214056401f8012007c753802f1d46009c1758eaa803f007c004808100f23ccc0178f2e80f3020414f854f00120284046802f019e01e400a844d1b02126423880c31f520e1433a8cae81870a7c0048081011a09b4166802f1f7e013c10c84b501823d8a050c0810012436c0508fad005e3ea2050cdfd01020024046802f010a3f147b180151f7211c4129408d80463eea040c0c7004d0026040801f00123a2400a80231c223a8c0fc8ead083e12647404009811a1004004802300f212647e0408d81ca028400a8471011a030a063c29f1ab609b486d8dfd05b9030e8698fc88143008c7de40819d52100403d854b010202847b8801f1e7a43147f88341059a0b542668fb48143008c7e140818802037c06380810186046405040c39ed201342008d51069e068a040cf690872007c0408f308143030c1a780ed011a0282063c401018e007c07140e5803e3cd2063c0df1ed201340728d5100f610f482587490da627dc16684cd0046031a072cdfd00f5038e0118f2e81bf021403d40c79ec63ea40638fc480f73aa400a802700463eec7e18fbf00f211c47b1804d01ce36d47dc86fd00f63ea410c905f059a052c7e0407b87ba007c03d8f2e81a306d474d40cf853e09b420b81431a2501ee21e80c3009a01ec17b8a69051a127c20f8023205212ac78640c785aa031a066c0cf1759031e21e8a22815b04ac7e5407f9f9201fc7ef40a3877203f2050c04f1f550236061823e810b152c864408187721daa03fc3b915fd01f6026818c80f300047df407780023f62032c0ad00d9018e0008fea808701541204037876e066a019c1350af5008689e841480030084017858100023ef2010cfcf0042046401940218b0201ac01080371ed2354403180431d521a9c07381610026037a021cb9304760eec02140639f9200de7b48581007600cc7ef849f04ae153415d8fdd059a2c4c3cc908d0a223bc2010c581004100ce7e78faf00c600cc01b8fc900ca3aa2031c0111f5e00cc01b8fc900ae3bc40d98e2a806f3e842c0803b006e018a032c3bb049204e2019c58100c602547d08581007605b403140218076008403b802300ca2e6c7b08f2b0066084c2f5407780463e9a031cfcf1f5e018c035818300f200ec7d080771de202fc00781da80f33be47d380bf001e053203bce81017e085c0c18e99093e190c16a807f0dfa197c0b486d7211a115c09f82031d12) (q (ReplayFast.packedGroup 6 0x141c08f6900aa04641da81fb003e10dc05e906d09423be2008c021000a00042b0822b193a082408c805d0026042c06e8019005a004200ccd810032011413b817504d20afc0708261012200c4033401180420014024800102320e047b4822b021600447168055026e2e4c77a8437017a05f2024c021000a0134024800100d2009a026c0210097001402d4049807a008601980290066036c0109034808f00a47d04043829612ac0308058808301647ce403f805e3fe201ec0051f9100e62f885d4806b05fc0c8403380b23e82012c27b050600940384017850e04d400b8190805b032460480d2804b06940bf810c8013047c004401d82ae007403f402182ae008461181488043308c0108c6b01910086114831c803f0ed404181fa803b06dc09a817f0ca231ca00bc17f026a0a22009c05d041207dc0644003800a000a007c0051f5d001e0038005003a0002003c007001700147de4007800a001c0028197001e002c0128005004e000400b84ab050a007c32580130169007e002801700de12ac0a582850392029c02b82d3040e3f3a001c0031ed1005e002802705d63f740028ef10002015c0088e2b173e006479a4013848a3604112400f800a3f5a006c429050a032c0d480110246175a005c0051fb5001e1c081970049001600280a30052001c16d828a800f028c0108007006a0032003c0050146003c80980130502010400380531451001e14082670016001a009c00b0026403c14082670026007c01f8013131240ca005c0050146003c809801700420a04023806d001600140518557007a04d45ea80c90b7a15e4016839d0502099c019826d051a429c61386ef035e0684108826301660adc1e986270b6100ce00280a30aae16f42bc828104ce03cc3158033056e169c0908263035e045476340338c52116c2d8402d819216f401940178042069c00980a321a6117c0028379050210c40cb8bd50072005c016403984d62ed4136402d8aae183c08e80c9026a122c2de8579220a193c3158629033203ac07c81710a19008601080a3001e0012010d0130072011c010828106f600b2020c0bf018a3b9a01fcf15017a3e32016c00b000d0086809802d0146071c0d790b904ea09ec1408047007201941bd8021059a41ec763403d84ea03ea016c281000a028c023804304ce155c5ea8017019204d42de81910af200cc0d78251007a16c4314802184da0a34613800b817e002a00bc2750a5609a2007c06317aa0132002c005002e003c14181eb00c606540f880c8801f005c14180050616065c0074017800a40d400b81f500c6065413d804c802f40d40028197035900160148004801f00845e4400d80fa341c0e382050ab200740064005a02600a403a802d000a007400b828106f602fc07a8ec6801b010405b4005801e001403e9034800b00a403a802d000a004405f82811d8e003407a400580ea0a04133802d001e0014024801d007d012605f90a7034e027481b403f809e024a003c14d206d001603c82811e36001c016828104ce02fc07a80051d92012c7274005805a02fc003828104ce09bc00c8005009639ea002c0bf007e012400286b9083e035c72281131eb900fe7078e75007e396a005c0c51dc1001e03a802d017e003c003806d21a6157c34c903902be409a003c00b000e3832016c029008d007e02980491cc5003e014901300520a04023801f005a07bc00e8f11205e3b0400780511f1100b600f804700ea007420f80bf001e077c07a8eca803f011c016902d00ea003c05f841f00ae065c0ef90a7207a02740e390b9040a40fc13a8db1003e0712016c047050200b47888281008e00b40f780bf205e39e403d874f011500b61408f1b083e02fc0078077205239fc7008e0500f60e5c1b8872706ae123c02b80ed01fa29a4516802c80ef003c05f841f03bd018e13a8ce2808f004c8184021832a0bfc1648104803f09ec13a80948027004c00f8f9105060c2c7c74013805e01cc00f801317aa0b6c1c28605050609d403190348027007c0098281008e00440148f1b017a39ec0108865026e1cc4816890d1d8d011e009828104ce011c014807585023c6a023c02900ea011c1b98e4280eb004c73d406382f227fc18e81e7013d008615d827f059a056a00fc08700523e4403a802100520a040408f1b0502004c014800d00a602f404b858d0e621aec73d8077086e0d841da801f011240b200fc029003e018a044c4b301722a8c0504081850200a478d8013005239ec19486fd207626fc031c0111d8d013606481350f1900860108f7d004200bc02680292015013601080130502099c04083730112011c0148f04808f011c05e8063009a1dc2044c0291ce102060148e3c809b1aec21b8076804300840148f9080430084009828104ce00bc0268f0900a600bc05e814d01020a0c81190250056192c175805f89b61752026c02100260a04133808906e6013402f8f190aba0a0478d8b9d0506433405a864b1e2d017e1b9805300260a0410685b900be42b4736914f011a10dc6508f10809b014c00980bd0b1a1dc402686bb086e01dc73d40898502386402980bd009a390a03bc145017a104c20b8419091a03640ee84c280bf085c5ce8283051a09ac09282cd20c1013685386fd0dde0c54141828d04d6067c16681af17f207840c7402180260a04017802900be) (ReplayFast.packedGroup 4 0x2000c005800d001200140034009803a0022005c023000500260028015001600243da903900320332004c0092061001e0048f1b017e40c2002c017008640d2001c00f000300cc003801100420014000806b004200140008069007a002401080051f9e000c0104011810e3eba005c00b00e60102007c00501350036014805880130044051801f0012003400e812b011e009a006c009005200340038fa08013002400e800d000e4012004c00d000e4014007800d003e004c81c8085003640ec7c89037014a0022007d02d001a001c00f8013200a40e4095903b1f2200dc81b400d801e00347fa812b001e0094802800f008d009600f8027003a00340479012801f0034007401f8096007c02d826b0026003416e82f50329007e017801f04f63ef200fc03f003e01640ab8134803f00d402c401d8c9a009402c40138aae00442a280130256007200cce4306e6409a009c557002215140028013200a192c14180391739004e0088005200a00ac325828300bd0046019800d000e3eba006c021000a00bc01d8021000a00bc7de8021000a3f6c008856100420014000822b193a378408c800d1102004c00f85b10032054c20b401f8ac208ac64e82090042001412d820f0192034c2b88c08803316c42d785050a8e19ca009c0210092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25150 : (runProg 6 (evenMask 217) (s25150,get4 s25150 0) p25150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h66 h67 h73 h77 h89 h95 h98 h116 h121
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s25150 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4778,(R (R (R Z7618 u52 52) u54 54) u116 116),(R u1 Z4 1)⟩,⟨Z1138,Z5262,Z1138,Z1138⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨(R Z3049 u121 121),(R Z6705 u58 58),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z321 u3 3),Z4909,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u89 Z1341 89),Z5383,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2279 112),(R Z6113 u18 18),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7039 u18 18),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z538 u3 3),Z5029,(R Z538 u3 3),(R Z538 u3 3)⟩,⟨(R u96 Z1559 96),Z5511,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),(R Z6314 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3528,Z7231,Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5138,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,Z5637,Z1871,Z1871⟩,⟨Z2787,Z6480,Z2787,Z2787⟩,⟨Z3855,(R Z7432 u77 77),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4800,Z7687,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1178,Z5292,Z1178,Z1178⟩,⟨(R Z2159 u58 58),Z5923,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6787 u52 52) u77 77) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z372,Z4932,Z372,Z372⟩,⟨(R u89 Z1402 89),Z5413,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2315,Z6156,Z2315,Z2315⟩,⟨Z3335,(R Z7082 u18 18),Z3335,Z3335⟩⟩,⟨⟨Z614,Z5065,Z614,Z614⟩,⟨(R u32 Z1634 32),Z5541,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2469 48),(R Z6348 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3618,(R (R Z7293 u18 18) u77 77),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5158,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1958,Z5707,Z1958,Z1958⟩,⟨Z2828,Z6600,Z2828,Z2828⟩,⟨Z3875,(R (R (R Z7495 u18 18) u52 52) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z187,Z4829,Z7851,Z187⟩,⟨(R u32 Z1210 32),Z5322,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2212,(R (R Z6008 u52 52) u116 116),Z2212,Z2212⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z6853 u58 58),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z417 1),Z4957,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1446 96),Z5443,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2350 48),Z6206,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,(R Z7149 u58 58),Z3427,Z3427⟩⟩,⟨⟨Z644,Z5086,Z644,Z644⟩,⟨(R u96 Z1657 96),Z5566,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R Z6388 u18 18),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3684,(R (R Z7326 u52 52) u116 116),Z3684,Z3684⟩⟩,⟨⟨Z1036,Z5186,Z1036,Z1036⟩,⟨Z2002,Z5748,Z2002,Z2002⟩,⟨Z2882,(R (R Z6630 u52 52) u116 116),Z2882,Z2882⟩,⟨Z4737,(R (R Z7536 u18 18) u58 58),Z4737,Z4737⟩⟩⟩,⟨⟨⟨Z263,Z4862,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5353,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2240,Z6066,Z2240,Z2240⟩,⟨Z3222,(R Z6937 u77 77),Z3222,Z3222⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4995,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1521 32),Z5474,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2388 112),Z6266,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3460,(R (R (R Z7196 u52 52) u77 77) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z735,Z5109,Z735,Z735⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5600,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2720 113),Z6434,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3759,(R (R Z7398 u18 18) u77 77),Z3759,Z3759⟩⟩,⟨⟨Z1095,Z5231,Z1095,Z1095⟩,⟨Z2029,Z5791,Z2029,Z2029⟩,⟨Z3006,(R (R Z6668 u52 52) u116 116),Z3006,Z3006⟩,⟨Z4757,(R (R Z7557 u18 18) u54 54),Z4757,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4784,Z7629,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1142,Z5266,Z1142,Z1142⟩,⟨(R (R Z2107 u33 33) u57 57),Z5849,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R (R Z3078 u52 52) u58 58),Z6714,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨(R u67 Z332 67),Z4915,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1350,Z5390,Z1350,Z1350⟩,⟨(R u112 Z2287 112),Z6120,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7054 u18 18),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u67 Z546 67),Z5045,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1574 32),Z5520,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R Z6322 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3543,(R (R Z7259 u52 52) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5142,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5665,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2807,Z6570,Z2807,Z2807⟩,⟨Z3860,(R (R (R Z7462 u52 52) u77 77) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z152,Z4805,(R Z7795 u58 58),Z152⟩,⟨Z1187,Z5303,Z1187,Z1187⟩,⟨Z2172,Z5958,Z2172,Z2172⟩,⟨Z3135,(R Z6799 u18 18),Z3135,Z3135⟩⟩,⟨⟨Z379,Z4936,Z379,Z379⟩,⟨(R u32 Z1418 32),Z5421,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2327,Z6166,Z2327,Z2327⟩,⟨Z3385,(R (R (R Z7089 u18 18) u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z622,Z5069,Z622,Z622⟩,⟨(R u32 Z1639 32),Z5547,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2474 112),(R Z6354 u18 18),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3644,(R (R Z7304 u58 58) u77 77),Z3644,Z3644⟩⟩,⟨⟨(R u67 Z972 67),Z5166,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R Z1971 u98 98),Z5725,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2833,(R (R Z6606 u52 52) u116 116),Z2833,Z2833⟩,⟨Z3879,(R Z7503 u18 18),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4837,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1218 32),Z5330,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2219,Z6026,Z2219,Z2219⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z6887 u18 18),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z470,Z4969,Z470,Z470⟩,⟨(R u96 Z1457 96),Z5447,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2360 48),Z6218,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,(R Z7167 u58 58),Z3434,Z3434⟩⟩,⟨⟨Z678,Z5093,Z678,Z678⟩,⟨(R u34 Z1725 34),Z5576,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2613 113),Z6402,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3701,(R (R Z7337 u52 52) u116 116),Z3701,Z3701⟩⟩,⟨⟨Z1042,Z5201,Z1042,Z1042⟩,⟨Z2013,Z5764,Z2013,Z2013⟩,⟨(R Z2892 u116 116),(R Z6641 u58 58),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z4742,(R (R (R Z7540 u18 18) u52 52) u116 116),Z4742,Z4742⟩⟩⟩,⟨⟨⟨Z289,Z4875,Z289,Z289⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5362,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2247 48),(R (R Z6078 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3248,(R Z6945 u77 77),Z3248,Z3248⟩⟩,⟨⟨Z512,Z5007,Z512,Z512⟩,⟨(R u32 Z1531 32),Z5480,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),(R Z6274 u54 54),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,(R Z7200 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z739,Z5116,Z739,Z739⟩,⟨Z1799,Z5608,Z1799,Z1799⟩,⟨Z2762,Z6446,Z2762,Z2762⟩,⟨Z3763,(R (R (R (R Z7405 u18 18) u52 52) u77 77) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5242,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u48 Z2041 48),Z5816,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3030,(R Z6676 u54 54),Z3030,Z3030⟩,⟨Z4762,(R Z7562 u18 18),Z4762,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4790,(R (R Z7674 u52 52) u116 116),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1148,Z5272,Z1148,Z1148⟩,⟨(R (R Z2130 u97 97) u121 121),Z5859,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3101,(R Z6734 u18 18),Z3101,Z3101⟩⟩,⟨⟨(R Z350 u69 69),Z4923,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1382 u25 25),Z5396,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2304,Z6134,Z2304,Z2304⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨(R Z561 u73 73),Z5057,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1578 32),Z5525,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),(R (R Z6330 u54 54) u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3572,(R Z7269 u58 58),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5146,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5679,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2816,(R (R Z6578 u52 52) u116 116),Z2816,Z2816⟩,⟨Z3864,(R (R (R (R Z7476 u52 52) u58 58) u77 77) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z161,Z4813,(R (R (R Z7820 u52 52) u58 58) u116 116),Z161⟩,⟨(R Z1196 u95 95),Z5309,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2186 u98 98),(R Z5970 u77 77),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3151,(R (R Z6803 u18 18) u58 58),Z3151,Z3151⟩⟩,⟨⟨Z392,Z4943,Z392,Z392⟩,⟨(R u32 Z1425 32),Z5430,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2335,(R Z6178 u18 18),Z2335,Z2335⟩,⟨Z3394,(R Z7094 u18 18),Z3394,Z3394⟩⟩,⟨⟨Z630,Z5073,Z630,Z630⟩,⟨(R u96 Z1649 96),Z5554,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R Z6373 u18 18),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3651,(R Z7312 u18 18),Z3651,Z3651⟩⟩,⟨⟨(R Z1010 u18 18),Z5172,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1975 u98 98),Z5733,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2837,(R Z6612 u54 54),Z2837,Z2837⟩,⟨Z3883,(R Z7508 u18 18),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4843,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),Z5335,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2229,Z6036,Z2229,Z2229⟩,⟨Z3193,Z6899,Z3193,Z3193⟩⟩,⟨⟨Z477,Z4973,Z477,Z477⟩,⟨Z1476,Z5458,Z1476,Z1476⟩,⟨(R u48 Z2364 48),(R Z6237 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3443,Z7176,Z3443,Z3443⟩⟩,⟨⟨Z695,Z5100,Z695,Z695⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5585,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3708,(R Z7367 u58 58),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5212,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2018,Z5772,Z2018,Z2018⟩,⟨Z2991,Z6650,Z2991,Z2991⟩,⟨Z4746,(R (R Z7547 u18 18) u54 54),Z4746,Z4746⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4883,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5373,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u48 Z2254 48),Z6086,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3259 u95 95),(R Z6979 u58 58),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z519,Z5015,Z519,Z519⟩,⟨(R u32 Z1535 32),Z5487,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),Z6290,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3506,(R (R (R Z7209 u18 18) u52 52) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R Z771 u77 77) u95 95),Z5122,(R (R Z771 u77 77) u95 95),(R (R Z771 u77 77) u95 95)⟩,⟨Z1818,Z5616,Z1818,Z1818⟩,⟨Z2775,Z6462,Z2775,Z2775⟩,⟨Z3823,(R (R Z7409 u18 18) u77 77),Z3823,Z3823⟩⟩,⟨⟨Z1126,Z5250,Z1126,Z1126⟩,⟨(R u48 Z2050 48),Z5824,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3034,(R Z6685 u54 54),Z3034,Z3034⟩,⟨Z4769,(R Z7566 u18 18),Z4769,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4794,(R (R Z7679 u54 54) u58 58),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1164,Z5286,Z1164,Z1164⟩,⟨Z2136,Z5871,Z2136,Z2136⟩,⟨Z3108,(R (R Z6758 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z357,Z4928,Z357,Z357⟩,⟨(R u89 Z1389 89),Z5402,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2311,(R (R Z6148 u52 52) u116 116),Z2311,Z2311⟩,⟨Z3327,(R (R Z7068 u18 18) u77 77),Z3327,Z3327⟩⟩,⟨⟨Z591,Z5061,Z591,Z591⟩,⟨(R u32 Z1582 32),Z5535,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2464 48),(R (R Z6338 u58 58) u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3614,(R (R Z7279 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z941,Z5150,Z941,Z941⟩,⟨(R u34 Z1937 34),Z5693,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2821,Z6586,Z2821,Z2821⟩,⟨Z3871,(R Z7488 u77 77),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4819,(R (R (R Z7840 u52 52) u58 58) u116 116),(R u67 Z176 67)⟩,⟨Z1201,Z5317,Z1201,Z1201⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨Z3155,(R Z6815 u58 58),Z3155,Z3155⟩⟩,⟨⟨Z405,Z4951,Z405,Z405⟩,⟨(R u32 Z1432 32),Z5435,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2344 u77 77),Z6186,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3412,Z7103,Z3412,Z3412⟩⟩,⟨⟨Z637,Z5080,Z637,Z637⟩,⟨(R u96 Z1653 96),Z5561,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R (R Z6381 u18 18) u54 54),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3670,(R Z7316 u18 18),Z3670,Z3670⟩⟩,⟨⟨Z1017,Z5182,Z1017,Z1017⟩,⟨Z1990,Z5743,Z1990,Z1990⟩,⟨(R Z2865 u52 52),(R Z6620 u58 58),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z4733,(R Z7531 u18 18),Z4733,Z4733⟩⟩⟩,⟨⟨⟨Z247,Z4854,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5344,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2236,(R Z6046 u18 18),Z2236,Z2236⟩,⟨Z3207,(R (R Z6926 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z484,Z4984,Z484,Z484⟩,⟨(R u89 Z1499 89),Z5466,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2378 112),Z6257,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3452,(R (R Z7182 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z719 u77 77),Z5105,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1765,Z5591,Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R (R Z6426 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3719,(R (R Z7387 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R Z1090 u81 81),Z5225,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2025,Z5778,Z2025,Z2025⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6658 u52 52) u116 116),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z4752,(R (R (R Z7553 u18 18) u52 52) u116 116),Z4752,Z4752⟩⟩⟩,⟨⟨⟨Z308,Z4900,Z308,Z308⟩,⟨(R u89 Z1337 89),Z5378,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2261 48),Z6104,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3264,(R Z7013 u58 58),Z3264,Z3264⟩⟩,⟨⟨Z528,Z5021,Z528,Z528⟩,⟨(R u96 Z1549 96),Z5497,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),(R Z6298 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3519,(R Z7214 u18 18),Z3519,Z3519⟩⟩,⟨⟨(R Z775 u95 95),Z5132,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5624,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2782 u114 114),(R (R Z6470 u52 52) u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3829,(R (R Z7420 u58 58) u77 77),Z3829,Z3829⟩⟩,⟨⟨Z1131,Z5256,Z1131,Z1131⟩,⟨(R u112 Z2070 112),Z5828,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3045,Z6696,Z3045,Z3045⟩,⟨Z4774,(R (R Z7599 u52 52) u116 116),Z4774,Z4774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4779,(R (R Z7619 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z1139,Z5263,Z1139,Z1139⟩,⟨Z2084,Z5841,Z2084,Z2084⟩,⟨(R Z3051 u121 121),(R Z6706 u58 58),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z322 u3 3),Z4910,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 Z1342 89),Z5384,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2280 112),(R Z6114 u18 18),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7047 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u67 Z543 67),Z5030,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1560 96),Z5512,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),(R Z6316 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3530,(R (R Z7232 u52 52) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5139,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,Z5646,Z1873,Z1873⟩,⟨Z2795,(R Z6484 u58 58),Z2795,Z2795⟩,⟨Z3856,(R Z7433 u77 77),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4802,(R (R (R Z7782 u52 52) u54 54) u116 116),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1181,Z5293,Z1181,Z1181⟩,⟨Z2165,Z5951,Z2165,Z2165⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6793 u18 18),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z374,Z4933,Z374,Z374⟩,⟨(R Z1411 u95 95),Z5414,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2318,(R Z6158 u58 58),Z2318,Z2318⟩,⟨Z3337,(R Z7086 u18 18),Z3337,Z3337⟩⟩,⟨⟨Z616,Z5066,Z616,Z616⟩,⟨(R u32 Z1636 32),Z5542,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R Z6349 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,(R Z7295 u77 77),Z3619,Z3619⟩⟩,⟨⟨Z967,Z5159,Z967,Z967⟩,⟨Z1959,Z5718,Z1959,Z1959⟩,⟨Z2830,Z6602,Z2830,Z2830⟩,⟨Z3876,(R (R Z7498 u18 18) u58 58),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4831,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1212 32),Z5326,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2214,(R Z6012 u54 54),Z2214,Z2214⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R (R Z6871 u52 52) u58 58) u116 116),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z421 1),Z4959,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1450 96),Z5444,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),(R (R Z6210 u52 52) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3428,(R Z7155 u58 58),Z3428,Z3428⟩⟩,⟨⟨Z671,Z5089,Z671,Z671⟩,⟨(R u96 (R Z1658 u95 95) 96),Z5571,(R u96 (R Z1658 u95 95) 96),(R u96 (R Z1658 u95 95) 96)⟩,⟨(R u113 Z2511 113),(R (R Z6390 u18 18) u58 58),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3686,(R Z7327 u54 54),Z3686,Z3686⟩⟩,⟨⟨(R Z1037 u116 116),Z5189,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2004,Z5749,Z2004,Z2004⟩,⟨(R Z2887 u116 116),(R (R Z6632 u52 52) u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩,⟨Z4738,(R Z7537 u18 18),Z4738,Z4738⟩⟩⟩,⟨⟨⟨Z267,Z4867,Z267,Z267⟩,⟨Z1250,Z5354,Z1250,Z1250⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨Z3234,(R Z6939 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4996,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1522 32),Z5475,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2389 112),Z6268,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3462,(R (R Z7197 u54 54) u77 77),Z3462,Z3462⟩⟩,⟨⟨Z736,Z5111,Z736,Z736⟩,⟨Z1796,Z5601,Z1796,Z1796⟩,⟨(R u113 Z2724 113),Z6436,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3760,(R (R Z7402 u18 18) u77 77),Z3760,Z3760⟩⟩,⟨⟨(R Z1116 u18 18),Z5234,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R u48 Z2032 48),Z5797,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,(R (R Z6670 u52 52) u116 116),Z3009,Z3009⟩,⟨Z4758,(R (R (R Z7558 u18 18) u54 54) u58 58),Z4758,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4785,(R Z7657 u58 58),(R u1 Z40 1)⟩,⟨Z1143,Z5267,Z1143,Z1143⟩,⟨(R (R Z2108 u33 33) u57 57),Z5854,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3081,(R Z6717 u18 18),Z3081,Z3081⟩⟩,⟨⟨(R u67 Z333 67),Z4916,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1353,Z5392,Z1353,Z1353⟩,⟨Z2292,Z6122,Z2292,Z2292⟩,⟨Z3317,Z7055,Z3317,Z3317⟩⟩,⟨⟨(R u67 Z547 67),Z5046,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1575 32),Z5522,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R Z6324 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,(R Z7262 u58 58),Z3564,Z3564⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5143,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1899,Z5666,Z1899,Z1899⟩,⟨(R (R Z2810 u51 51) u53 53),Z6572,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3861,(R (R Z7465 u58 58) u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z158,Z4806,(R (R (R Z7803 u52 52) u54 54) u116 116),Z158⟩,⟨Z1190,Z5304,Z1190,Z1190⟩,⟨Z2178,Z5960,Z2178,Z2178⟩,⟨Z3141,(R (R (R Z6800 u18 18) u52 52) u116 116),Z3141,Z3141⟩⟩,⟨⟨Z380,Z4938,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5422,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2329,Z6170,Z2329,Z2329⟩,⟨Z3386,(R (R Z7090 u18 18) u54 54),Z3386,Z3386⟩⟩,⟨⟨Z624,Z5070,Z624,Z624⟩,⟨(R u32 Z1640 32),Z5550,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2475 112),(R Z6366 u18 18),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3645,(R Z7307 u18 18),Z3645,Z3645⟩⟩,⟨⟨Z980,Z5167,Z980,Z980⟩,⟨(R Z1972 u98 98),Z5727,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2834,(R (R Z6608 u52 52) u116 116),Z2834,Z2834⟩,⟨Z3880,(R Z7504 u18 18),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4839,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z5331,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2226,Z6030,Z2226,Z2226⟩,⟨Z3189,Z6889,Z3189,Z3189⟩⟩,⟨⟨Z471,Z4970,Z471,Z471⟩,⟨(R u96 Z1458 96),Z5455,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2361 48),Z6230,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,(R Z7171 u58 58),Z3436,Z3436⟩⟩,⟨⟨Z679,Z5095,Z679,Z679⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5579,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u113 Z2614 113),Z6404,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3703,Z7339,Z3703,Z3703⟩⟩,⟨⟨Z1044,Z5202,Z1044,Z1044⟩,⟨Z2014,Z5767,Z2014,Z2014⟩,⟨Z2984,(R Z6644 u58 58),Z2984,Z2984⟩,⟨Z4743,(R (R Z7541 u18 18) u54 54),Z4743,Z4743⟩⟩⟩,⟨⟨⟨Z293,Z4876,Z293,Z293⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5364,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2248 48),(R (R Z6080 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3249,(R (R (R Z6953 u18 18) u52 52) u116 116),Z3249,Z3249⟩⟩,⟨⟨Z513,Z5012,Z513,Z513⟩,⟨(R u32 Z1532 32),Z5481,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),(R Z6276 u54 54),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z7201 u77 77),Z3501,Z3501⟩⟩,⟨⟨Z740,Z5117,Z740,Z740⟩,⟨Z1808,Z5609,Z1808,Z1808⟩,⟨Z2768,Z6448,Z2768,Z2768⟩,⟨Z3764,(R (R (R Z7406 u18 18) u54 54) u77 77),Z3764,Z3764⟩⟩,⟨⟨Z1122,Z5247,Z1122,Z1122⟩,⟨(R u48 Z2045 48),Z5818,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3031,(R (R Z6680 u54 54) u58 58),Z3031,Z3031⟩,⟨Z4763,(R Z7563 u18 18),Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4791,(R (R (R Z7675 u52 52) u58 58) u116 116),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1151,Z5277,Z1151,Z1151⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5864,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3103 u116 116),(R (R Z6742 u52 52) u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z353,Z4924,Z353,Z353⟩,⟨(R Z1383 u25 25),Z5397,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2305,Z6138,Z2305,Z2305⟩,⟨Z3323,Z7061,Z3323,Z3323⟩⟩,⟨⟨Z567,Z5058,Z567,Z567⟩,⟨(R u32 Z1579 32),Z5526,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2460 48),(R (R Z6332 u54 54) u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3575,Z7274,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5147,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5681,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2818,(R (R Z6580 u52 52) u116 116),Z2818,Z2818⟩,⟨Z3866,(R (R Z7483 u58 58) u77 77),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4816,(R Z7827 u58 58),(R u67 Z172 67)⟩,⟨(R Z1198 u95 95),Z5312,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R Z2187 u98 98),(R Z5974 u18 18),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3152 u121 121),(R Z6804 u18 18),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z401,Z4944,Z401,Z401⟩,⟨(R u32 Z1426 32),Z5432,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,(R Z6180 u18 18),Z2338,Z2338⟩,⟨Z3395,Z7098,Z3395,Z3395⟩⟩,⟨⟨Z631,Z5077,Z631,Z631⟩,⟨(R u96 Z1650 96),Z5558,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z6377 u18 18) u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3663,(R Z7313 u18 18),Z3663,Z3663⟩⟩,⟨⟨(R Z1014 u52 52),Z5173,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1976 u98 98),Z5738,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2838,Z6614,Z2838,Z2838⟩,⟨Z3884,(R (R Z7509 u18 18) u58 58),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4848,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 Z1235 96),Z5339,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2230,Z6040,Z2230,Z2230⟩,⟨Z3201,(R Z6903 u18 18),Z3201,Z3201⟩⟩,⟨⟨Z478,Z4978,Z478,Z478⟩,⟨Z1482,Z5459,Z1482,Z1482⟩,⟨(R u112 Z2375 112),(R Z6238 u18 18),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3445,Z7179,Z3445,Z3445⟩⟩,⟨⟨Z697,Z5101,Z697,Z697⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5586,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R Z2626 u116 116),Z6418,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3710,Z7379,Z3710,Z3710⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5213,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2019,Z5773,Z2019,Z2019⟩,⟨(R (R Z2993 u114 114) u121 121),Z6652,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z4749,(R Z7548 u18 18),Z4749,Z4749⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4887,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5374,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u48 Z2255 48),(R Z6092 u58 58),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3260 u95 95),(R (R Z7003 u52 52) u116 116),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z522,Z5017,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5488,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z6292,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3509,(R Z7211 u18 18),Z3509,Z3509⟩⟩,⟨⟨(R Z772 u77 77),Z5127,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u34 Z1822 34),Z5617,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2776,Z6466,Z2776,Z2776⟩,⟨Z3825,(R (R Z7410 u18 18) u77 77),Z3825,Z3825⟩⟩,⟨⟨Z1127,Z5251,Z1127,Z1127⟩,⟨(R u112 Z2058 112),Z5825,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,(R Z6686 u54 54),Z3035,Z3035⟩,⟨Z4770,Z7571,Z4770,Z4770⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4797,(R Z7680 u54 54),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1167,Z5287,Z1167,Z1167⟩,⟨Z2140,Z5883,Z2140,Z2140⟩,⟨Z3109,(R Z6765 u18 18),Z3109,Z3109⟩⟩,⟨⟨Z359,Z4929,Z359,Z359⟩,⟨(R u89 Z1390 89),Z5404,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2312,(R Z6149 u54 54),Z2312,Z2312⟩,⟨Z3328,(R Z7070 u77 77),Z3328,Z3328⟩⟩,⟨⟨Z593,Z5062,Z593,Z593⟩,⟨(R u32 Z1628 32),Z5537,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),(R (R Z6340 u58 58) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3615,(R (R (R Z7280 u52 52) u58 58) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5151,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1948 u54 54),Z5697,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2822,Z6588,Z2822,Z2822⟩,⟨Z3872,(R Z7489 u18 18),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4821,(R (R (R Z7841 u52 52) u58 58) u116 116),(R u67 Z177 67)⟩,⟨(R u32 Z1203 32),Z5318,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2204,Z5998,Z2204,Z2204⟩,⟨(R Z3156 u121 121),Z6817,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4952,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1440 96),Z5436,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2345 u77 77),Z6188,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3417,(R (R Z7112 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z639,Z5081,Z639,Z639⟩,⟨(R u96 Z1654 96),Z5563,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R (R Z6382 u18 18) u54 54),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,(R (R Z7317 u18 18) u58 58),Z3672,Z3672⟩⟩,⟨⟨Z1018,Z5183,Z1018,Z1018⟩,⟨Z1993,Z5744,Z1993,Z1993⟩,⟨(R (R Z2866 u52 52) u54 54),Z6622,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,⟨Z4734,(R Z7532 u18 18),Z4734,Z4734⟩⟩⟩,⟨⟨⟨Z258,Z4859,Z258,Z258⟩,⟨(R u96 Z1242 96),Z5345,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2237,(R Z6048 u18 18),Z2237,Z2237⟩,⟨Z3208,Z6928,Z3208,Z3208⟩⟩,⟨⟨Z497,Z4992,Z497,Z497⟩,⟨(R u89 Z1510 89),Z5467,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2385 112),Z6258,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3454,Z7184,Z3454,Z3454⟩⟩,⟨⟨(R Z720 u77 77),Z5106,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1770,Z5597,Z1770,Z1770⟩,⟨(R u113 Z2714 113),(R (R Z6428 u52 52) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3735,(R (R Z7389 u54 54) u58 58),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5227,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2026,Z5782,Z2026,Z2026⟩,⟨(R Z2998 u114 114),(R (R Z6660 u52 52) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4753,(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),Z4753,Z4753⟩⟩⟩,⟨⟨⟨Z309,Z4903,Z309,Z309⟩,⟨(R u89 Z1338 89),Z5380,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2269 112),Z6106,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7024 u52 52) u58 58) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z531,Z5023,Z531,Z531⟩,⟨(R u96 Z1556 96),Z5498,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),(R Z6300 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3521,Z7220,Z3521,Z3521⟩⟩,⟨⟨Z777,Z5133,Z777,Z777⟩,⟨(R (R Z1868 u98 98) u116 116),Z5625,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2783 u114 114),(R (R Z6472 u52 52) u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3830,(R Z7422 u77 77),Z3830,Z3830⟩⟩,⟨⟨Z1133,Z5259,Z1133,Z1133⟩,⟨(R u112 Z2071 112),Z5829,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3046 u121 121),Z6698,(R Z3046 u121 121),(R Z3046 u121 121)⟩,⟨Z4775,(R (R Z7606 u52 52) u116 116),Z4775,Z4775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z4781,(R (R (R Z7620 u52 52) u58 58) u116 116),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1140,Z5264,Z1140,Z1140⟩,⟨(R (R Z2104 u33 33) u57 57),Z5842,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3075 u58 58),(R Z6707 u58 58),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z323 u3 3),Z4911,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 Z1343 89),Z5385,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u112 Z2281 112),(R Z6116 u18 18),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7049,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z544,Z5036,Z544,Z544⟩,⟨(R u96 Z1561 96),Z5514,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R Z6318 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3531,(R Z7235 u58 58),Z3531,Z3531⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5140,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5649,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2796,Z6488,Z2796,Z2796⟩,⟨Z3858,(R (R (R Z7455 u52 52) u77 77) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4803,(R (R Z7783 u52 52) u116 116),(R u67 Z139 67)⟩,⟨Z1184,Z5298,Z1184,Z1184⟩,⟨Z2166,Z5954,Z2166,Z2166⟩,⟨Z3133,(R Z6797 u18 18),Z3133,Z3133⟩⟩,⟨⟨Z377,Z4934,Z377,Z377⟩,⟨Z1413,Z5418,Z1413,Z1413⟩,⟨Z2319,(R Z6160 u58 58),Z2319,Z2319⟩,⟨Z3339,(R Z7087 u18 18),Z3339,Z3339⟩⟩,⟨⟨Z617,Z5067,Z617,Z617⟩,⟨(R u32 Z1637 32),Z5543,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2472 112),(R Z6350 u18 18),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3620,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z969,Z5160,Z969,Z969⟩,⟨Z1960,Z5720,Z1960,Z1960⟩,⟨Z2831,Z6603,Z2831,Z2831⟩,⟨Z3877,(R Z7499 u18 18),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1215 32),Z5327,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2217,Z6014,Z2217,Z2217⟩,⟨(R Z3181 u58 58),(R Z6878 u58 58),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u1 Z424 1),Z4960,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1451 96),Z5445,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2352 48),(R (R Z6212 u52 52) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3432,(R (R (R Z7158 u52 52) u54 54) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z676,Z5091,Z676,Z676⟩,⟨(R u34 Z1723 34),Z5573,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z6398 u18 18),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3688,Z7328,Z3688,Z3688⟩⟩,⟨⟨(R Z1040 u116 116),Z5192,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2006,Z5754,Z2006,Z2006⟩,⟨Z2890,(R Z6636 u54 54),Z2890,Z2890⟩,⟨Z4739,(R Z7538 u18 18),Z4739,Z4739⟩⟩⟩,⟨⟨⟨Z287,Z4868,Z287,Z287⟩,⟨(R u89 Z1281 89),Z5356,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3235,(R (R (R Z6940 u52 52) u77 77) u116 116),Z3235,Z3235⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5000,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1523 32),Z5476,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2390 112),(R (R Z6270 u52 52) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3465,(R Z7198 u77 77),Z3465,Z3465⟩⟩,⟨⟨Z737,Z5113,Z737,Z737⟩,⟨Z1797,Z5603,Z1797,Z1797⟩,⟨(R u113 Z2725 113),(R Z6437 u58 58),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3761,(R (R Z7403 u18 18) u77 77),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1117 u18 18) u54 54),Z5236,(R (R Z1117 u18 18) u54 54),(R (R Z1117 u18 18) u54 54)⟩,⟨(R u48 Z2035 48),Z5801,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,(R (R Z6672 u52 52) u116 116),Z3018,Z3018⟩,⟨Z4760,(R (R Z7559 u18 18) u54 54),Z4760,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4786,(R (R Z7661 u52 52) u116 116),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1145,Z5269,Z1145,Z1145⟩,⟨(R (R Z2109 u33 33) u57 57),Z5855,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z3099 u116 116),(R (R Z6725 u52 52) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z336,Z4921,Z336,Z336⟩,⟨Z1360,Z5393,Z1360,Z1360⟩,⟨Z2295,Z6124,Z2295,Z2295⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩,⟨⟨Z548,Z5053,Z548,Z548⟩,⟨(R u32 Z1576 32),Z5523,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2453,(R (R (R Z6326 u52 52) u77 77) u116 116),Z2453,Z2453⟩,⟨Z3566,Z7264,Z3566,Z3566⟩⟩,⟨⟨Z920,Z5144,Z920,Z920⟩,⟨(R Z1918 u97 97),Z5671,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6574,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3862,(R (R Z7471 u58 58) u77 77),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z159,Z4807,(R (R (R Z7805 u52 52) u58 58) u116 116),Z159⟩,⟨Z1193,Z5305,Z1193,Z1193⟩,⟨(R Z2183 u98 98),Z5962,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3145,(R (R Z6801 u18 18) u54 54),Z3145,Z3145⟩⟩,⟨⟨Z382,Z4940,Z382,Z382⟩,⟨(R u32 Z1420 32),Z5423,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2332,(R Z6174 u77 77),Z2332,Z2332⟩,⟨Z3388,(R (R Z7092 u18 18) u58 58),Z3388,Z3388⟩⟩,⟨⟨Z625,Z5071,Z625,Z625⟩,⟨(R u32 Z1642 32),Z5551,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2476 112),(R Z6369 u18 18),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3647,(R Z7308 u18 18),Z3647,Z3647⟩⟩,⟨⟨(R Z984 u81 81),Z5170,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1973 u98 98),Z5730,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2835,(R Z6609 u54 54),Z2835,Z2835⟩,⟨Z3881,(R Z7505 u18 18),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4840,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z5332,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2227,Z6032,Z2227,Z2227⟩,⟨Z3191,Z6897,Z3191,Z3191⟩⟩,⟨⟨Z472,Z4971,Z472,Z472⟩,⟨Z1466,Z5456,Z1466,Z1466⟩,⟨(R u48 Z2362 48),(R Z6234 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,(R Z7174 u18 18),Z3437,Z3437⟩⟩,⟨⟨Z680,Z5096,Z680,Z680⟩,⟨(R u34 Z1727 34),Z5580,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2615 113),Z6413,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3704,(R Z7340 u58 58),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5203,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2015,Z5768,Z2015,Z2015⟩,⟨Z2985,Z6646,Z2985,Z2985⟩,⟨Z4744,(R Z7545 u18 18),Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4877,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5365,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2249 48),(R Z6081 u54 54),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3251,(R (R Z6956 u18 18) u58 58),Z3251,Z3251⟩⟩,⟨⟨Z515,Z5013,Z515,Z515⟩,⟨(R u32 Z1533 32),Z5482,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R Z6284 u58 58),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,(R Z7202 u18 18),Z3503,Z3503⟩⟩,⟨⟨Z746,Z5118,Z746,Z746⟩,⟨(R u67 Z1811 67),Z5610,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨Z2770,Z6458,Z2770,Z2770⟩,⟨Z3820,(R (R Z7407 u18 18) u77 77),Z3820,Z3820⟩⟩,⟨⟨Z1124,Z5248,Z1124,Z1124⟩,⟨(R u48 Z2047 48),Z5822,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,(R Z6682 u54 54),Z3032,Z3032⟩,⟨Z4767,(R (R Z7564 u18 18) u58 58),Z4767,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4792,(R (R Z7676 u52 52) u116 116),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1160,Z5280,Z1160,Z1160⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5865,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z3104 u116 116),(R Z6750 u18 18),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z354,Z4926,Z354,Z354⟩,⟨Z1385,Z5398,Z1385,Z1385⟩,⟨Z2308,Z6142,Z2308,Z2308⟩,⟨Z3325,(R (R Z7062 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z588,Z5059,Z588,Z588⟩,⟨(R u32 Z1580 32),Z5529,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R Z6334 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3578,(R Z7275 u58 58),Z3578,Z3578⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5148,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨Z2819,(R Z6582 u54 54),Z2819,Z2819⟩,⟨Z3868,(R Z7484 u77 77),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4817,(R (R (R (R Z7834 u52 52) u54 54) u58 58) u116 116),(R u67 Z173 67)⟩,⟨(R Z1199 u95 95),Z5313,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R Z2188 u98 98),Z5978,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3153 u121 121),(R Z6805 u18 18),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z403,Z4945,Z403,Z403⟩,⟨(R u32 Z1430 32),Z5433,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2342,Z6182,Z2342,Z2342⟩,⟨Z3397,Z7100,Z3397,Z3397⟩⟩,⟨⟨Z633,Z5078,Z633,Z633⟩,⟨(R u96 Z1651 96),Z5559,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z6378 u18 18) u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3665,(R (R (R Z7314 u18 18) u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5178,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨Z2839,Z6616,Z2839,Z2839⟩,⟨Z3885,(R Z7510 u18 18),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4850,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1236 96),Z5342,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2231,(R Z6042 u77 77),Z2231,Z2231⟩,⟨Z3202,(R Z6914 u58 58),Z3202,Z3202⟩⟩,⟨⟨Z480,Z4981,Z480,Z480⟩,⟨Z1486,Z5464,Z1486,Z1486⟩,⟨(R u112 Z2376 112),Z6244,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3446,Z7180,Z3446,Z3446⟩⟩,⟨⟨Z715,Z5103,Z715,Z715⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5588,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u113 Z2708 113),Z6420,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3715,(R (R (R Z7385 u52 52) u58 58) u116 116),Z3715,Z3715⟩⟩,⟨⟨Z1070,Z5215,Z1070,Z1070⟩,⟨Z2022,Z5774,Z2022,Z2022⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R Z6654 u52 52) u54 54) u116 116),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z4750,(R Z7551 u18 18),Z4750,Z4750⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4888,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1335 89),Z5375,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2259 48),Z6098,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3261 u95 95),Z7005,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z524,Z5019,Z524,Z524⟩,⟨(R u96 Z1547 96),Z5489,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R (R Z6293 u18 18) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,(R (R Z7212 u18 18) u58 58),Z3510,Z3510⟩⟩,⟨⟨(R (R Z773 u77 77) u95 95),Z5129,(R (R Z773 u77 77) u95 95),(R (R Z773 u77 77) u95 95)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5618,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2780,Z6468,Z2780,Z2780⟩,⟨Z3827,(R Z7411 u77 77),Z3827,Z3827⟩⟩,⟨⟨Z1128,Z5252,Z1128,Z1128⟩,⟨(R u112 Z2064 112),Z5826,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3042,(R Z6688 u54 54),Z3042,Z3042⟩,⟨Z4771,(R (R Z7572 u52 52) u116 116),Z4771,Z4771⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4798,Z7683,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1173,Z5288,Z1173,Z1173⟩,⟨Z2143,Z5887,Z2143,Z2143⟩,⟨Z3115,(R (R Z6773 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z360,Z4930,Z360,Z360⟩,⟨(R u89 Z1400 89),Z5406,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2313,(R Z6152 u54 54),Z2313,Z2313⟩,⟨Z3331,(R (R Z7079 u58 58) u77 77),Z3331,Z3331⟩⟩,⟨⟨Z612,Z5063,Z612,Z612⟩,⟨(R u32 Z1629 32),Z5538,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),(R Z6342 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3616,(R (R Z7281 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5153,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1953,Z5704,Z1953,Z1953⟩,⟨Z2823,Z6594,Z2823,Z2823⟩,⟨Z3873,(R Z7492 u18 18),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z184,Z4822,(R (R Z7847 u54 54) u58 58),Z184⟩,⟨(R u32 Z1206 32),Z5319,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2205,Z6002,Z2205,Z2205⟩,⟨(R Z3157 u121 121),(R Z6826 u58 58),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4953,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 Z1444 96),Z5438,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2348,Z6198,Z2348,Z2348⟩,⟨Z3424,Z7114,Z3424,Z3424⟩⟩,⟨⟨Z640,Z5082,Z640,Z640⟩,⟨(R u96 Z1655 96),Z5564,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),(R (R Z6384 u18 18) u54 54),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3675,(R Z7318 u18 18),Z3675,Z3675⟩⟩,⟨⟨Z1027,Z5184,Z1027,Z1027⟩,⟨Z1996,Z5745,Z1996,Z1996⟩,⟨Z2870,Z6626,Z2870,Z2870⟩,⟨Z4735,(R (R (R Z7533 u18 18) u52 52) u116 116),Z4735,Z4735⟩⟩⟩,⟨⟨⟨Z261,Z4860,Z261,Z261⟩,⟨(R u96 Z1244 96),Z5346,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨Z3210,(R (R Z6932 u18 18) u77 77),Z3210,Z3210⟩⟩,⟨⟨Z498,Z4993,Z498,Z498⟩,⟨(R (R Z1516 u77 77) u95 95),Z5472,(R (R Z1516 u77 77) u95 95),(R (R Z1516 u77 77) u95 95)⟩,⟨(R u112 Z2386 112),Z6260,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3455,(R Z7185 u58 58),Z3455,Z3455⟩⟩,⟨⟨(R Z721 u77 77),Z5107,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5598,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2718 113),(R Z6430 u54 54),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3756,(R Z7392 u58 58),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5228,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2027,Z5785,Z2027,Z2027⟩,⟨Z2999,(R (R (R Z6662 u52 52) u58 58) u116 116),Z2999,Z2999⟩,⟨Z4754,(R (R (R Z7555 u18 18) u52 52) u116 116),Z4754,Z4754⟩⟩⟩,⟨⟨⟨Z310,Z4904,Z310,Z310⟩,⟨(R u89 Z1339 89),Z5381,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2274 112),Z6108,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7031 u58 58),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z533 u3 3),Z5024,(R Z533 u3 3),(R Z533 u3 3)⟩,⟨(R u96 Z1557 96),Z5502,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R Z6302 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3524,(R Z7224 u58 58),Z3524,Z3524⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5136,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1869 u116 116),Z5627,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2785 u114 114),(R Z6474 u54 54),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3831,(R (R (R Z7428 u52 52) u77 77) u116 116),Z3831,Z3831⟩⟩,⟨⟨Z1134,Z5260,Z1134,Z1134⟩,⟨(R u112 Z2076 112),Z5830,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3047 u121 121),Z6700,(R Z3047 u121 121),(R Z3047 u121 121)⟩,⟨Z4776,Z7614,Z4776,Z4776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4782,(R (R Z7622 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z1141,Z5265,Z1141,Z1141⟩,⟨(R Z2105 u33 33),Z5846,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z3077 u52 52),Z6712,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z326 u3 3),Z4912,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1347,Z5389,Z1347,Z1347⟩,⟨(R u112 Z2285 112),Z6118,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7050 u58 58),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z545,Z5041,Z545,Z545⟩,⟨(R u32 Z1573 32),Z5516,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),(R Z6320 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3533,Z7258,Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5141,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5658,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2797,Z6492,Z2797,Z2797⟩,⟨Z3859,(R (R Z7458 u58 58) u77 77),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,Z4804,(R (R (R Z7784 u52 52) u58 58) u116 116),Z141⟩,⟨Z1186,Z5301,Z1186,Z1186⟩,⟨Z2168,Z5956,Z2168,Z2168⟩,⟨Z3134,(R Z6798 u18 18),Z3134,Z3134⟩⟩,⟨⟨Z378,Z4935,Z378,Z378⟩,⟨(R u32 Z1414 32),Z5420,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2326,Z6164,Z2326,Z2326⟩,⟨Z3384,(R Z7088 u18 18),Z3384,Z3384⟩⟩,⟨⟨Z621,Z5068,Z621,Z621⟩,⟨(R u32 Z1638 32),Z5544,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2473 112),(R Z6351 u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3641,(R Z7303 u77 77),Z3641,Z3641⟩⟩,⟨⟨Z971,Z5164,Z971,Z971⟩,⟨Z1970,Z5724,Z1970,Z1970⟩,⟨Z2832,Z6604,Z2832,Z2832⟩,⟨Z3878,(R Z7500 u18 18),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4833,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1216 32),Z5328,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2218,Z6024,Z2218,Z2218⟩,⟨(R Z3182 u54 54),(R Z6886 u77 77),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z459,Z4967,Z459,Z459⟩,⟨(R u96 Z1452 96),Z5446,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2359 48),(R Z6214 u54 54),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3433,(R (R (R Z7160 u52 52) u58 58) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z677,Z5092,Z677,Z677⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5574,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u113 Z2612 113),(R Z6400 u18 18),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3699,Z7336,Z3699,Z3699⟩⟩,⟨⟨(R Z1041 u116 116),Z5196,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2007,Z5760,Z2007,Z2007⟩,⟨(R Z2891 u116 116),Z6640,(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z4741,(R Z7539 u18 18),Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z288,Z4871,Z288,Z288⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5357,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2243 48),Z6076,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3236,(R (R Z6943 u58 58) u77 77),Z3236,Z3236⟩⟩,⟨⟨(R Z511 u66 66),Z5001,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1530 32),Z5477,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2401,(R (R Z6272 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3467,(R (R Z7199 u58 58) u77 77),Z3467,Z3467⟩⟩,⟨⟨Z738,Z5114,Z738,Z738⟩,⟨(R u67 Z1798 67),Z5607,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2726 113),Z6442,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3762,(R (R Z7404 u18 18) u77 77),Z3762,Z3762⟩⟩,⟨⟨(R Z1119 u54 54),Z5239,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2039 48),Z5810,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6673 u54 54),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4761,(R (R Z7560 u18 18) u54 54),Z4761,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4789,(R Z7670 u58 58),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1147,Z5271,Z1147,Z1147⟩,⟨Z2110,Z5856,Z2110,Z2110⟩,⟨(R Z3100 u116 116),Z6727,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u67 Z345 67),Z4922,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1380,Z5395,Z1380,Z1380⟩,⟨Z2300,Z6133,Z2300,Z2300⟩,⟨Z3320,Z7059,Z3320,Z3320⟩⟩,⟨⟨Z557,Z5056,Z557,Z557⟩,⟨(R u32 Z1577 32),Z5524,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z6328 u52 52) u77 77) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3568,Z7265,Z3568,Z3568⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5145,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5673,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2815,Z6576,Z2815,Z2815⟩,⟨Z3863,(R (R (R (R Z7474 u52 52) u54 54) u77 77) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z160,Z4812,(R Z7816 u58 58),Z160⟩,⟨(R Z1195 u95 95),Z5306,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2184 u98 98),Z5966,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3147,(R Z6802 u18 18),Z3147,Z3147⟩⟩,⟨⟨Z391,Z4942,Z391,Z391⟩,⟨(R u32 Z1424 32),Z5424,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2333,(R Z6176 u77 77),Z2333,Z2333⟩,⟨Z3393,(R Z7093 u18 18),Z3393,Z3393⟩⟩,⟨⟨Z628,Z5072,Z628,Z628⟩,⟨(R u96 Z1648 96),Z5552,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R Z6370 u18 18),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3649,(R Z7311 u18 18),Z3649,Z3649⟩⟩,⟨⟨Z989,Z5171,Z989,Z989⟩,⟨Z1974,Z5731,Z1974,Z1974⟩,⟨Z2836,(R Z6610 u54 54),Z2836,Z2836⟩,⟨Z3882,(R (R (R Z7506 u18 18) u52 52) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4842,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1229 96),Z5333,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2228,Z6034,Z2228,Z2228⟩,⟨Z3192,(R Z6898 u58 58),Z3192,Z3192⟩⟩,⟨⟨Z475,Z4972,Z475,Z475⟩,⟨Z1474,Z5457,Z1474,Z1474⟩,⟨(R u48 Z2363 48),(R Z6236 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3439,Z7175,Z3439,Z3439⟩⟩,⟨⟨Z694,Z5097,Z694,Z694⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5583,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u113 Z2616 113),Z6414,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3706,Z7362,Z3706,Z3706⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5211,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2017,Z5770,Z2017,Z2017⟩,⟨Z2988,Z6649,Z2988,Z2988⟩,⟨Z4745,(R (R (R Z7546 u18 18) u52 52) u116 116),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4878,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1307,Z5368,Z1307,Z1307⟩,⟨(R u48 Z2253 48),(R Z6082 u54 54),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3258,Z6974,Z3258,Z3258⟩⟩,⟨⟨Z518,Z5014,Z518,Z518⟩,⟨(R u32 Z1534 32),Z5483,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),Z6286,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R Z7206 u18 18),Z3505,Z3505⟩⟩,⟨⟨Z749,Z5120,Z749,Z749⟩,⟨(R Z1812 u97 97),Z5611,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2774,Z6460,Z2774,Z2774⟩,⟨Z3821,(R (R (R Z7408 u18 18) u58 58) u77 77),Z3821,Z3821⟩⟩,⟨⟨Z1125,Z5249,Z1125,Z1125⟩,⟨(R u48 Z2048 48),Z5823,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3033,(R Z6684 u54 54),Z3033,Z3033⟩,⟨Z4768,(R (R Z7565 u18 18) u58 58),Z4768,Z4768⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4793,(R Z7678 u54 54),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1161,Z5285,Z1161,Z1161⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5870,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3105,Z6755,Z3105,Z3105⟩⟩,⟨⟨Z356,Z4927,Z356,Z356⟩,⟨(R u89 Z1388 89),Z5401,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2310,(R (R Z6146 u52 52) u116 116),Z2310,Z2310⟩,⟨Z3326,Z7064,Z3326,Z3326⟩⟩,⟨⟨Z590,Z5060,Z590,Z590⟩,⟨(R u32 Z1581 32),Z5531,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2462 48),(R Z6336 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3613,(R (R (R Z7278 u52 52) u54 54) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z936,Z5149,Z936,Z936⟩,⟨(R u34 Z1931 34),Z5692,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2820,(R Z6584 u54 54),Z2820,Z2820⟩,⟨Z3869,(R (R Z7486 u58 58) u77 77),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4818,(R (R (R Z7837 u52 52) u58 58) u116 116),(R u67 Z175 67)⟩,⟨(R Z1200 u95 95),Z5316,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R Z3154 u121 121),Z6814,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z404,Z4946,Z404,Z404⟩,⟨(R u32 Z1431 32),Z5434,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2343 u77 77),Z6184,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3399,(R (R Z7101 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z634,Z5079,Z634,Z634⟩,⟨(R u96 Z1652 96),Z5560,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z6380 u18 18) u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3668,(R (R Z7315 u18 18) u54 54),Z3668,Z3668⟩⟩,⟨⟨Z1016,Z5181,Z1016,Z1016⟩,⟨Z1989,Z5742,Z1989,Z1989⟩,⟨Z2840,(R Z6618 u58 58),Z2840,Z2840⟩,⟨Z3886,(R Z7511 u18 18),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4851,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1238 96),Z5343,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2235,(R Z6044 u77 77),Z2235,Z2235⟩,⟨Z3206,(R Z6918 u18 18),Z3206,Z3206⟩⟩,⟨⟨Z483,Z4982,Z483,Z483⟩,⟨(R u89 Z1497 89),Z5465,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2377 112),Z6246,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3447,Z7181,Z3447,Z3447⟩⟩,⟨⟨(R Z718 u77 77),Z5104,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5589,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2712 113),Z6424,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3716,(R (R Z7386 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z1083,Z5217,Z1083,Z1083⟩,⟨Z2024,Z5777,Z2024,Z2024⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z6656 u52 52) u54 54) u116 116),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z4751,(R (R (R (R Z7552 u18 18) u52 52) u54 54) u116 116),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z300,Z4892,Z300,Z300⟩,⟨(R u89 Z1336 89),Z5376,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u48 Z2260 48),Z6102,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3262 u95 95),(R Z7011 u54 54),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z525,Z5020,Z525,Z525⟩,⟨(R u96 Z1548 96),Z5493,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),(R (R Z6294 u18 18) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3512,(R Z7213 u18 18),Z3512,Z3512⟩⟩,⟨⟨(R (R Z774 u77 77) u95 95),Z5131,(R (R Z774 u77 77) u95 95),(R (R Z774 u77 77) u95 95)⟩,⟨(R Z1866 u98 98),Z5620,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2781 u114 114),(R (R Z6469 u52 52) u116 116),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3828,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3828,Z3828⟩⟩,⟨⟨Z1129,Z5253,Z1129,Z1129⟩,⟨(R u112 Z2065 112),Z5827,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3043,(R Z6692 u58 58),Z3043,Z3043⟩,⟨Z4773,Z7577,Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4799,Z7684,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1177,Z5291,Z1177,Z1177⟩,⟨(R u34 Z2145 34),Z5903,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3121,(R (R Z6779 u18 18) u77 77),Z3121,Z3121⟩⟩,⟨⟨Z366,Z4931,Z366,Z366⟩,⟨(R u89 Z1401 89),Z5411,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2314,Z6154,Z2314,Z2314⟩,⟨Z3333,(R Z7080 u77 77),Z3333,Z3333⟩⟩,⟨⟨Z613,Z5064,Z613,Z613⟩,⟨(R u32 Z1630 32),Z5540,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2467 48),(R Z6346 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3617,(R (R Z7284 u54 54) u58 58),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5155,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1954,Z5706,Z1954,Z1954⟩,⟨Z2827,Z6598,Z2827,Z2827⟩,⟨Z3874,(R Z7494 u18 18),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z185,Z4828,(R Z7850 u58 58),Z185⟩,⟨(R u32 Z1209 32),Z5320,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2209,(R (R Z6006 u52 52) u116 116),Z2209,Z2209⟩,⟨Z3158,(R Z6851 u54 54),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z415 1),Z4956,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1445 96),Z5442,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2349 48),Z6202,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3425,(R (R Z7146 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z643,Z5083,Z643,Z643⟩,⟨(R u96 Z1656 96),Z5565,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),(R Z6386 u18 18),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3677,(R Z7319 u18 18),Z3677,Z3677⟩⟩,⟨⟨Z1029,Z5185,Z1029,Z1029⟩,⟨Z1998,Z5746,Z1998,Z1998⟩,⟨Z2876,Z6628,Z2876,Z2876⟩,⟨Z4736,(R Z7535 u18 18),Z4736,Z4736⟩⟩⟩,⟨⟨⟨Z262,Z4861,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5351,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2239,Z6054,Z2239,Z2239⟩,⟨Z3211,(R Z6934 u77 77),Z3211,Z3211⟩⟩,⟨⟨Z501,Z4994,Z501,Z501⟩,⟨(R u32 Z1520 32),Z5473,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2387 112),Z6262,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3456,(R (R Z7188 u18 18) u77 77),Z3456,Z3456⟩⟩,⟨⟨Z723,Z5108,Z723,Z723⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5599,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2719 113),(R Z6432 u54 54),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3758,Z7394,Z3758,Z3758⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5230,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2028,Z5788,Z2028,Z2028⟩,⟨Z3005,(R (R (R Z6664 u52 52) u58 58) u116 116),Z3005,Z3005⟩,⟨Z4755,(R (R (R Z7556 u18 18) u52 52) u116 116),Z4755,Z4755⟩⟩⟩,⟨⟨⟨Z320,Z4906,Z320,Z320⟩,⟨(R u89 Z1340 89),Z5382,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2275 112),(R Z6110 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7035 u58 58),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z536 u3 3),Z5028,(R Z536 u3 3),(R Z536 u3 3)⟩,⟨(R u96 Z1558 96),Z5505,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),(R Z6313 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3525,Z7226,Z3525,Z3525⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5137,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5631,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R Z2786 u114 114),Z6478,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3854,(R (R Z7431 u58 58) u77 77),Z3854,Z3854⟩⟩,⟨⟨Z1137,Z5261,Z1137,Z1137⟩,⟨Z2079,Z5831,Z2079,Z2079⟩,⟨(R Z3048 u121 121),(R Z6704 u58 58),(R Z3048 u121 121),(R Z3048 u121 121)⟩,⟨Z4777,(R Z7615 u58 58),Z4777,Z4777⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25150 ok25150)
