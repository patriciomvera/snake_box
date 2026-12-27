import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s20238 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 1157516373229092878) (lf 22541666230281) (lf 22541666230281)) (node (lf 516153) (lf 7305658328797149446158) (lf 516153) (lf 516153)) (lf 68726792233005) (lf 9371765723749927010320)) (node (node (lf 50029859676187) (lf 108862456250418) (lf 50029859676187) (lf 50029859676187)) (node (lf 128657491869899) (lf 1107970178647883802) (lf 128657491869899) (lf 128657491869899)) (lf 2039929) (lf 9297942726354516951070)) (node (node (lf 32438747504683) (lf 84669643309064) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564384967) (lf 891803990382641190) (lf 14564384967) (lf 14564384967)) (lf 3293455) (lf 9297996777246626889772)) (node (node (lf 64324987412517) (lf 1044919782924828684) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826977) (lf 1107994367903711300) (lf 1826977) (lf 1826977)) (lf 3342667) (lf 8855355999663247949896))) (node (node (node (lf 43432789811215) (lf 84671052791834) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105521) (lf 1098956382189010958) (lf 2105521) (lf 2105521)) (lf 1144042963649282222) (lf 7379409281792660979736)) (node (node (lf 12684861595) (lf 1044943976006484038) (lf 12684861595) (lf 12684861595)) (node (lf 44535523139655) (lf 91262820859940) (lf 44535523139655) (lf 44535523139655)) (lf 8523702331) (lf 9150566932148176764958)) (node (node (lf 59926403964941) (lf 91266713174024) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564384921) (lf 93463052173354) (lf 14564384921) (lf 14564384921)) (lf 3359007) (lf 7527109347266800336942)) (node (node (lf 8120639541) (lf 1044926379994693644) (lf 8120639541) (lf 8120639541)) (node (lf 1990887) (lf 9076897071433748742214) (lf 1990887) (lf 1990887)) (lf 3178857) (lf 9372026965513663807564))) (node (node (node (lf 82209907429036952849072140) (lf 17247535140) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 117661570236615) (lf 84669643391002) (lf 117661570236615) (lf 117661570236615)) (lf 2023667) (lf 9371657643955939688476)) (node (node (lf 1319057) (lf 141303753916524) (lf 1319057) (lf 1319057)) (node (lf 7583965261) (lf 7248166948) (lf 7583965261) (lf 7583965261)) (lf 2089087) (lf 9150422822457658785832)) (node (node (lf 97318524477583) (lf 108856349327368) (lf 97318524477583) (lf 97318524477583)) (node (lf 999920078253801626) (lf 9002902914162754109482) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326251) (lf 7527109351664846848054)) (node (node (lf 3959775259) (lf 135247849472012) (lf 3959775259) (lf 3959775259)) (lf 66528037642313) (lf 3309941) (lf 10804936712))) (node (node (node (lf 116560313417880) (lf 141298385125414) (lf 116560313417880) (lf 116560313417880)) (node (lf 1044953874766045382) (lf 8560054946807259938842) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 2023543) (lf 7527172387765978988572)) (node (node (lf 26940786663461) (lf 765690004797243400) (lf 26940786663461) (lf 26940786663461)) (node (lf 16242131156) (lf 1098989367538040868) (lf 16242131156) (lf 16242131156)) (lf 3416479) (lf 9298239969427482083368)) (node (node (lf 16174686383) (lf 134148204101640) (lf 16174686383) (lf 16174686383)) (node (lf 6376054863) (lf 108858899480626) (lf 6376054863) (lf 6376054863)) (lf 3227973) (lf 9372080996614564446262)) (node (node (lf 12685107373) (lf 134148204101644) (lf 12685107373) (lf 12685107373)) (lf 1925227) (lf 3416479) (lf 141298653020172)))) (node (node (node (node (lf 1188989886728896521) (lf 1157533965415399438) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1564861) (lf 9076545759876487626766) (lf 1564861) (lf 1564861)) (lf 13429788191944845393964) (lf 7527172381168909221904)) (node (node (lf 102815008792731) (lf 17247862834) (lf 102815008792731) (lf 102815008792731)) (node (lf 51132458688581) (lf 9002902905366661087258) (lf 51132458688581) (lf 51132458688581)) (lf 136905775554793) (lf 7527109338470707314718)) (node (node (lf 1342130966965370923) (lf 93461307228168) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1761479) (lf 1098969576328691750) (lf 1761479) (lf 1761479)) (lf 3490065) (lf 8855355984270085161004)) (node (node (lf 1499191) (lf 91262015537164) (lf 1499191) (lf 1499191)) (node (lf 1777873) (lf 1107996566926999620) (lf 1777873) (lf 1777873)) (lf 3318163) (lf 9150512912042392404040))) (node (node (node (lf 1216014783430656015) (lf 1157533966220705818) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1459212463857270853) (lf 1098956382189158414) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 111225898279994892218925104) (lf 6862963498122637312024)) (node (node (lf 10551960982613844549658) (lf 1157560357452955718) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 14027448523) (lf 91266713174052) (lf 14027448523) (lf 14027448523)) (lf 13946306041454841905210) (lf 9298275992726942973982)) (node (node (lf 103365905588394) (lf 891806189405683720) (lf 103365905588394) (lf 103365905588394)) (node (lf 14564270233) (lf 93465736527914) (lf 14564270233) (lf 14564270233)) (lf 3309861) (lf 9371783754641110941742)) (node (node (lf 12416639145) (lf 93463052107788) (lf 12416639145) (lf 12416639145)) (node (lf 16376463589) (lf 1107996566927278154) (lf 16376463589) (lf 16376463589)) (lf 3244397) (lf 9150666042126304673878))) (node (node (node (lf 114359947894926) (lf 141300800765988) (lf 114359947894926) (lf 114359947894926)) (node (lf 1646665) (lf 747682203894595610) (lf 1646665) (lf 1646665)) (lf 66528305913909) (lf 6715398554930970476572)) (node (node (lf 160532187676709) (lf 2416017416) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027448525) (lf 111055641018404) (lf 14027448525) (lf 14027448525)) (lf 1056893) (lf 7896107275837910876200)) (node (node (lf 105015105904783) (lf 134148203773960) (lf 105015105904783) (lf 105015105904783)) (node (lf 6241820749) (lf 9002920928561263624234) (lf 6241820749) (lf 6241820749)) (lf 3309875) (lf 8855337975369133785142)) (node (node (lf 104466222637226) (lf 7248314380) (lf 104466222637226) (lf 104466222637226)) (lf 1621361844068098120) (lf 3277175) (lf 17247535112))) (node (node (node (lf 14362591384) (lf 141298653085738) (lf 14362591384) (lf 14362591384)) (node (lf 127557846040777) (lf 84666959151130) (lf 127557846040777) (lf 127557846040777)) (lf 69826975031351) (lf 8043708243428550230044)) (node (node (lf 31338833174537) (lf 1044913185854963720) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045637) (lf 765703199473877030) (lf 64327672045637) (lf 64327672045637)) (lf 3547567) (lf 6862972516317008347180)) (node (node (lf 11879653521) (lf 765690004797243404) (lf 11879653521) (lf 11879653521)) (node (lf 14967070927) (lf 111057922768946) (lf 14967070927) (lf 14967070927)) (lf 3162439) (lf 9298059835337991585850)) (node (node (lf 4228341815) (lf 9076491716680959082510) (lf 4228341815) (lf 4228341815)) (lf 876619) (lf 7379400270195359711248) (lf 10805084172)))) (node (node (node (node (lf 42334217707533) (lf 1157560353694859278) (lf 42334217707533) (lf 42334217707533)) (node (lf 2105535) (lf 7453250295785603809294) (lf 2105535) (lf 2105535)) (lf 17114685647) (lf 9298077826646756917264)) (node (node (lf 981886983952629915) (lf 141300532297796) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 59928551661581) (lf 9002920919765170602010) (lf 59928551661581) (lf 59928551661581)) (lf 8523849819) (lf 9150422816960100646942)) (node (node (lf 128655344107691) (lf 111055640756232) (lf 128655344107691) (lf 128655344107691)) (node (lf 5973401673) (lf 9002902911963730853926) (lf 5973401673) (lf 5973401673)) (lf 3408153) (lf 9150539918246993887276)) (node (node (lf 12819292327) (lf 108856349065228) (lf 12819292327) (lf 12819292327)) (node (lf 1712289) (lf 135247849947204) (lf 1712289) (lf 1712289)) (lf 3514795) (lf 9298239987019668127816))) (node (node (node (lf 95668115996815) (lf 84669643366426) (lf 95668115996815) (lf 95668115996815)) (node (lf 178126521466949) (lf 9076897040647423164430) (lf 178126521466949) (lf 178126521466949)) (lf 7986913395) (lf 8043618169236979400728)) (node (node (lf 1318945) (lf 1107996566926999585) (lf 1318945) (lf 1318945)) (node (lf 14966972619) (lf 93463052107812) (lf 14966972619) (lf 14966972619)) (lf 8389566557) (lf 8855220874082240544808)) (node (node (lf 12617908397) (lf 1107978974740693000) (lf 12617908397) (lf 12617908397)) (node (lf 6241869851) (lf 909820588183814186) (lf 6241869851) (lf 6241869851)) (lf 3227943) (lf 9371909855430677545006)) (node (node (lf 16711622809) (lf 1098971775351734284) (lf 16711622809) (lf 16711622809)) (lf 15638257831) (lf 3408241) (lf 9372081028500401651824))) (node (node (node (lf 18388238362) (lf 141303753916452) (lf 18388238362) (lf 18388238362)) (node (lf 40136939708425) (lf 8560036932408750424090) (lf 40136939708425) (lf 40136939708425)) (lf 13724936101522781667380) (lf 7379535384781250838556)) (node (node (lf 161631296618535) (lf 4563501064) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027432081) (lf 135247849619492) (lf 14027432081) (lf 14027432081)) (lf 2105597) (lf 9298077839840896450600)) (node (node (lf 7010555477762724118670) (lf 108858899480584) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832853197) (lf 108856349327410) (lf 14832853197) (lf 14832853197)) (lf 3350935) (lf 9150512902146787754038)) (node (node (lf 104466155389082) (lf 108858899480588) (lf 104466155389082) (lf 104466155389082)) (lf 132506789159081) (lf 3473785) (lf 141302814277640))) (node (node (node (lf 1253401) (lf 1157552658992398378) (lf 1253401) (lf 1253401)) (node (lf 1486237360290627659) (lf 84669643505690) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140204444672183) (lf 9298140883638609985564)) (node (node (lf 128104984289447) (lf 84664811470856) (lf 128104984289447) (lf 128104984289447)) (node (lf 16443482325) (lf 9002776811174164250662) (lf 16443482325) (lf 16443482325)) (lf 3326217) (lf 9297969755648862617644)) (node (node (lf 3959857203) (lf 78072573444108) (lf 3959857203) (lf 3959857203)) (node (lf 17114587351) (lf 1099005860212703282) (lf 17114587351) (lf 17114587351)) (lf 3293511) (lf 9371864826031473524794)) (node (node (lf 12819325111) (lf 891790796242845710) (lf 12819325111) (lf 12819325111)) (lf 1925291) (lf 8043492064049366286352) (lf 127554154201100)))) (node (node (node (node (lf 1207006484530069517) (lf 765700457674129434) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1515697) (lf 891790796242960398) (lf 1515697) (lf 1515697)) (lf 1144046262452797614) (lf 6862891440528599253016)) (node (node (lf 10478020867438799962124) (lf 17247862852) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 120960239378634) (lf 1098962979259252762) (lf 120960239378634) (lf 120960239378634)) (lf 8389484603) (lf 8043699237328807100446)) (node (node (lf 33538124898341) (lf 91262820859912) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973286937) (lf 9076707902657212792870) (lf 5973286937) (lf 5973286937)) (lf 3391773) (lf 9372080991117006307372)) (node (node (lf 3825655833) (lf 91262820859916) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 9002920943954426413126) (lf 1892581) (lf 1892581)) (lf 3228003) (lf 8855419052257054507084))) (node (node (node (lf 927837191354318991) (lf 1098966830100152346) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 179225630408775) (lf 84666959036442) (lf 179225630408775) (lf 179225630408775)) (lf 7986896947) (lf 6862900449926877265948)) (node (node (lf 270353) (lf 1157559260223012968) (lf 270353) (lf 270353)) (node (lf 14966972559) (lf 4563812388) (lf 14966972559) (lf 14966972559)) (lf 140754468896988) (lf 8855256902879259574312)) (node (node (lf 25841409253391) (lf 127550328553480) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832853147) (lf 1107978974740906026) (lf 14832853147) (lf 14832853147)) (lf 3195179) (lf 9298077846437966217268)) (node (node (lf 4228341811) (lf 111055640870924) (lf 4228341811) (lf 4228341811)) (lf 16577781959) (lf 3506545) (lf 10804625416))) (node (node (node (lf 1482909) (lf 141298384797734) (lf 1482909) (lf 1482909)) (node (lf 57729259970569) (lf 765696602404110362) (lf 57729259970569) (lf 57729259970569)) (lf 9298276040563618382004) (lf 8855274910680699322396)) (node (node (lf 126455515512999) (lf 134148203315208) (lf 126455515512999) (lf 126455515512999)) (node (lf 14698602709) (lf 1098987168514752548) (lf 14698602709) (lf 14698602709)) (lf 3219847) (lf 8855401018067335692328)) (node (node (lf 3288670225) (lf 111057922768904) (lf 3288670225) (lf 3288670225)) (node (lf 14832738461) (lf 134148203774002) (lf 14832738461) (lf 14832738461)) (lf 3522881) (lf 9150666024534118629430)) (node (node (lf 4094009373) (lf 111057922768908) (lf 4094009373) (lf 4094009373)) (lf 8855486620552901755048) (lf 3219847) (lf 88521021014028))) (node (node (node (lf 1777817) (lf 1157560355573907498) (lf 1777817) (lf 1777817)) (node (lf 120410416455883) (lf 909811792090791962) (lf 120410416455883) (lf 120410416455883)) (lf 9372063017957968232630) (lf 8043555122140730982430)) (node (node (lf 127555161366694) (lf 84666958954504) (lf 127555161366694) (lf 127555161366694)) (node (lf 65427317907527) (lf 1044926379994791974) (lf 65427317907527) (lf 65427317907527)) (lf 3293453) (lf 7822257251347178405932)) (node (node (lf 7717969971) (lf 765696601867108364) (lf 7717969971) (lf 7717969971)) (node (lf 1827037) (lf 1108019656671526962) (lf 1827037) (lf 1827037)) (lf 3162443) (lf 9298140900131284402234)) (node (node (lf 12819292319) (lf 1107963581577854990) (lf 12819292319) (lf 12819292319)) (lf 59930564993069) (lf 7379472327789397770256) (lf 135250735710220))))) (node (node (node (node (node (lf 40133852274697) (lf 1157518572252381198) (lf 40133852274697) (lf 40133852274697)) (node (lf 516145) (lf 7453232281387094294542) (lf 516145) (lf 516145)) (lf 13429788193594314408012) (lf 7379535378184181071888)) (node (node (lf 3959660571) (lf 141300532297778) (lf 3959660571) (lf 3959660571)) (node (lf 1679437) (lf 7453376403172240179226) (lf 1679437) (lf 1679437)) (lf 66528440393833) (lf 7379517371482252951582)) (node (node (lf 10994736881380318609451) (lf 1098962979258581000) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14967038151) (lf 909818389160558630) (lf 14967038151) (lf 14967038151)) (lf 3326223) (lf 7527172396562072010796)) (node (node (lf 64325255864357) (lf 84669643309068) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810641) (lf 1044946171204288580) (lf 1810641) (lf 1810641)) (lf 3473749) (lf 9150503904843137646664))) (node (node (node (lf 43433863553039) (lf 141297579343898) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105505) (lf 1107963581577969678) (lf 2105505) (lf 2105505)) (lf 1974385) (lf 8043492068447412797464)) (node (node (lf 14832345243) (lf 1157552660871446598) (lf 14832345243) (lf 14832345243)) (node (lf 44535523106831) (lf 91264028819492) (lf 44535523106831) (lf 44535523106831)) (lf 8523571259) (lf 9298140884738121613342)) (node (node (lf 33538124849165) (lf 1098969576328445960) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564368585) (lf 891806189405749290) (lf 14564368585) (lf 14564368585)) (lf 3178789) (lf 8043618181331607306286)) (node (node (lf 3825541145) (lf 91266713174028) (lf 3825541145) (lf 3825541145)) (node (lf 1990891) (lf 1044946171472969802) (lf 1990891) (lf 1990891)) (lf 3211625) (lf 9298276018015710412876))) (node (node (node (lf 82209907429036952849072136) (lf 108856349065249) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 126457663258823) (lf 1098962979258662938) (lf 126457663258823) (lf 126457663258823)) (lf 2007157) (lf 7379454319987958022172)) (node (node (lf 29140078370853) (lf 1157560360539963508) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965257) (lf 134148203626532) (lf 7583965257) (lf 7583965257)) (lf 8523800639) (lf 9371783751342576058408)) (node (node (lf 11879702695) (lf 111055641018376) (lf 11879702695) (lf 11879702695)) (node (lf 6241869909) (lf 9076689890457726533674) (lf 6241869909) (lf 6241869909)) (lf 3162419) (lf 8855274924974350483510)) (node (node (lf 103916399583387) (lf 108856349327372) (lf 103916399583387) (lf 103916399583387)) (lf 66528037642281) (lf 3342709) (lf 8657453064))) (node (node (node (lf 14429708441) (lf 1157559255793827878) (lf 14429708441) (lf 14429708441)) (node (lf 118761216090310) (lf 765696606296424474) (lf 118761216090310) (lf 118761216090310)) (lf 69827109511255) (lf 8043699236229295472668)) (node (node (lf 22542605918217) (lf 78068681129992) (lf 22542605918217) (lf 22542605918217)) (node (lf 16242131158) (lf 1107996566926999588) (lf 16242131158) (lf 16242131158)) (lf 3449251) (lf 9372026945722454507560)) (node (node (lf 11879686313) (lf 135247849947144) (lf 11879686313) (lf 11879686313)) (node (lf 6376054815) (lf 1098987168514752562) (lf 6376054815) (lf 6376054815)) (lf 3260741) (lf 7527172404258653405242)) (node (node (lf 12685107357) (lf 135247849947148) (lf 12685107357) (lf 12685107357)) (lf 893035) (lf 3383707) (lf 3355713548)))) (node (node (node (node (lf 1188989886728962057) (lf 1157536164438687758) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1564857) (lf 765690005334343694) (lf 1564857) (lf 1564857)) (lf 17114734827) (lf 7822320286348798918672)) (node (node (lf 120407194837147) (lf 141303619682354) (lf 120407194837147) (lf 120407194837147)) (node (lf 59928551710789) (lf 9076689881661633511450) (lf 59928551710789) (lf 59928551710789)) (lf 9445854497302812229816) (lf 7600896314765679738910)) (node (node (lf 102816082665643) (lf 3355738120) (lf 102816082665643) (lf 102816082665643)) (node (lf 2023639) (lf 1107976775717650470) (lf 2023639) (lf 2023639)) (lf 3522833) (lf 9150503889449974857772)) (node (node (lf 65424633258023) (lf 93461307228172) (lf 65424633258023) (lf 65424633258023)) (node (lf 2105561) (lf 127550597431364) (lf 2105561) (lf 2105561)) (lf 3408225) (lf 8855401035659521736776))) (node (node (node (lf 1216014783430770703) (lf 909815645750247450) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1459212463857270853) (lf 8560199055398266290190) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16175145137) (lf 7379481339386699038744)) (node (node (lf 10671579279) (lf 1157552661139882058) (lf 10671579279) (lf 10671579279)) (node (lf 14027448519) (lf 1098969576328445988) (lf 14027448519) (lf 14027448519)) (lf 13946297028757492023354) (lf 9372080983420424912926)) (node (node (lf 11812577450) (lf 909820588183601160) (lf 11812577450) (lf 11812577450)) (node (lf 16711884953) (lf 1098971775351799850) (lf 16711884953) (lf 16711884953)) (lf 3326245) (lf 8855337970971087274030)) (node (node (lf 12416639129) (lf 891806189405683724) (lf 12416639129) (lf 12416639129)) (node (lf 1908967) (lf 9076897073632771997770) (lf 1908967) (lf 1908967)) (lf 3309933) (lf 9298276023513268551766))) (node (node (node (lf 936845490254913678) (lf 141302814277668) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 44535120453701) (lf 747682205102555162) (lf 44535120453701) (lf 44535120453701)) (lf 68727329169461) (lf 6862972507520915324956)) (node (node (lf 1368103) (lf 91262015340552) (lf 1368103) (lf 1368103)) (node (lf 14027448521) (lf 127550328700964) (lf 14027448521) (lf 14027448521)) (lf 1056889) (lf 8043681228427855724584)) (node (node (lf 11745452175) (lf 135247849619464) (lf 11745452175) (lf 11745452175)) (node (lf 6241820701) (lf 9076707904856236048426) (lf 6241820701) (lf 6241820701)) (lf 3326259) (lf 9150485880549023481910)) (node (node (lf 104466222637210) (lf 134148203773964) (lf 104466222637210) (lf 104466222637210)) (lf 1621357445551554600) (lf 3375481) (lf 108862456250376))) (node (node (node (lf 117659959279768) (lf 141298653233194) (lf 117659959279768) (lf 117659959279768)) (node (lf 1663051) (lf 891797393312727066) (lf 1663051) (lf 1663051)) (lf 13798732086666477846582) (lf 8043744272225569259548)) (node (node (lf 57727112241161) (lf 78072573444104) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531287651155116117) (lf 765703200681836582) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3178761) (lf 6862999537914772619308)) (node (node (lf 16174686377) (lf 78068681129996) (lf 16174686377) (lf 16174686377)) (node (lf 17114587355) (lf 1098989367538040882) (lf 17114587355) (lf 17114587355)) (lf 3211591) (lf 9371846811632964010042)) (node (node (lf 4228341791) (lf 765690004797423630) (lf 4228341791) (lf 4228341791)) (lf 876587) (lf 8043483056850111528976) (lf 17247535116)))) (node (node (node (node (lf 42334217805837) (lf 88521021095962) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548465) (lf 765690009226657806) (lf 1548465) (lf 1548465)) (lf 15503843503) (lf 9371864802941729341456)) (node (node (lf 119859250954395) (lf 141300800766020) (lf 119859250954395) (lf 119859250954395)) (node (lf 120960239378634) (lf 9076707896060143026202) (lf 120960239378634) (lf 120960239378634)) (lf 8523849787) (lf 9297996769550045495326)) (node (node (lf 128655344124075) (lf 127550328438792) (lf 128655344124075) (lf 128655344124075)) (node (lf 8120901719) (lf 8560199068592405823526) (lf 8120901719) (lf 8120901719)) (lf 3424537) (lf 9298113870836938735660)) (node (node (lf 16577388711) (lf 111055640756236) (lf 16577388711) (lf 16577388711)) (node (lf 9445732885817342951584) (lf 1108019656671526980) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539297) (lf 9372026963314640552008))) (node (node (node (lf 113260302041231) (lf 88521021685786) (lf 113260302041231) (lf 113260302041231)) (node (lf 1630279) (lf 747682203089272858) (lf 1630279) (lf 1630279)) (lf 958579) (lf 8043681219631762702360)) (node (node (lf 270367) (lf 1107996567665557578) (lf 270367) (lf 270367)) (node (lf 13893197967) (lf 891806189405683748) (lf 13893197967) (lf 13893197967)) (lf 8389566525) (lf 9150368779262130241576)) (node (node (lf 1433647) (lf 4563812360) (lf 1433647) (lf 1433647)) (node (lf 6376087579) (lf 1044928579018194986) (lf 6376087579) (lf 6376087579)) (lf 3309863) (lf 9150666020136072118318)) (node (node (lf 1531963) (lf 1107978974740693004) (lf 1531963) (lf 1531963)) (lf 2023655) (lf 3441009) (lf 10805583884))) (node (node (node (lf 1286297) (lf 765703206922960934) (lf 1286297) (lf 1286297)) (node (lf 57729259986953) (lf 747682207786909722) (lf 57729259986953) (lf 57729259986953)) (lf 136905641205973) (lf 7527109337371195686940)) (node (node (lf 161631833489447) (lf 108856348868616) (lf 161631833489447) (lf 161631833489447)) (node (lf 16174948553) (lf 909835981346619428) (lf 16174948553) (lf 16174948553)) (lf 2105593) (lf 9371864816135868874792)) (node (node (lf 3288719377) (lf 1098987168514752520) (lf 3288719377) (lf 3288719377)) (node (lf 16980353243) (lf 111055641018418) (lf 16980353243) (lf 16980353243)) (lf 3440961) (lf 9371900852629469298742)) (node (node (lf 4094124061) (lf 1098987168514752524) (lf 4094124061) (lf 4094124061)) (lf 136904835670185) (lf 3506553) (lf 17247862792))) (node (node (node (lf 1261056277933719577) (lf 93469293772842) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1486246156383649867) (lf 1098962979258777626) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 140204310192311) (lf 9371927859933582409756)) (node (node (lf 128105521160359) (lf 747682203089190920) (lf 128105521160359) (lf 128105521160359)) (node (lf 1810645) (lf 91264028917798) (lf 1810645) (lf 1810645)) (lf 3178765) (lf 9371765739143089799212)) (node (node (lf 63225878454323) (lf 1098956382188716044) (lf 63225878454323) (lf 63225878454323)) (node (lf 17114587343) (lf 1108013059601662002) (lf 17114587343) (lf 17114587343)) (lf 3342663) (lf 8043708259921224646714)) (node (node (lf 12819325103) (lf 909805195020763150) (lf 12819325103) (lf 12819325103)) (lf 15772246187) (lf 9297870661063897497616) (lf 141302814277644)))) (node (node (node (node (lf 1207006484530167821) (lf 1157518573057687578) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1515681) (lf 909805195020877838) (lf 1515681) (lf 1515681)) (lf 1080992568866095278) (lf 7379400274593406222360)) (node (node (lf 10478164998020239958042) (lf 141303619682372) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14765629642) (lf 1107970178648211482) (lf 14765629642) (lf 14765629642)) (lf 8389353531) (lf 8043708244528061857822)) (node (node (lf 24741897609229) (lf 91264028819464) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901657) (lf 9003056034351061729318) (lf 8120901657) (lf 8120901657)) (lf 3473693) (lf 6863008546213539004462)) (node (node (lf 8120639543) (lf 91264028819468) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 9076707920249398837318) (lf 1925349) (lf 1925349)) (lf 3260771) (lf 9298140910026889052236))) (node (node (node (lf 113261375897743) (lf 1157560354500165658) (lf 113261375897743) (lf 113261375897743)) (node (lf 179226167279687) (lf 891797393312612378) (lf 179226167279687) (lf 179226167279687)) (lf 942131) (lf 7379409283991684235292)) (node (node (lf 1319071) (lf 1157560359734657128) (lf 1319071) (lf 1319071)) (node (lf 8191291231262545068174) (lf 108856349179940) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140754468896956) (lf 9150404808059149271080)) (node (node (lf 34637770743823) (lf 7248166920) (lf 34637770743823) (lf 34637770743823)) (node (lf 14967070923) (lf 7453376411968333201450) (lf 14967070923) (lf 14967070923)) (lf 3244331) (lf 9371864822732938641460)) (node (node (lf 4228341787) (lf 127550328553484) (lf 4228341787) (lf 4228341787)) (lf 16577781927) (lf 3539313) (lf 88521021014024))) (node (node (node (lf 1745053) (lf 1157533967026012198) (lf 1745053) (lf 1745053)) (node (lf 99135754527527676485861384) (lf 765696603612069914) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9150688575524852891828) (lf 9150422815860589019164)) (node (node (lf 126456052383911) (lf 135247849160712) (lf 126456052383911) (lf 126456052383911)) (node (lf 16309248215) (lf 1107994367903711268) (lf 16309248215) (lf 16309248215)) (lf 3252619) (lf 9150548923247225389096)) (node (node (lf 7583703057) (lf 1098989367538040840) (lf 7583703057) (lf 7583703057)) (node (lf 6376087639) (lf 135247849619506) (lf 6376087639) (lf 6376087639)) (lf 3547567) (lf 9372026953419035902006)) (node (node (lf 8389107757) (lf 1098989367538040844) (lf 8389107757) (lf 8389107757)) (lf 9150634525732254580904) (lf 3244411) (lf 10804822028))) (node (node (node (lf 1269787) (lf 10805084210) (lf 1269787) (lf 1269787)) (node (lf 119860593524939) (lf 1044919782925172762) (lf 119860593524939) (lf 119860593524939)) (lf 9150697582724241866934) (lf 6862972508620426952734)) (node (node (lf 127555698237606) (lf 891797393312530440) (lf 127555698237606) (lf 127555698237606)) (node (lf 1540295950055702615) (lf 91266713272358) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 3326221) (lf 7896044227642150830124)) (node (node (lf 7718002739) (lf 84665750994956) (lf 7718002739) (lf 7718002739)) (node (lf 1827033) (lf 909835981346619460) (lf 1827033) (lf 1827033)) (lf 3195211) (lf 9371927876426256826426)) (node (node (lf 17114325175) (lf 6272640660667535507470) (lf 17114325175) (lf 17114325175)) (lf 68727060930637) (lf 9297933711458680799248) (lf 135248588226572))))) (node (node (node (node (node (lf 40134926016521) (lf 141296774037518) (lf 40134926016521) (lf 40134926016521)) (node (lf 1056831) (lf 747675610717143054) (lf 1056831) (lf 1056831)) (lf 13429788193594314407980) (lf 7527109330774125920272)) (node (node (lf 50031738724379) (lf 141300800766002) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535388921925) (lf 8560181047596826542106) (lf 44535388921925) (lf 44535388921925)) (lf 113643749955258445950812216) (lf 9297978755151535980574)) (node (node (lf 1342130966160048171) (lf 1107970178647539720) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1827031) (lf 1044926379994939430) (lf 1827031) (lf 1827031)) (lf 3440913) (lf 7600977387255553949740)) (node (node (lf 11363716799950966136882) (lf 1098962979258581004) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2105565) (lf 111057922768964) (lf 2105565) (lf 2105565)) (lf 3539285) (lf 9298077857433082495048))) (node (node (node (lf 1215997190170869775) (lf 88521021358106) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 9445588753034933305504) (lf 1044913185855406094) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13577380161132188794928) (lf 9297870665461944008728)) (node (node (lf 990895282853224602) (lf 141300532609094) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 52232104534087) (lf 891803990382395428) (lf 52232104534087) (lf 52232104534087)) (lf 7718264891) (lf 9371927861033094037534)) (node (node (lf 59926403915789) (lf 93461844148232) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711885013) (lf 909820588183666730) (lf 16711885013) (lf 16711885013)) (lf 3195173) (lf 8855274920576303972398)) (node (node (lf 8120639513) (lf 1098969576328445964) (lf 8120639513) (lf 8120639513)) (node (lf 133056612319460) (lf 9076843030437243453514) (lf 133056612319460) (lf 133056612319460)) (lf 3309929) (lf 9372081008709192351820))) (node (node (node (lf 82209907429036952849055752) (lf 108860308766756) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 126458200129735) (lf 1107970178647621658) (lf 126458200129735) (lf 126458200129735)) (lf 68727597867093) (lf 6862963500321660567580)) (node (node (lf 160531650773029) (lf 78066265194504) (lf 160531650773029) (lf 160531650773029)) (node (lf 5436416017) (lf 135247849472036) (lf 5436416017) (lf 5436416017)) (lf 1153061708849987774) (lf 7527172394363048755240)) (node (node (lf 96218744414351) (lf 127550328700936) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241869901) (lf 8560199070791429079082) (lf 6241869901) (lf 6241869901)) (lf 3195187) (lf 9150422830154240180278)) (node (node (lf 105015911211163) (lf 111055641018380) (lf 105015911211163) (lf 105015911211163)) (lf 62129453998121) (lf 3211639) (lf 17247387656))) (node (node (node (lf 14429905055) (lf 1157560355305472038) (lf 14429905055) (lf 14429905055)) (node (lf 127557309112518) (lf 9002776804577094483994) (lf 127557309112518) (lf 127557309112518)) (lf 69827109511223) (lf 9298077833243826683932)) (node (node (lf 57727112241189) (lf 78069889089544) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 127550597431332) (lf 1744981) (lf 1744981)) (lf 3482023) (lf 9298275998224501112872)) (node (node (lf 11879686289) (lf 78067741605900) (lf 11879686289) (lf 11879686289)) (node (lf 6375989279) (lf 1107994367903711282) (lf 6375989279) (lf 6375989279)) (lf 3293509) (lf 8855337977568157040698)) (node (node (lf 16980091067) (lf 6125012664882062114830) (lf 16980091067) (lf 16980091067)) (lf 7315742795) (lf 7379382255796850196496) (lf 10804936716)))) (node (node (node (node (lf 24740957921293) (lf 1157552657113350158) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564849) (lf 765690006542303246) (lf 1564849) (lf 1564849)) (lf 17114734799) (lf 9150485859658302554128)) (node (node (lf 102265185861787) (lf 141303753916466) (lf 102265185861787) (lf 102265185861787)) (node (lf 42336231399437) (lf 8560199061995336056858) (lf 42336231399437) (lf 42336231399437)) (lf 9445854496202495295672) (lf 8043618172535514284062)) (node (node (lf 102266259734699) (lf 4563697672) (lf 102266259734699) (lf 102266259734699)) (node (lf 16577650887) (lf 7453376409769309945894) (lf 16577650887) (lf 16577650887)) (lf 3391763) (lf 9298077842039919706156)) (node (node (lf 11437512784544570728498) (lf 3355738124) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1777825) (lf 1108013059601662020) (lf 1777825) (lf 1777825)) (lf 3440993) (lf 9150548940839411433544))) (node (node (node (lf 113811198713999) (lf 1044923634571608090) (lf 113811198713999) (lf 113811198713999)) (node (lf 178125984563269) (lf 909805197302775822) (lf 178125984563269) (lf 178125984563269)) (lf 1153054011328954544) (lf 7379517368183718068248)) (node (node (lf 12819095695) (lf 141300801044554) (lf 12819095695) (lf 12819095695)) (node (lf 13893198023) (lf 1107976775717404708) (lf 13893198023) (lf 13893198023)) (lf 2072701) (lf 7379472340983537303592)) (node (node (lf 103365905588394) (lf 93465736462344) (lf 103365905588394) (lf 103365905588394)) (node (lf 1794139) (lf 1107978974740758570) (lf 1794139) (lf 1794139)) (lf 3162407) (lf 9150485876150976970798)) (node (node (lf 12416524441) (lf 909820588183601164) (lf 12416524441) (lf 12416524441)) (lf 16577798375) (lf 3342701) (lf 9298276025712291807322))) (node (node (node (lf 114361021759633) (lf 17247862820) (lf 114361021759633) (lf 114361021759633)) (node (lf 48933166964805) (lf 7305658335394219212826) (lf 48933166964805) (lf 48933166964805)) (lf 13724936103172250681396) (lf 7379481341585722294300)) (node (node (lf 30239724216359) (lf 93461307031560) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174948559) (lf 7248314404) (lf 16174948559) (lf 16174948559)) (lf 1056881) (lf 9298059825442386935848)) (node (node (lf 12819226791) (lf 909835981346619400) (lf 12819226791) (lf 12819226791)) (node (lf 8389369885) (lf 9076843012845057409066) (lf 8389369885) (lf 8389369885)) (lf 3473717) (lf 9371846809433940754486)) (node (node (lf 855787295844155546) (lf 909835981346619404) (lf 855787295844155546) (lf 855787295844155546)) (lf 1621361843598065704) (lf 3424633) (lf 141300532297736))) (node (node (node (lf 14362787992) (lf 1157533967294447658) (lf 14362787992) (lf 14362787992)) (node (lf 50033081294923) (lf 909811792090644506) (lf 50033081294923) (lf 50033081294923)) (lf 13798705064518622036022) (lf 8855419025868775440412)) (node (node (lf 31338833158153) (lf 1098956382188716040) (lf 31338833158153) (lf 31338833158153)) (node (lf 16443449557) (lf 7305676356389798494246) (lf 16443449557) (lf 16443449557)) (lf 3211529) (lf 7822230229749414133804)) (node (node (lf 3691421747) (lf 78069889089548) (lf 3691421747) (lf 3691421747)) (node (lf 14967070879) (lf 1107996566926999602) (lf 14967070879) (lf 14967070879)) (lf 3227975) (lf 8043699252721969889338)) (node (node (lf 4228243487) (lf 78068681310222) (lf 4228243487) (lf 4228243487)) (lf 7181262891) (lf 6862900443329807499280) (lf 108862456250380)))) (node (node (node (node (lf 1206988891270283277) (lf 747686059164614682) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1548449) (lf 9002776797980024717326) (lf 1548449) (lf 1548449)) (lf 17114456239) (lf 9372026932528314974224)) (node (node (lf 119859250970779) (lf 127554154201156) (lf 119859250970779) (lf 119859250970779)) (node (lf 120960239378634) (lf 1044919783193903130) (lf 120960239378634) (lf 120960239378634)) (lf 8389550171) (lf 9371783745845017919518)) (node (node (lf 1417261) (lf 135247849357320) (lf 1417261) (lf 1417261)) (node (lf 5973385241) (lf 909818391442309158) (lf 5973385241) (lf 5973385241)) (lf 3473689) (lf 9372026947921477763116)) (node (node (lf 1107989974287311014) (lf 7248052236) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 942187) (lf 8560199086184591867974) (lf 942187) (lf 942187)) (lf 3162467) (lf 9298276015816687157320))) (node (node (node (lf 113261375783055) (lf 84671053266970) (lf 113261375783055) (lf 113261375783055)) (node (lf 1468220762757857351) (lf 765696601867190298) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 7852679219) (lf 9371846792941266337816)) (node (node (lf 270365) (lf 1157560357721391178) (lf 270365) (lf 270365)) (node (lf 14966972615) (lf 909820588183601188) (lf 14966972615) (lf 14966972615)) (lf 8389501021) (lf 6863008542915004121128)) (node (node (lf 26941189349391) (lf 108856349179912) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107521051) (lf 93465736675370) (lf 6107521051) (lf 6107521051)) (lf 3326247) (lf 9372062977818008420398)) (node (node (lf 4094124075) (lf 4563812364) (lf 4094124075) (lf 4094124075)) (lf 1892551) (lf 3457393) (lf 88521021857818))) (node (node (node (lf 1745049) (lf 1157518573862993958) (lf 1745049) (lf 1745049)) (node (lf 44535120437257) (lf 9002758790178584969242) (lf 44535120437257) (lf 44535120437257)) (lf 9298276040563618513108) (lf 7600896313666168111132)) (node (node (lf 161631833538599) (lf 111055640559624) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027399313) (lf 1044943972181000228) (lf 14027399313) (lf 14027399313)) (lf 2105585) (lf 8855364989270316662824)) (node (node (lf 7583703087) (lf 1107994367903711240) (lf 7583703087) (lf 7583703087)) (node (lf 14832804045) (lf 127550328700978) (lf 14832804045) (lf 14832804045)) (lf 3473729) (lf 9298122883533751631926)) (node (node (lf 4094074925) (lf 1107994367903711244) (lf 4094074925) (lf 4094074925)) (lf 9150666052579048063176) (lf 3539321) (lf 141303753916424))) (node (node (node (lf 10330573028833030774792) (lf 141298653560874) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1486246157188956235) (lf 1107970178647736346) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 9372063017957968363734) (lf 7379454321087469649950)) (node (node (lf 101166882300070) (lf 765696601867108360) (lf 101166882300070) (lf 101166882300070)) (node (lf 2007253) (lf 891803990382493734) (lf 2007253) (lf 2007253)) (lf 3195149) (lf 7379535393577343860780)) (node (node (lf 7717953587) (lf 84664811470860) (lf 7717953587) (lf 7717953587)) (node (lf 14966972575) (lf 134148204101682) (lf 14966972575) (lf 14966972575)) (lf 3375433) (lf 8855419042361449857082)) (node (node (lf 12819325087) (lf 78072573624334) (lf 12819325087) (lf 12819325087)) (lf 68726792478797) (lf 7379454313390888255504) (lf 17247862796)))) (node (node (node (node (lf 1171471) (lf 84665751052314) (lf 1171471) (lf 1171471)) (node (lf 2105529) (lf 1044913185855258638) (lf 2105529) (lf 2105529)) (lf 1144046262452601006) (lf 8043483061248158040088)) (node (node (lf 85837127663781805736280076) (lf 141303753916484) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14765654221) (lf 9076897047244492931098) (lf 14765654221) (lf 14765654221)) (lf 8523767899) (lf 9298086841542593069086)) (node (node (lf 59926403964965) (lf 909818389160312840) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564384981) (lf 1098969576329019430) (lf 14564384981) (lf 14564384981)) (lf 3490077) (lf 7896026214343152943150)) (node (node (lf 3825639465) (lf 891803990382395404) (lf 3825639465) (lf 3825639465)) (node (lf 1990885) (lf 1098987168515063878) (lf 1990885) (lf 1990885)) (lf 3309923) (lf 9371927886321861476428))) (node (node (node (lf 1187857) (lf 141298653020196) (lf 1187857) (lf 1187857)) (node (lf 179226167328839) (lf 909811792090529818) (lf 179226167328839) (lf 179226167328839)) (lf 16577896691) (lf 8043492070646436053020)) (node (node (lf 1319069) (lf 134151224066156) (lf 1319069) (lf 1319069)) (node (lf 5436465229) (lf 111055640870948) (lf 5436465229) (lf 5436465229)) (lf 1153060609204125884) (lf 7379535391378320605224)) (node (node (lf 97318524510375) (lf 134148203626504) (lf 97318524510375) (lf 97318524510375)) (node (lf 14967070875) (lf 8560181056392919564330) (lf 14967070875) (lf 14967070875)) (lf 3260715) (lf 9298122882434240004148)) (node (node (lf 3959840811) (lf 7248166924) (lf 3959840811) (lf 3959840811)) (lf 15503777959) (lf 3178869) (lf 141298384551944))) (node (node (node (lf 14295670941) (lf 1157536166049300518) (lf 14295670941) (lf 14295670941)) (node (lf 128107132035271) (lf 7305676349792728727578) (lf 128107132035271) (lf 128107132035271)) (lf 9298262528114529304756) (lf 9297996768450533867548)) (node (node (lf 126456052433063) (lf 78067741605896) (lf 126456052433063) (lf 126456052433063)) (node (lf 14631485652) (lf 1044946171204288548) (lf 14631485652) (lf 14631485652)) (lf 3318163) (lf 9150566937645734903848)) (node (node (lf 11879702701) (lf 1107996566926999560) (lf 11879702701) (lf 11879702701)) (node (lf 6376087631) (lf 909835981346619442) (lf 6376087631) (lf 6376087631)) (lf 3178821) (lf 9298276005921082507318)) (node (node (lf 8389107741) (lf 1107996566926999564) (lf 8389107741) (lf 8389107741)) (lf 9150666052579047833768) (lf 3277179) (lf 17247272972))) (node (node (node (lf 2080612379) (lf 17247535154) (lf 2080612379) (lf 2080612379)) (node (lf 128656686547147) (lf 84669643653146) (lf 128656686547147) (lf 128656686547147)) (lf 9372063017957162926262) (lf 7379481342685233922078)) (node (node (lf 127555698294953) (lf 909811792090447880) (lf 127555698294953) (lf 127555698294953)) (node (lf 14564384967) (lf 1098969576328544294) (lf 14564384967) (lf 14564384967)) (lf 3211535) (lf 8855274919476792344620)) (node (node (lf 11289920815357227335731) (lf 84666958954508) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1827025) (lf 108858899480644) (lf 1827025) (lf 1827025)) (lf 3244363) (lf 9150666026733141884986)) (node (node (lf 12819226783) (lf 747675606824828942) (lf 12819226783) (lf 12819226783)) (lf 68727060930605) (lf 7379508356586416799760) (lf 725164211931660302))))) (node (node (node (node (node (lf 1188989885655154697) (lf 141296774184974) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 96718788214909369626001440) (lf 9002758783581515202574) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13429734148749316948012) (lf 8043618164838932889616)) (node (node (lf 50031738740763) (lf 141302814277682) (lf 50031738740763) (lf 50031738740763)) (node (lf 59928820162635) (lf 891797395863027738) (lf 59928820162635) (lf 59928820162635)) (lf 113643749955258445145505848) (lf 7379535385880762466334)) (node (node (lf 1342130966965354539) (lf 91262015537160) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16577650887) (lf 91266713419814) (lf 16577650887) (lf 16577650887)) (lf 3457297) (lf 8043699245025388494892)) (node (node (lf 134153036562613) (lf 1107970178647539724) (lf 134153036562613) (lf 134153036562613)) (node (lf 1810593) (lf 1098989367538040900) (lf 1810593) (lf 1810593)) (lf 3424599) (lf 8855365006862502707272))) (node (node (node (lf 1216014782356914191) (lf 891801247240732698) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 46734412161093) (lf 78072573886478) (lf 46734412161093) (lf 46734412161093)) (lf 13577380161131920359472) (lf 7379454317788934766616)) (node (node (lf 1302559) (lf 1157559257941311558) (lf 1302559) (lf 1302559)) (node (lf 43435743043599) (lf 909818389160312868) (lf 43435743043599) (lf 43435743043599)) (lf 13946306041454841905242) (lf 9298239963929923944478)) (node (node (lf 103365905588394) (lf 93463052107784) (lf 103365905588394) (lf 103365905588394)) (node (lf 14564368537) (lf 1044928579018047530) (lf 14564368537) (lf 14564368537)) (lf 3227941) (lf 9297996778346138517550)) (node (node (lf 12416639157) (lf 93461844148236) (lf 12416639157) (lf 12416639157)) (node (lf 16443580645) (lf 1098989367538319434) (lf 16443580645) (lf 16443580645)) (lf 3178861) (lf 9150666037728258162766))) (node (node (node (lf 96767761850510) (lf 141300532297764) (lf 96767761850510) (lf 96767761850510)) (node (lf 126458200178887) (lf 6272640667264605274138) (lf 126458200178887) (lf 126458200178887)) (lf 68727597867061) (lf 7379472334386467536924)) (node (node (lf 160532187643941) (lf 84664140267528) (lf 160532187643941) (lf 160532187643941)) (node (lf 7583965201) (lf 108856349327396) (lf 7583965201) (lf 7583965201)) (lf 2105473) (lf 7600959370658021179432)) (node (node (lf 11745452199) (lf 7248314376) (lf 11745452199) (lf 11745452199)) (node (lf 6241869853) (lf 909820590465564714) (lf 6241869853) (lf 6241869853)) (lf 3277107) (lf 9297996782744185028662)) (node (node (lf 855787295844155546) (lf 127550328700940) (lf 855787295844155546) (lf 855787295844155546)) (lf 66527500509225) (lf 3252619) (lf 10805084168))) (node (node (node (lf 12215107736) (lf 93469293297706) (lf 12215107736) (lf 12215107736)) (node (lf 127557845983430) (lf 9076563780872066908186) (lf 127557845983430) (lf 127557845983430)) (lf 66528440148023) (lf 9371864809538799108124)) (node (node (lf 26940786663433) (lf 909805195020582920) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327403610181) (lf 135247849947172) (lf 64327403610181) (lf 64327403610181)) (lf 3514795) (lf 9372062974519473537064)) (node (node (lf 16174686381) (lf 747675606019325964) (lf 16174686381) (lf 16174686381)) (node (lf 14967070935) (lf 1044946171204288562) (lf 14967070935) (lf 14967070935)) (lf 3342661) (lf 9150485882748046737466)) (node (node (lf 16980091061) (lf 693632411296284686) (lf 16980091061) (lf 16980091061)) (lf 7315742763) (lf 6862891436130552741904) (lf 8657453068)))) (node (node (node (node (lf 42333143965709) (lf 141296774512654) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564833) (lf 7305676343195658960910) (lf 1564833) (lf 1564833)) (lf 17114734767) (lf 8043699229632225706000)) (node (node (lf 119857371906203) (lf 108862456250436) (lf 119857371906203) (lf 119857371906203)) (node (lf 59928551710733) (lf 909811794372542490) (lf 59928551710733) (lf 59928551710733)) (lf 8523849843) (lf 8855274911780210950174)) (node (node (lf 128654538801323) (lf 108856349065224) (lf 128654538801323) (lf 128654538801323)) (node (lf 5973401685) (lf 891803992932794406) (lf 5973401685) (lf 5973401685)) (lf 3522835) (lf 9371864818334892130348)) (node (node (lf 12416639143) (lf 4563697676) (lf 12416639143) (lf 12416639143)) (node (lf 2105553) (lf 134148204101700) (lf 2105553) (lf 2105553)) (lf 3490145) (lf 9150566955237920948296))) (node (node (node (lf 113811198828687) (lf 1157552657918656538) (lf 113811198828687) (lf 113811198828687)) (node (lf 178126521434181) (lf 9002920913168100835342) (lf 178126521434181) (lf 178126521434181)) (lf 1990771) (lf 9371765728147973521432)) (node (node (lf 8191210140627843104910) (lf 1157559258209747018) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113813078204559) (lf 93461844148260) (lf 113813078204559) (lf 113813078204559)) (lf 8389566573) (lf 7379481348182792060968)) (node (node (lf 12617883818) (lf 1098971775351734280) (lf 12617883818) (lf 12617883818)) (node (lf 6241869899) (lf 891806189405896746) (lf 6241869899) (lf 6241869899)) (lf 3211559) (lf 9150548926545760272430)) (node (node (lf 16711622825) (lf 1044928579017981964) (lf 16711622825) (lf 16711622825)) (lf 15638257863) (lf 3285391) (lf 9298276037806919712880))) (node (node (node (lf 417819) (lf 141303619682340) (lf 417819) (lf 417819)) (node (lf 57729259987013) (lf 7453232287984164061210) (lf 57729259987013) (lf 57729259987013)) (lf 13724918087124272185396) (lf 9371765730346996776988)) (node (node (lf 1324087980348211239) (lf 3355541512) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027448465) (lf 134148203773988) (lf 14027448465) (lf 14027448465)) (lf 2105599) (lf 9371846801737359360040)) (node (node (lf 11745419407) (lf 1044943972181000200) (lf 11745419407) (lf 11745419407)) (node (lf 14832853205) (lf 9076897056040585953322) (lf 14832853205) (lf 14832853205)) (lf 3359031) (lf 9371864823832450269238)) (node (node (lf 103366643761306) (lf 1044943972181000204) (lf 103366643761306) (lf 103366643761306)) (lf 136904835899561) (lf 3449251) (lf 127554154201096))) (node (node (node (lf 14362787998) (lf 1157536166317735978) (lf 14362787998) (lf 14362787998)) (node (lf 58829174317131) (lf 1044919782925025306) (lf 58829174317131) (lf 58829174317131)) (lf 140204444672215) (lf 9150566931048665137180)) (node (node (lf 57727112224777) (lf 1107963581577674760) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777877) (lf 7453250308979743342630) (lf 1777877) (lf 1777877)) (lf 3293449) (lf 9150395803058917769260)) (node (node (lf 63225610018867) (lf 891790796242665484) (lf 63225610018867) (lf 63225610018867)) (node (lf 14967038159) (lf 127550597431346) (lf 14967038159) (lf 14967038159)) (lf 3260743) (lf 9298077849736501100602)) (node (node (lf 8523341855) (lf 78069889269774) (lf 8523341855) (lf 8523341855)) (lf 1925323) (lf 7379409277394614468624) (lf 141300800765964)))) (node (node (node (node (lf 1207006483456327693) (lf 1157516374034399258) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 2105533) (lf 78069889384462) (lf 2105533) (lf 2105533)) (lf 1144046262452797646) (lf 9372080975723843518480)) (node (node (lf 1286173) (lf 141302814277700) (lf 1286173) (lf 1286173)) (node (lf 13960323274) (lf 9076843004048964386842) (lf 13960323274) (lf 13960323274)) (lf 8389550139) (lf 9150485867354883948574)) (node (node (lf 26941055131685) (lf 765703198936973320) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120901705) (lf 9002920926362240368678) (lf 8120901705) (lf 8120901705)) (lf 3522841) (lf 9298276000423524368428)) (node (node (lf 3825655849) (lf 765703198936973324) (lf 3825655849) (lf 3825655849)) (node (lf 23757471850) (lf 909835983628353606) (lf 23757471850) (lf 23757471850)) (lf 3195235) (lf 9372062992111659581512))) (node (node (node (lf 927837191354318991) (lf 141297579819034) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1468220762757857351) (lf 84665751076890) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 974963) (lf 9298077831044803428376)) (node (node (lf 270361) (lf 141302814310504) (lf 270361) (lf 270361)) (node (lf 13893165199) (lf 93465736462372) (lf 13893165199) (lf 13893165199)) (lf 114852675792886373586534460) (lf 7379517376979811090472)) (node (node (lf 34637770743847) (lf 111055640870920) (lf 34637770743847) (lf 34637770743847)) (node (lf 14832853195) (lf 1098971775351947306) (lf 14832853195) (lf 14832853195)) (lf 3162411) (lf 9371765743541136310324)) (node (node (lf 4094124059) (lf 108856349179916) (lf 4094124059) (lf 4094124059)) (lf 1892519) (lf 3482023) (lf 17247862817))) (node (node (node (lf 14295670937) (lf 141298384650278) (lf 14295670937) (lf 14295670937)) (node (lf 48933166948361) (lf 9076545766473557393434) (lf 48933166948361) (lf 48933166948361)) (lf 9298276040563618513076) (lf 8043618171436002656284)) (node (node (lf 100617059377319) (lf 7247855624) (lf 100617059377319) (lf 100617059377319)) (node (lf 8855378520966094717072) (lf 108858899480612) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3187075) (lf 9150512894450206359592)) (node (node (lf 7583703085) (lf 1044946171204288520) (lf 7583703085) (lf 7583703085)) (node (lf 16980353229) (lf 7248314418) (lf 16980353229) (lf 16980353229)) (lf 3506497) (lf 9150566945342316298294)) (node (node (lf 4094074909) (lf 1044946171204288524) (lf 4094074909) (lf 4094074909)) (lf 9150666052579048063144) (lf 3187075) (lf 88520215609356))) (node (node (node (lf 1515673) (lf 1157559256062263338) (lf 1515673) (lf 1515673)) (node (lf 1486246157188972619) (lf 891797393312874522) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 9372063017957968363702) (lf 6862963501421172195358)) (node (node (lf 1044936280432255142) (lf 84665750994952) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1761367) (lf 909818389160411174) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 7527109346167288709164)) (node (node (lf 3959873587) (lf 747682203089190924) (lf 3959873587) (lf 3959873587)) (node (lf 106390194915959185433296928) (lf 135247849947186) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539273) (lf 9150566947541339553850)) (node (node (lf 17114325179) (lf 1098956382188896270) (lf 17114325179) (lf 17114325179)) (lf 68726792478765) (lf 6862963493724590800912) (lf 141303619682316)))) (node (node (node (node (lf 25840603766799) (lf 88521021210650) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450145) (lf 78072573739022) (lf 1450145) (lf 1450145)) (lf 1144046262184165550) (lf 6862900447727854010392)) (node (node (lf 10478164998020239958028) (lf 1157536168196784198) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1695823) (lf 765703198936973348) (lf 1695823) (lf 1695823)) (lf 8523702363) (lf 8855419026968287068190)) (node (node (lf 33538124898317) (lf 1044926379994693640) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564384969) (lf 9076897053841562697766) (lf 14564384969) (lf 14564384969)) (lf 3522845) (lf 9150404811357684154414)) (node (node (lf 3825639449) (lf 909818389160312844) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 1107994367904022598) (lf 1925351) (lf 1925351)) (lf 3342691) (lf 9298239989218691383372))) (node (node (node (lf 9346855575561) (lf 17247387684) (lf 9346855575561) (lf 9346855575561)) (node (lf 118211393167559) (lf 1044919782924910618) (lf 118211393167559) (lf 118211393167559)) (lf 2007283) (lf 9297870667660967264284)) (node (node (lf 1319065) (lf 141303619682412) (lf 1319065) (lf 1319065)) (node (lf 5436465169) (lf 127550328553508) (lf 5436465169) (lf 5436465169)) (lf 140754468700348) (lf 8855274917277769089064)) (node (node (lf 97318524510351) (lf 135247849472008) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698504347) (lf 891806191956049962) (lf 14698504347) (lf 14698504347)) (lf 3309867) (lf 7379535399074901999670)) (node (node (lf 3959840795) (lf 134148203626508) (lf 3959840795) (lf 3959840795)) (lf 1908841) (lf 3277173) (lf 3355713544))) (node (node (node (lf 1745077) (lf 1157552658723962918) (lf 1745077) (lf 1745077)) (node (lf 128107668906183) (lf 7453250302382673575962) (lf 128107668906183) (lf 128107668906183)) (lf 9298276040562678857908) (lf 9371783744745506291740)) (node (node (lf 1384489) (lf 747675606019325960) (lf 1384489) (lf 1384489)) (node (lf 16242098388) (lf 111057922768932) (lf 16242098388) (lf 16242098388)) (lf 3350935) (lf 9150666016837537234984)) (node (node (lf 11879702673) (lf 127550597431304) (lf 11879702673) (lf 11879702673)) (node (lf 6376087583) (lf 1044943972181000242) (lf 6376087583) (lf 6376087583)) (lf 3195205) (lf 9372062982216054931510)) (node (node (lf 12685107381) (lf 127550597431308) (lf 12685107381) (lf 12685107381)) (lf 9150666052578913616040) (lf 3391869) (lf 91270269943820))) (node (node (node (lf 32437673631771) (lf 108856349179937) (lf 32437673631771) (lf 32437673631771)) (node (lf 128657491853515) (lf 1098962979258925082) (lf 128657491853515) (lf 128657491853515)) (lf 9372058511608756486326) (lf 8043564129339985739806)) (node (node (lf 1400875) (lf 1044919782924828680) (lf 1400875) (lf 1400875)) (node (lf 1777879) (lf 1107976775717503014) (lf 1777879) (lf 1777879)) (lf 3244303) (lf 9150422824656682041388)) (node (node (lf 1482805) (lf 891797393312530444) (lf 1482805) (lf 1482805)) (node (lf 2105567) (lf 1098987168514752580) (lf 2105567) (lf 2105567)) (lf 3293515) (lf 9372062984415078187066)) (node (node (lf 17114325167) (lf 747675608032788494) (lf 17114325167) (lf 17114325167)) (lf 62129722466349) (lf 7379517363785671557136) (lf 1157509776159227918))))))
set_option maxRecDepth 524288 in
private def p20238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1bf8389076a0aea1c4c4d5099e0884108841d082e0edc0a842678e3e1cd43974103831606f406a8bb302050996132838904cd109e26684268da7055421246cf887e0bd417046c397fe034a339c145022516c61dc85b088bf117c11746678612091232fc3b5048916c62208bd08b230e3c26884cf070a0a742d887a48a1316e42c885088c9f10f41d383ad0749190608e884a8c5f0c24034451d8b22147230bc3af04d1178e2f186730cbe021c32045e38bc61a54040877a8c2b10fc5de46138c2606fc0e088688c27206c0de88228c03142c26984cf0efe0f0c36145e3810a01fc35245538382041a289c85f1176062c443450b988e088c26784d5071e088402686151886016426a84cf0e2a142c5fa409f816a027a03ac20700ea154c2e785128bbf135426783b5182d16ce15b841c8a0b02dc282454f8bc6153a290c4d5099e0edc0a784188a33064c23b41db8a32076c4488253112d0c5e26a84d301be0f0c18b88b88a0f135426785070782177a283c4d5099e16cc3c944e589ca141a279c5e30a41135e2bc84d709e6006a2e2c5d90b8914660ed82590a31142e28585b08bbf0f1c37145b5913a0a2c45a45b387861b3a2d8c4d1099e13543d8838f0446088410b804d0262185c38c801107fe1fd2285c4d5099e142a28cc2511145142e1fd84010e2913a626a84d3071e0e2c110821d01ea098c1d883d4814b30b40634059899e13443d284d50f42088410b805902621c3c1fe87d2811313a42854059843a088426780590da603d426887a509aa1e841c783850446085c098804d0e1e184c1fe841f0fea003401f8667101e02940a2810d011200c202cc4cf09a21e9426a87a1071e088c110821702620134387861307fa21343fa80c3001a1cec02c86668a232f1c1cb44e387e22eba270c887009e20ba263c397176e09ca25bc22d08bf30b406244598a321784288442989ca16d21efc77109361e7218bc3df07320f720edc7cd0f92093c3e8415788be0e7422c405d8442087407b4057899e13543ad86010e9a0b0c269875f078213443b08c430de60ff42638157085216cc271851300ae18bc0d280b7062e01ca02bc221042e04c402e8753099e13543ad84d30ebe13443b086f307fa22fc22380570e6d01763a984cf09aa1d6c269875f0c021d341e082c309a21d8426384430e9e0e9c1ea83a108ae3084379815707fa076c21485b109c2177c25b834d00ba193a610c74f074e134c26a860107aa0ec41ef821d18411d3e26784d50eb6134c3af86010e9a0f042688761071e0e1445b83fb0e9d1d4e26884cf0ec21d4c26a875b0c021d341c7838518921d3e14e874e98930fec11388988c03133c269875f09aa1d6c2688761071e0e2c623874f07f618043a98445117e09a41d38c488c03133c26a875b09a21d84623874f07f60e3c1118221009a1fd4300800f00b6193a624c43f08a9311e1c78c45870a0a72282c0450a0a138c28980749887088410b8130988308ec61fc22f187b2f4c2b44c3b9776041a61cc38f044608840264c37986608c261ac3ab07ad30ce2b38c318a5603225f2c43f17c930be3d480d2985b14a42b2c5890ac9145e2748516985708b4614c3970aba309e2eb8594883f21d43fa811b1099107620f839f08393096055808e88fb135426984cf076611f420b4bdf851a2f7a275c5d709d52ffe29a8bff0475308e18482469843058c07a4c1f84220dfc0574c1d817a078c0f88224885b1354169842c8fd71fa43f58224983713542164c1787e2106223ec3a308e911e623c83a108f9173627485928b1f138c2e64099982e0262273c4e70b1e0dda60cc1bf16411f6e3ee87db0449305e28e820709ce155a42ac86910ce0892429c85310aa089260ac27317bb2f740834c1387ce2b7a297c3970a5e03422bdcbb10af530461f8853187660e9227fc02b0a62171c27f45b787e60a022aac4cd084e081c2da85b70aa9176e2e385da8b4f175c2d34c0f88660e5a35fc38f0446088402546bd89aa134c36086bd07821afa5e7c441179d14ee2c4857089b7136c29d4c0d82660422605c139021130261e3823a8f532fac296454189aa134c3d444df89be1502603c3ed04ee2f740844c0597b208e2601c4df0a69300629a823d17ff137c2b944fd8bb213f241dc83b11192ff6184806e9077013c41d47d581d61f525fdc4d509a60f541eb824901be08e406885710b1214ca414c04f10511d6626a84d3078a0f1c3ac47a9878a0f1c3d44be397c60e5a2bec5c70af914ae26f852a97f303245fbcbeb0a6d2fd600887f497e70e5c297c52f0bb2165a5f8c0e5018d2f3e26984cf179d2fbe1478be697db2ec42a24beb8bae148a5f4c5d709e52f9e1f284dd89ba09d25dbcbb70af92f9626984d105ea11522a3c5af0a8d1cd6234873497c716742bf827697c30a2c5efc27517ab2f541164bdd8a7e15fe2c4857e89bb15fc1cb84dd0b392f6e11e8bd9978a15ea5ebc27504622f562bc8bd38bae15725e8c4d3099e0c1c23a4bcf861611d25e6c4391109136629c84d90a5e03425e5c28b04612f262188396978f165c5e2c5d90ad514ee29d810697730e5c5dc81089787171c29d4bc18b320e5a5dfc4d90a5e03525dec30905c52eee1cb8bb98a762ede2e38598976b03545d9c539176317642974baf89aa133c0a38418975b0e3c1c5823f04c1) (ReplayFast.packedGroup 6 0x13541f884190296138c02b885b10ca088c1c7841706fe0aec14f885f067e09fc141849f0dbe08e224fc5690ad6175c2ec855d0b2e127c42f839d05c22164172824f0451127e02e83a5087e218434b886280af0174271826707e20e3c267805d09aa105c1bf841902960aec11184e3042208740ca813309a613fc45488a31106062c02b80d50a6a15442cf833f0d9e229c2418bc9093e1d5a27fc3f1071e133c02e84d5082e0dfc20c814b0576088c280839d09fe0bdc36a4501871e133c02e84d507e2105c1bf841902960aec111833f074a10fc1f884d500ba0e9421784cf083204cc27184ff0a0222ec3ea86b111811406108821d032a134c268850100ae118c3ab84910eb9140639b818b08d21cc4445422380ba138c133805d179e088a270c05d09a6133c23b847503120bdc3af422380ba138c10e8211032a088c432881710ae217c42d84d3099e0e3c1c582170422072c0df826110b2093c39f876b08ca1d9a111c71b1076017427184e1042208740ca84ff05ee0e3c1c58221043a03dc130822289ff017426784d507e210640998417053e138c3af823d0ad6176439a8597072e0f8c39b43dd8aa2140a1e0c4ff01a90e262c4850084cf088410e80f500ba1354269838f0716098c1ee42238a82141a02ec3b7075601720a8c86d10e2093c435405d80ba0edc11183c1076a08841088571003a054426a84cf043a0eac1d9841d0712217c3a288a30a26065414f875f05ee099a1e0c22307820e2611082110ae200740a884d5099e0ecc20e838910f2219444686b5027206f435c43c1876a1184108821d032a0efc11082230ae200740a883890c02184c19f873b0e420f0435b86c908ca216c3de82530c19180611183bf08c21ad4108821d032a134c300873b0d6e1af423286e1078a1d9a306c4d309a21e54248878e84470edc2b8839f042e0844372841307560ed4111885b10be215c3bd86c7054e21743a581cb102e1b840df86bd078a1aca111c6e5076a0ecc1d58133044622ec454873b0a0e13443ea88c101a20f8c29a85510b3e0e5c247889d049e1b32111c39f0ae2084437283b507660eac209813309a608740ca822311461d84289860d054e22ac3a584e08c1b1d243af42238ae2007410886e5076608740ca839f076a0eac20984d309a2088c10b877b0e421b1c35b84650316220c15388850e96072c60f86e10d7e18341e286d90d811b2e241846c8d2f0f8c5e4460d8d2e008430646c789aa1b1c36583c707861e1a365c4d509a61e9c1e287888a831b2c2a0475181d6034a3a5c33f05011d2623187508dcb0ed41cf838f0ae200741bf84d5099e107415d8113042e08440e5833f188a09fa36fc24f10b11b2626a84d309a21adc06684650dca1b7c24886c88e3b08f4236856f0b9316bc2e445dd8b5e177236ec05500d11b2e23486b68783134c1e046c789aa134c36346b5842e08440e446b389a61ad435e46b181a20f8c5f946af9776302a1e0c6b10e3a1acc1e086ae8d931b741e086ca8a83134c2a086c88e8b21c409c885e8e872f1429c4733823a041a398c4af0b211b6e1458be68db3124c372454189a61b642a086da8ae30edc2b846c98db21e341e186c88e5b0324291c397184e148a2b8c3b50ae11cae61482308e530cd45f1472787d20cd413b45998b32303a38dc82911051ac626a84d30d611ad61e187668ae308442b886b5073e085c0a581130396088c1c782210156013401845718766201421d8801043a08440ca881103161c9c1d584d5099e0e3c1bf85710576202c20e83e902661d6a2b8c80d10120e3c1c5871b05ee15c406980df04c21ada2b8c5330b1215c4406823b049e201a393c805009e1ffa36cc4d50db11c9614f872382661072390c5070ec11b8628384d509a61b8424986bd0efa0f1c3b246e189aa134c26886e08dcf14ec11e46d98db215043c5450789a6133c28585070dce0f143cb471d87860f1439646b18e661ac41e3872a8e370e8436ac33f05c51aee055806e8d73084410e819509aa134426787290e4e1c9438d84910e4609e439083fb0e6d1ad61db83b30d72200c36a86b48943126425085908d6b085c10881cd076621e4110821d076e214c1d5887110aa0654309818b0d691ae635d86b88b37166c1cb46b789aa134c35b87590e920f0c3a546bb876e0ecc10e8217042207240ca871d076e08441d9821d032a085c0e483ab0c26138435a86bb102e013c42b46b5876e0eac26a84d30e861d141e1805d0d691aee1da83b3076e0eac02e873b0d7a0394428818b107d1ae61db83b507660eac406873110111ade26a84d30d721aec1e086b68ef70ed41d5873a8e63200440884d509a6087410b8211039220140ca818b037a1d0c3a2805707860f0423186c28daf2fcc06946d58422087410b81c9032a1c72363c6d50dae0f0436346e789a6133c28386e68e3b02ac046805300cd099e26984cf04ce1cc423284630e391cc626784d304ce015c23387308ee302ac01d4761843a08440ca851300ad1d7e60080d48db70f0436d475b97e603523a9c59f072d1d3e2cb83968e9b0bdc11e46e18f5e1b841e387908e770e3c1c582608e6f2184460818b11111cd621b843b11191cbe251849b0b211c7e06a818b11091c661f68c148e2b10dc5e0470f849e08b2379c79b0f320ff438346e3872e2f1c11c4389873e)) (q (ReplayFast.packedGroup 6 0xf945e34235981a14641c7838505260e2c1df826117ca08a402b872307920a2c448886b0a1609b411a450b89aa1344285426d886a21f211ac3e50e9e1c945e2826d04690f26110821707911c8e1c5838f077e098402b8221042e226c14583c9879204a4381451997ca08a460688bf0a32015c43a83ed114a08ec5e2874f086a222228cc38b071e0efc1308be5117e08a402b8875181a017426984d1099e0bdc28c84751182120c3cb88a70f29146643a84d3042e084422088c10392222424181bd0ecd142e1ff84010f210f2626a84d10f020ff43c242298a3222d45e68c0d115a146445a83bf09a6134411488af095e120c39d87948453303444f8519116a22b402b886f07ce1d3c5e285930fc20a7c39184d5099e10741e483970aca2f045e184d309a21154172850b0b220fec11488928a1704cc45a889f17ce015c43788ad07ce134c268838f070a04240828493184d0f2628583c917cf118c11d472380ba135426787228a331f8414f889f181a017426a84cf0a322f9c391c3a3082d146602b886f115a0f9c02e84d509a6133c2b98bc518061d3c21784770312146442e872301a91466269805d099e10bc28c47e1981a015c437889f115a0f9c11c8bc50e9e10ec44247dd80ba308a20fc41f0fc220f409087dc8fc3047409287e08e4b1d4c1cb84df0afe1c92606c3bf03b6092402e8666914f123c24983e909aa133c4538753053e137c6064c3f872e15fc3a984df185930ce1f48c32987b10dc2d888c0986701742ef83f109c604cc1d28861085e14ba613c3ff184d30b61f484d5099e09cc358829f0e5e3036606841c984f0a4c3d14c2187d22f1e3a98bc109be15f45e3872589aa133c082872504ed307e2c68512982f06f40844c1581ca0342607c431072d301661482288eff0fb43bf47a981ca03143d480d08eff1dfc1394bff87d2131a5fdc2390b992fd621b889c97cf017426984cf0f9211d2371c24f0dc52f6e619822c97a3017426a84cf055a105a29ec5dd0a791b2e21886ca8baf175c0834bc9818a14a45e48526979f30a41174bc98afe2f0c13b8bc78e5e041a42cc2730afe21625dbc30d048d2ece1f684c6975f30bc06248b98e9e164c1e6403980ca00e2454cc0504e5229e247849117c522362be848f1781127624a849d0b2121b612784b690d3046c29a485b849e216a432cc3d0471216e24f823890b310bc1cb4857869e0d0242ac1fd005e09f20fec1fd015d214e240846c907f15f4139483b89f61602417c121187520a60c580d290470bdc40dc2e505bd205e579804f1495204619686ce8f9b0a2c3e647a785161e9a407c48308992026147828b1369201e147828b1335201650b825111c5200e1538272859b094447f4243859a090a400c12100311ffe09086c88eff1dfc2c047d5809e2aea12ec2ab04ba090a26dc4db0a4d1ae608e86b88fa70a2c3e8cbc1072e15f42b287cd84ea1ef619687bc8f930bdc11d47bd85c21ec617282308f4f09cc3d0c29f1845156e124855a8f3b169c289479997d61df2079c0f301b11e4e1d887928dcf0e5c15386e68f2703cc0c780da8f1f14ec11d41438762050c078c0f101b11e361c4853e8d732f0435c85128f1708b400c878989f6159a3c3c247048a0a7c12485be8eff137c082477d81c603123bdc32d04ed1dae09c80d48ec3144411d47598516131a3abcc290ab91d260c080c88e8b2f0409c8bc302091cfe127823a8e6304e4082472184a608ea38dc18901be036a372c25911f51b86241844e8dbf0a9c5ed82728db302ac01846d58852109a369c29f098d1b3614786c9807e0062363c11d0d791b06128823a8d7f0b3435f455b8ab6090a35fc16b1835165e26085968d7b03bc06246b997862fac2d746b781be036235ac4f90a7d17860a780d88bb3092411645d797ee03122e7c5290a7e16ba2e3c28b0b7f2f5413945bd8ac2167420445af818a04142d4c0df026603622d1c4830e9e17142364403895a108c201458982420a3c204455b853e09ca2a8c28f04e502d6153823c813302d404c44cd80ba2fea0a8c05702a1121e26686d2890b132c243409d816a027204dc0b5013502de2658484808b02e4022404181720102039c0b700e5109626684248a1f156c287451f8ab6147a2a5c5510a9513ee2a884fa89e3154427844f98b1213e2277c58909dd161e2e7858680a3178402845a18b5e16fa2cec5c70b5113de2e384f68b2717642d144ed8bb213b22c6c5d70b79162e2eb85a0872f16741cb43778b260dda2abc58d06ed14362c58376840f155c10340518a1a0142287c50f00a102ce26a805d099e105a054c0b30151010e05c80428d6701745e8404d81820132024c0c10091011e06080468097030402546b187da09d2246c4d30919122e269848a815f02ec05744c5899e131225fc4d1097d12f626884bc8977134425d44b989a212e22efc5df00ad173602b886c89c70edc2714559840e0ddc2e685588d2f047429a460d840e156c2ac4601815600ca2cfc3b5056e091a2cbc423083116560838171019115c607280d28ad70fa41f583e3168d1576145822c89d3017426a84d309d20f5a2a0c239178a149229ac5230189144e2ca83968a0f0cb45f14503987a08ea280cbd904ed13fe61f8238893f30f411642678156025202bc057044701745e7405780ba138c133805d099e) (q (ReplayFast.packedGroup 6 0xc1eb822107aa015c10e80f50576055c14584af047e0e3c1c2829300b2124412483e909a2085c0948317087e115417282d90456091c2b0829f107d08fe00184d500ba134c1ea824907ae037c42784b709c618a2114c4370006135402e84d307aa092423e41838b6222720abc2bb0422015c61e800309aa017426983d50b6208a443a88c111321edc12483d701be0efc1f484d117820e5c2898c21178615f42b28beb185a08bc14282e5109a045c08c80c702fe055c45f844b0892060c2c887af09861552114c2110006135402e84d307ae037c61982ba84230aec1f48057071616c41088875187a138c2ef886102661d3c39b8bbe84230e2c02b85b100060174108822910f20f04461422984220e2c1148003181a0aec1f484d309a210dc20e8877087e115411f886a883b000c02e84e30bbe0fc409983a5087e218c20f888a847f0b941458c0484230e2c02b85b10452303415d83e9086612bc108887909061d3c2cd85930b420f3440784d309a2088410b8129107a030c38b4211895e10cc11482bb07d2303402b85b10576017426a84cf043a084427183f1082e0a7c0ca823f0b6a131a11fc59109a61344241875d0f2a11a411f87aa878310fc1f883a487170e2c24e82bb07d21b4461f438b85760fa402b805d0b620e2c1e08437178215f428243c18b6a23021c5c0570b620aec1f4873509b908a6114829f0fba015a114c8b705760fa4114850b04e508a62be82bb07d2015c2d887151175040e17b82e280af08841e080cb0006017426a84d3043a11dc0818057000608a426a84cf10e20e2c266829f08391336001822900ae21c42d982ba82070f04001822900ae0aec0998103099a21c445188b707161dfc610828b085e13845fa44cd8006017426a84d307ae133406f88a50b9a211c1f2811d1791040e26783c100ba135414f841707c204cc00182290446180402b88710716221c08188ba8c0308841e080cb0006017426a84d3043a11de07a83d687830f0423b80030452015c438838b000608a415d805710e20a7c2d9c5b30e3206f444345b3916e0aec285c28b112d11de00182290782217c23b850b000608a445b805705760e3c1c28221042e0a4c44b828b025a1c12285c0030452228c15d84d5099e0a9c20e814f101911de001822900ae0e2c43843c1800613a215dc003057608a427488aa85770aec456805d09c621bc1f3847701b2037c1e08697109111de15d84e310de0f0409988ad07ce22141bfc1bd17710aee1bf82bb056e1f721e0c4370a150dfe1e0813305762174001805d09aa134c1c2837f113e08a445583d707aa133406f8249053e03440598533074614ec11d82f705c630e4300834087832174456800300ba135426984cf0782015c44f822910de22ac1f383d707aa037c1248419083a0e8c14f82390ae614ec60180d3031211dc45a8521886e0e5a1e0c2bb09aa133c2d942bb90ba22b440582bb10de0f9c44281bd08761aba15dc88500ae2174405805d09aa133c10e82110b62308c18488b5032a0a7c037818b07e210640538133078103de3bc807f0ce1000e07b8003073a1b4c45a86b3000603dc36988b507361354267805d083204cc20b829f073a0e3c1bf82bb113e1484270885c8da7000c07b88ad07c610dc5dd800301ee133c1cd805d09aa1b4c271886f115a0f8c20c8133020a04843f746d3800603dc267839b00ba135421b88ad07c61064099885d0ea6300c38f448f97861c5220fc18b0eb50f0e0de8888862f135426886f281ef1b4407b84330dd103de001838f070a0a6402c8217044204c41cd84d5099e017420b829f09a203dc1f48317116e212c3f9812504e622343864317842e08840988003071e0e1414c84cf0736017426a8417053e134c1d388bf109e226c3fb812504e61c24385857917d62f4c062822d04920c5a07bc003071e0e1414c848f077e085c110813109a208741e1870d01ee138c20f448f87d2000c1c783850532016424786d28dd70f9426346e9899e0e6c02e84d5082e0a7c5ff46d18442087410b82110da20a3c37487ea8da7133c1cd805d09aa1b4c20b46e985161b4644c828d0fe9191629180c68c830a342634629917e047443b458f8b1e155a28cc6b910d5142e2d888b48a0b1e8413b43c389aa134c268879f0da20f0c3d1447d851608b42b283e5072d11d65e8805687931e7420443c5878a03121c5c641116d0b0e460811d10a10abe2ce840684f3038c361426d871200aa0edc33f04fd0686084878d0055000e1cd80b300060c241cd81a105b2311c13f41a180ae085c10881c9073a135426984d104420874170833f04f2184c0d083a7030e04a40ed86f90dd61bf437f86f70e0211241fd88be83b7015c20f41a1975a076c02b8613042e08440e484d509a21d943b4876307f620dc027888882ab0bd416f4003873a0b8c2698279067e0b7c1cd84d5071e0e2c1bf8221042e084402f86dd00aa016c057885502620134157810f04c6073420f86130dd6191437d86290dfa1bfc37b85f70dea1ba40d0831102aa0b0c00780030a0908d615388a8845308a428c83e517ca30341df805d09a6133c1c7838b070a0a4c130823505ee09b444d828b00b21e0c23188c308fa11d414f885884db0e3c1c2829307160efc130805700ba134c26783c90516142c435826d085e10c423a85b484db) (ReplayFast.packedGroup 6 0x16cc33884b1096a22f443985b587e2193a2d9c07f069a1a8a2d8c0bb017a02fc311807f0c39163e26581a50636163c24245a5818202ec05880bd017e1a3430387790cae18c43bb84c9069a069418d84850ba2174c21484270eea10343b98365057e139a07bc0bb017a178c1c38215097e03dc2d280bb0d1a02f403e865681ef02ec05e84a3092603da2d2c0bb017a124415dc2bb0d251646415856f8fb20a3c419415d82ba04c22a1c11b0189134e16584d28a5b093c3b0451b87e2106a28cc3f304f9142e0b2804c8a0b0f9c39944b787e2052c0894457832611d2165c2450596091a1fbc3f708a10dee13f82c9050105262c98524827f052409f805c84830dec1be82470c2e09021c1c11503df06cc08841d985de0bfc16e419d87de0a02093c3570971042e1db8147083503d612480df07b5035e19f87fc819f094407184b6813f02ec05f862e8133122422b405f895e10cc1e440338d620fb45ee402189120f6a00fc0c1017600842f780cf0a321a0c00f80330cea035c33e80310fae008c3f48099178a02ec05f809e804303d405d80bf0f721414285805f0042027e03482f7046e0c243f6405f8f72141428c80cf003e0304301810b0bfa017c305834b062a1f9406085ff041e087c10d82150fb606742a2854309da2fac00480c9034607640a8809e82171ee406787e9017a02fc0bf806105ca042c1c1822e8217083c10f821b042a1f6c06080df01de1fc41d880d9018617e40858126833b05f421c81930ff103d600f87e90436030405e8215043e083c05f85690ade2f4c2a380f501be00cc2f487b9019e146428587db01de08bc3f882e5076201840bf81870fca0e9c0be83db087212243fc40f5978a1fa404cc21b042a087c10780f50fb500ce00087b8803f02fc06785190c5a064c00f4021818202ec14f802100661f5a00fc0bf017a186c05d86210a1603042f280cf0a3218b400f862b01ae189c0ac87e50a361ecc10787f9087201a417b84170c6a0c240f787ed047615bc2a3817d009e075c0ce80988a1702ec05e81b300fe02343ec40f5817a02fc292855f0b21033e3f4821b018202ec10a821f041e02fc3ef80f50f721f6c07185f50cea007c296850b019d14b605e80bf0a6614b42b28beb0b2308bc06382e502fe018200fc0c10176007a28dc0bf0176188405e808f0c6602043ec4519817602fc285c18900cd007e099801f00621f5a07ac21b043e03d2282c21b018202f410f80bf0bd2186c00086430a0a142c06b80f48a1702fc05d80668a0b02f405d863b018217a4018864d003e1f5a216c259049e1f2a097c259090608bc21683cc825704ac109812e89d30a343c5442782b60b1c213432386460c7412244e5877a0d041b48303048d10b62b285a4848710b41218c1a89c70edc2f044e187de0acc13e44d583220372269c269048913461a984be842f0edc10b441786d613120ffc3f303fe07dc08941fb86e607ec2624161882e10840b08c1a899f0a3411644cd895e1142261c133021d12861f8810e893b09641164477807e002223ac3b7029e03721c1c46900110a6e5af825116a90a5e14d8383052d11a6278856688b3094411641ad835a019a1e1c3bd01b905160a283f1076e0f0c339441f82260784087441d827a05ac06c43c1877a03641e08112878703641e0c10f03e206a40b142258226058c08741f587e2051c1db822503ea043c06e80d9031e058a112c3f104490e4e1f9811082c7058c0f0805c871f030405d814500610dc61dc8bb686df0724046431f8f3214b2115c24f079608e429d85a4844b051c089422386de02ca10bc41908421afc06c421197622f1411d846701a50746185844105bd004e1b881fb08e61312008c011001e004c2fc40118c8e00442f441cf863e0ca4036415188b201ca001c003183902ce001839280bb000c1124057839e08240e84003845608440018057088221e202bc22b0746015c5e880030b9a02cc108815100ba1284397829f042e134c268843f10ee184c257874f067e16445e287ad08c608f2001c05704560e8c111800317a213a2111c05d037a128402b822b074602cc14f8bd1042e221c441874f178a08e412987c482a30174108838e80bb08ac1d184d5099e017420c813300ae02cc14f8bd10422000c269815107aa09241118875114a0fac08487430471088e1f1800309aa0174269815107aa092411583a3099e106409982170e9e2f045e28bc30212015c11583a301660a7c5e88bfa82a3015c11583a301660a7c5e8821707820f8c11185cd0e9e2f140a8823884470f041f1822b07461354267805d083204cc11143c184560e8c26a84cf00ba10640998211042e21d41f58bb8871f0f0c43a438b85060e1614f827c862f307c22642c38366044a07bc0f70d450aee040865c847f0fcc1d2422b80ae000c02e822987de0e92111c217177108862b285c0843b114461885c2842f088c39a40a5814a08ba108c05707e611d20c1c7a1098d055e090871880b3139428d40578422000c26a805d09a60f5c110821d01ea138c15d815703060a2c114838f070a015c14984d10442085c09480590e1a08ac2d882c2845708a402b85b110f1060e114818300ad08a626984d500ba000c10883d70442087407a815705760fa421b82291082138c28c422984220aec114815680b3084426984d500ba)))) (q (q (ReplayFast.packedGroup 6 0xe743e6421d85f6087411885670ac614ac2d083f7019108761fc83f504390bee2cd87530e561684295845108020322163c18902f90afe1f2828b0e550aee1278bce85330fa41f18a2c842306f4108429387d609ce0de810684bb1f2416f4211823a2fe4282420785ca0742102c25101c60292101c59d0ac108061f2875883ef0f041e141f588621b820acc3e50b1100de0ad803682530eb40ac40fb875a04a207cc0fb043203e2085c3f1021505160a2847483d702ec0fa41bb87da09ca0dcc3b504b9068e1f9827e83330ef4123418d877a09120a9c1f7082d04b61f981128207093c07bc211079902de1968102808309641174037858e0104284803681630eec0c980dc813b0b1c01b4091817602fc0344085976205dc06a407f88820c2c171406b88820c1c171403782b61092007c43f05c1000603580bb017a0244000856f10560a0c1f7827e800302ec05e809100d620cc0008819001e0474409400f801e0e441c3829c801f000410a821f025a1c1c37b8215070e12fc24d870c8003000404e80bb017a024403580370b2208541c387d9001e00343318653093612fc332400f817602f4048806b013a030401b85910c0a183c0608215070e126c25f8610800302ec05e809100d6204c04e80bb017a02440358833006e20ac1f28591001e1ed406080b1042a0e1c05f807f097a20e425784090ede199430886370b5616b40f581d30aca14ac412822d018a0c64000407f817602f4048806b104a01ac05d80bd0122021403f809d106600dc41583e50b2203dc05b840907be1244249876c816f02ec05e809100d620cc01b882b07ca1644042807f01ee101c211809d0702083c26280b702a62fac2898497092a1db20acc3a709120f520a9c3b3018a037c094882d0d7a1eea094c3a709120f5a07bc5ab0b5a15942958bcb045a0324172817f08ba1eec1d38259105902de03f806b017602f4048809d106600dc41583e50b221dbc3cd84a5079102761c3803707220a4a042c441017602f4048806b006e16444198381042a0e441c3820f097e131421f8839095e021414c87a4810b02ec05e809100d620cc25780370b220e441c3808509460a643b74085817602f4048806b106612bc01b859107220e1c14c879a806f0fcc13f82830726045408985b7017602f4048806b1066104c1568147104e205401b83a500be20e41d38813104a20b403ac0e510d9017e1f1805e806f0f8c217843f107212bc1e4400f817602f4048806b1066003c05b83fd07f608541c88387043e00dc042868d0d1219dc33d849100ea1a52042c0bb042a0e441c3821f0936124c34c86790cfe1a9403ac415052616dc0944037817602f4048806b1066003c05b83fd0182085410f8133010a126c24985f10cf21a9401b80750d35021609980bb017a02440358833001e02dc1fe80c1042a087c34685ed0cee124401b86950d1601d620881130251003e05d80bd012201ac41983e3070e085425f80b7010a1ed43518693068e128c0e984a50d5601d400781b9103d003e05d80c10be6056c05882070a3a0274006800f079101d605f80bb0c4a06640d2868500ea1aa201bc133018202ec14f8036816f01ac05d80bd0122030410a8387097e03dc0a986a30d2617cc25186ab081e103405b80370d01054e10f839101760e1c10a84bf00d602f404880f7183620cc1c0820f095e20e40ac868d0922054c34a4159870202ec107849b09261a940a9c4c50816193a07bc68f0d3e126c35340b78176103403f869c810f147404d4037806e021a042c0bd017608541c38085097e18fa043c0230ff9021605d80bd0c7a126c31c407f842a0e1c25f40018346000203ac381041e11c426240018002056403a406b870202ec10780bf01ee131403f847108de01aa040c5570b0e0bea03fc0f7070e085425f80bb017a01fc0408087010a126c31f40818702083c2628461018202f41028153016e06ec04085e7058e0afc32c840d0ca902de0c6831b034a0e1c10a84bf040613241998331018202c405e8391043e163c27383bf0ba6306c05b84b30ab2080404085e702b61962100c0c1017617b40ad868e82a70e1c10a84bf040606341c0820f098a11841008152840b02ec05e86910102196a101c0bb017a0aea100c0c1017a06ec04081ed0bce192c163840f0cb106ee06080bb0bda0b1c15f868f081a1a2a0c6c0bb017a02fc30c80810c3d054e1018201040a0ccc19880bb016202f41c8821f0636163c27383bf0ba616e460d80b7095e109434780810cb101fe1c0820f01ee13142308387042a12fc0608391043e02fc0a98c1b06ca01fc30387790c621ddc3ba81a50636056c163818d036f145c039407f818202ec05881b7037616c403f86a10d4617c41b1869e86cb030405880bd017e195c338866f0bd6187433681b703760d8e26481a50636056c163860d031b17542dd80b7095e10920a9c381041e03dc2628461070e085425f80bb017a0efc2d281bf036e06ec25881530cde01fc35041538b62118406080b1017a132c0d2831b090a172c2e885d50a9e10a430684b50b1e16cc03f836506c617ac334866b031a054c20a84730c9116ce06080bb0be2109c0a9869f081e19fa25ac0c1017612d403f85f1084e0afc34f840d0d3512d606080bd0bd6109c15f866d081a19a2258c1c1070e085425f80bb017a) (ReplayFast.packedGroup 6 0x2aca181c11d023627420dcc1b9084a02cc1818241856a09020acc12102b20bc624d8106815b0b3c178402f815a02ac0178113083e072a216c3b51845105648c89230302241a1e9c933049e24d214dc29b079f094c12c8b5085570aac05941d583aa02ba1cfc1070a6e2fac3a44391838206f44bd438d871a049408d8a62871b260c08e8978870f2b7c4ac82f706120c2c5cb8ba9070e10dc2b48573178a2fac601874f07c215ac1e08b1502c7051c0f583b70226128406c84d5035a058a1c3c6c1170901560c9830b03a20154036436f877a0664165836901650d060558068867b046c3a441e3823603220e4c08f03c6072217ec3af18462ef4184830106d20bf4165833901650cce1e9841508f10c960c580d517da05f218ecba703022b7a17ec2df09920b8a000c0010639088e000822285b300041cf41f7800207da09fc001027d0896000822482c700040b140b3800202ca02ec00100b90a560008399048e0da416582df05fa0cca0d7c3990326036c23d83cf035e114c192848c84e30c1419e82e284c3173c364421f8866129210dc43b09b90856092805e841f046c26d8542839b0a3435841c785ca2f5a06bc147094103062578490817f0cfc04740bd87ca154205dc28d04e1004608a84a0801b038c0634001842a083c0008011001a0fcc10a820f067e072c2688110813f04741e440118682085410781c70022219c008809f1102207c1c680bb017a0e440e0887b0f82098c128868700fa1942048cbbb0aa5007e24c817c802302fc25d842d07220e3404f809104c2003419f836f003e086c060821f01fa013c06b882d0f76204c01f80ef0be9003604f809106de027c1c8838d012209841c3801f052a134406080bd00221984304800d0e05024621680bf01220b6416d83b10bbe0e9c1d283ef07e20732216c215041e000600081cb017602f40474271854e02d45ec82708703038c068436f86de10b4447410587da041205fc21b0176083c05f806700d20c2c0ca436f885a225412987c6839b0d041c08215070e083c0e64341817602f410a820f06dd07360e683410001134610a821f026112fe09c80d0885b10b43e78251114112ee06080bb029e00c224fc28d17ad121e12886c10522127a193c4bb09a2066c25f432186420c9c16f42f182d20132160c3b101b908ae0e081bd146d07560fc806c83370bc4007418581ca093c42d822b0c3e08e427f82c10ad215cc5f5858b1806031c1e680d301a207540cd844902da06142a68429090d187e42d83ff045505360a684d48c3b0ebc1d2461b87e20edc20e8418863b0ff418e461987e6043a30bca41095e290a1cfc3a1073e09fc17082e306aa0c7618e82228c270a3426e4607851a09d213cc25104f100e61da803881330e9c04c455387d6154a265c3a70c0d104e1db84ca871f0fc42094301875e0c0218dc3b9063505161c781448c230f943e6424382d6090a10bc013042d11de12c80ef08ed180e2c583ca821b06cc0864099887a02622a7c24f0c0614ec2b2854e8c1f093c07286c28c1b092424083da8c170a2c0194607887a122422a44a587c61292302c3eb07c62cfa301c5290a660d92300c3eb07d22cea2ffcc0306c9008606f80208bfb0a344d145f9851a046c01945f3830208422c3c17f0b0d07de0a383f103ed116e21e848908b517c621b8b2c8bdf10cc510435786ae0a722f6c3e505161e1a2f5c437158917a621b8a228bcf10dc57f45e5886e29d2293c3e70a4d0f161488125078909b6099826c8bc30fb42abc5e10aad178e08e81048ab70a2c1f2855a8bc30a2c2ad451f8a3e16122adc5650afe156c116436581ca0d922efc0bf042a02f410d818700c116be0c08b9c8a4f04742d742b7855e08c201cc59f056e053c23a84e30a4e00e2280c2a70a0202d22eacb87074e2e0a2e9ca3f074e290a2e8cba3074e2e9a2e7c4f90a51173657083a715b9172e0a580348b87048408345bb824216422d9cb6f074e2dd22d8c29f0e99163e2c785128b4b0a44387459187ce041a2c7cbd30e1d1626128851c8b0f12b4248456f87c6298a2abc11d0b9d0e1614183850471153e11c838b0e1d0d9606283651829149e0b485168a3b219422c451781b203740d480fc863303bc18c450984a208e21e2c3971782144c2b2859d17d60f1411642af855e15821e2c3c5080d139e1278beb17a6162c062870f07fe0f2a265c14701b913261b488568987092417b818c806f00dc1e544bd84b212f2020cc29008112f607780a48823093c20844b987c630a225ac0c7001613bc29444b381920fe422c44b181be031a1fbc3e907ed129625784aa8947045402f449587d214b2248c0c9090b10242ce852688e711cc1f1851288e7163426644718a221b0217ec39d07320bf419182de88df0f94128875685030cd426e422385020dec11141ad831e06b406d445d8326036a0afc15f0095109617e825f03190d4e1a984b8882f0c2c23d4413828e107a208c25111d1103e0a380d8881b038c005440b85ee141c171440184a208ba180c25f060209121fec34f06aa09fa1fdc3ed04ed0fde51683e714210fd62b4823a87bf0bfc16f43d593ca013c4fe43c181c61df40688365822a130a1b1c3e3072d0cce1a780b2866304540f7c1ef02f90c6e18682448633031c22483cc840f081c15f42fb87ca0e5c2b2857f07ca)) (q (ReplayFast.packedGroup 6 0x174421a8397092a2c4c06d83eb031e07145a3449587362c542b587930389007e04e841704a2007c18582f705f60c741c3838113ba027421c846784a21b042e685690a520e5c5e984b2882f0bec18e843b09b60e1c5698417172d113e2418148882f0f8c29180c9024a273200fc2fb063a136c1c3809d05ae0e7416f82e50876007c5cc8b97095e11442d0856304620a444e6401f85ae0e1c17d843b073a0b7c172831d013a125400f82c787c6256200fc38705f60e7416f82e5013a094411785cd0abe15242e08bc50476007c25d838705f610ec1ce82df05ca0c741f18467089e11442408499058e105a25dc3e31751007e1c382fb08760e7416f82e5063a0f8c00f846795be01cc2e8401f889e1144233801e892b0e5c2cd85cd0b42094424a84cd12b51256128895885f7027417d84950aa212ec18581d10a160fa421d854c8aa310e424a82fb0aa202722a6c3970a9a1734153825111d515462a883e90a9915461c3839d054e15442e6839704de08b42af8bc504760bdc16f850b05311546128855111ad12ee24a809d09760a344f144bb813a10ec25d4495892a027217dc4db013a10ec17d8551851a12ea0a4c25901de031c0a483cc882f0e741cc84168a0730bc06342fb85f6274226ac32d17ad0c7626a831d02ea027416b850303020bec4f0450389aa0c740ba809d05f6265226ac31d070e0b5c26a8181132513561c389da863b136c1c382d709aa140c26a8175070e027416b85510302256c12885cd072e0f8c18e45cf87c62b7a2e6c39d0a76159428a823a8b1b0d8c4ac4551870e244456f84b9852212e422c451585ee206c11745039732060456944e787ce20ba0e3c2df065a071a26ac09d051a05d425dc3e9073a1f4210cc11b18750716088810f038a070c26a4213842608640c344ab877e0ea2214c3e50516163a1c5c28b04690e161288381852204945ed4313853e0a0c42d41f58a76159411c81a5871608b20bbc74f0b1e2f141c2402389da2f141298023047102760bb8387070207ca039c0ef04a6031c2928bc509da164c11d800b00120f2c1e68313034a01cc04e84290a2907ce1f18b8482ef0e041c381770baa10d425d8b831592060429180c701920454092811d03e505de25d838707020b5c1ce817705c20b8c5c3843b05ca0bdc18585130e9e2e242c685c503e905de1c3838105ae0e74196817705be0b945c3843b0a262f04257858d0bb6140c2554177865a0e1c1c082d705ee2e1c21d830b0e9e2f042578b890b8a176c0bb84aa89770e1c1c08b84870f0e7419f84bb05c50e061f4843b09ce0e1c3a98c030a9a0a7c1538a270ee2053c0998b07159a0e044a3454d872e14ec1ce8be3016e08f2273c38709b62df21c3c4e7070e2fac1f2843b0a25142e05586dc835f0e7418581af03a107d6365816d03e905de0bb86ca89cf0b5c1d4839d04d60bf45638acf086a0f9428983971782163429d85db09ce0b9428582e305ee02d44f7851980b63092285c435065a12bc252850382e21142273c3e5073a0b8419684dd051e263a26dc30905290e1e16b838702ea06041f2826b073a0ea417e8b7f09b6272c147851309ba131c5f4832d054e006c51480971849136e09289ca870f03240638115024a04740f9838689ab04f402e41f3873626a4088810f03e6070c46880e313361e4c09e87ea870f0b5c1d44367983e113a16bc36709aa0f941c3815506120c2c16b8b810d9e10e419682ff13850b5e0aa84d5070e0b5c1b382f70d9e0cb421d83e509ba0e5c147853b0476094c46844d582aa135425d838705ae0d9c17b8ac906120c2c4e28b7b1712049421c83e30e5a144c1cb874f02da2fac29d85c508da302406244d5870e0b5c1b3815505ee013c184830b14ee2a0421c83e3072e14ec11d825311f10e1e1c382d706ce055417b804f06120c2c26d848d14762a2c21c84d489b705541848387009e25fc0aa82d706ce0bdc26d438785ae0d9c0aa82f7070e136e21d83e30a590e1e1c3815509760b5c1b384d108720c2456989cd09ab0f8c1e244d186160c245cd449588760bea182cbd30afe184216bc15506120d9c0aa83a7009e0b5c53d830b0d9e12ec5c689c7065a2e0c21c8bee85ff0a3c26e42d786ce055417b83a7009e0b5c542830b152e10e41f183970a761b0447f42d786ce055417b83a7088612ec1c38b950b9a1b3c17f8305067202cc4eb829708760a4409283e30a260e5c5f48bd30b4e14ec00c822d080e08f401e824908460a7c16b438785ea0d9c1ce82e1065a10ec36d4217828e085c209436782aa0e9c221804f06ce2e2c54a86cf09760cb42e889df08760fa4309436782aa0c240aa839d05ee0bd41708367009e0e1c5438a7d05fe0c2c1278a9b047610e42b4852d17a61c3c1418495151e13261468982892b0b8419b80b307d6298c1548518870f055417b84bb070e2e145be843b07d2251c1cb82530f1d0e1e0aa82f509760e74170832d070e2e5c21d83e90c2627421c3c15509760e1c0aa82f70876125225dc39d07360cfc00082e0891b093c28185a487eb096407784e707e9008e0118008852b0e7414a82e282a30d2c0a8447b872a1b7a0aac43f02a905460a8809a88f30c2416e445386da02ba1c6c38d12ea28d40908a4086570b4428541b1865606c4245430388a60c0c59f81251355114e56b89910242) (q (ReplayFast.packedGroup 6 0x846272834f0c3608422e9c4410ba5186e18482df087e2a44309c1811479167e184859e842307dc51e821114bd1826172832d08f117fe127838a80d70a2c035436387ce1d121abc27f06f60d5a164c2c906c517ee0de8c3a8393072404a457b837a10ec2bd45f59802034a2f1c11d023626f22efc0c30dad17561f583e91649165e22082e100021452035c44100d506fe2cb81bd037e298a2cbcb29038229c226cc45b17ee1b1a254c4d903b50cde2548597080909f61f7827d04fe0aa419b435587420e8c20d4351895e2da2168c35106aa0b72026c16905a2013228fc51f164606fc52e451f838206f453544d987460b8226ac11d09b10c1e28f809a838f074418582e509aa1452035c307038e01aa169c3bd05be0b4c171425f875e0b2c12f82448ba70eec035830705a60b7a16cc33f05b116fe1c08a6289770f8c49d437186e212ec2df80ef1609090e1e88242855f0a44157822c866f0cec19b416186d605822e8c5d1038206f453445d19832296a2e0c4af0bf516fe07184ba855b0ab421645418a8225a42a689ea8b0f048408e898e84bf097c05944c382360a34002838287a70e1426183d285ab0b542c384ca8b7b0a2c20440058a7e14dc27c856517d60064116800501890dce1b984c486330f9c12cc11d0bad04be2c58beb04b203bc18c812e8b6710dc1f487528b63035414f81330ee1168e1728c408b1b0bdc0aa4585861627020fdc3e517960a2c2de4013802607ec123457b87d61aba280c2f7065a140229ac4390a2514ce08e83e70a69112600f89bc85cf0b9c126822e888f14a429983c08737007c2d941678736043c20f81670261111622284470e22112c38b44478892111c38944458de21bbc22286ec8ac710d421c8ba08aa314ac2ff4337866e02ca248c181092103de12980eb0b2603da281c0e30a050dbe2158c3480df064c03742d3869e0c8c1b740fb89120e9c1d680fb04c70f6c1698262892303bc063432588720c921e9c4310b450cae1f8832a862b0f945f0419f862a067a0a8c31502a107be1f581ee879f0f3c1e9445b87ce178a21ec3e7092103ce1d880f2827b04f430d42d5874e116a0a6c3b70299079e244843d074e11540f3845a81a304e415380d10af606ea024c2d5009106a6092877c81fb03f407c81a9078515062a0811b023a25c22a6c11b024a284a201cbf30ae10dc625d894501ca246a094c4cb080604a2199c78f0a410c6e19c82f305b90c3618d8371061a0ebc0c980b1066611722a0c965024227d228ac44105c505de12781768657052c087832b0069136609c84d90e6113361de80d8836f04943664105823a04120cfc19f05d606dc2c244bb921a2b2c0758aa283ab0754034431793de038c472404b886a060418b402d809600b40b480d8894b110425244b3849e145439f42b585ee0b9416e42ab856a0aaa1b1c355016500b6167802c80430eb41d3802083f323f4145890083e310cc1b1408d83e207e4046438b87ca0e2a255c7710b621aea1b6c36d03f912961dc8307092b0b8c1b4c2df048e0b2c1b4834f064602ca248c29102421022243c2a70471057e1488458805b00b40af4467859e02ca1c2c431090622e21c1c11b0209069e0d381950412061a140c3e905010dfe0c58750863b094c2a086bc82eb05e40ba850285af039413cc74f0a262ec45f5838301a509a614685be83df10ec1bf41af848a01a403c8268803f0c7400f82d7009e136c1c281ef035e2a2451d897f03020e020d7c1ef009e0b5c00f8279035e105c18e8385092107be02782d7003e09e40d78417070a136c18e839b07322a1c5208a99030217342948549018e032406f8115071a07bc06d4417887210d454e4385873a119c16f82e509b60c7400f82d7009e0e14243841709b6007c027849488cf136c18e801f05ae013c1c2848708ce125651d801f05ae013c544831d095e0f8c0c7897e88cf013c16b801f063a136c243838505ee09444788903086a119a20bc251082e23c2243c48704a22a240c08a3a890f23c40c08902870b2a1c1288900859b0e1412782cc870b1b9454241ef831207ba13cc2d7095609e21c1c16d018d09e61c1830b05ee136c18e801f009e09e45208a3b11e2121c4ba427989b6007c027838504f22a1c47d897f1516038c092818b175d09e618e801f05ae013c24a890304f22a7224ac04f003e0c7424a84350302119a24ac901153609e60c5827888cf119c463829104290e1626d831d003e0b5c0278a5514a623cc52684350302119a1c1c4db063a007c16b804f092a0e0c52a8a5311e629344bb818107090e0e1ce82df05ca0c7400f82d7009e0e0c0ba818115320f8c4c2849985221caa24ac4db063a007c02788f10ba6290451d8251086a12462e6836287070e7416f82e509b60c7400f82d7009e12445448383150d12461028901082f240c1c1c4350439089e0718226863b007c16b804f14fe10d453e8a3907c6060429180c9024a25f217dc0e5044f062c28141c5895e0f8c0c7c291024a124204ec11b04e5007e17d8387082e007c488895905ae0bec1c3895b086a0c7404e839d0736087417282e1065a163410883e30b9a24ac5e082270bb6017c1c184a4803f105c17d8387013a094400f85cd08760d8c56f401f813a105c12882fb063a0e1c00f85cd0a520324063811501be038c077839b0732) (ReplayFast.packedGroup 6 0xfa451b843b043907ee03483d706d6125425a811d03f610ec1fc4173823a14ac26f80c902e6164225ac43b14e10dae22083e90fa60fa45e08bc30a262fac2cd85470e9e2ec45318a7106d6305c0b680cd018d0f5e03483e9146a28dc21d83d71481126e21d8a72850b163c15d852d0dc60a14144830f054a020224ac43b14b1124e17a81d088e3110414a42fd88820bf2231c11d03f511360c0864485ab0a2c1f281c683f70a2c1f282d505ca07ec61b84ad02fe02621e2c4ef00150eee0718868824f060411340f58b8a03d2017c02f00d2292c540843707d2049c51c420b94b61744282412794d2062c0c988f8805f01a40178a45024e082c545433185ae29d2105ca9b04160b0e21d8a7484170a2c1f4851304132f4c22c8904824f01a41f48a57024e2a5c53a843b0ea614ac5f881810612055454e4127824e295a0fcc5bd024a261a093c06907d20bf4217843f0ea62a7453a852b03020034482402f80d207e40178a51086e28cc1f4812714a5061e249817c824f0f144bb402f83f2049c0178a330312294c0c38a48805f07e403483e9024e294c145802f149a14842b2845911e5061e034828b086e0fa42d98513072e152c5e9857f030e0e8c21f8a5503020cc402f41878c2201a2017ca3314a601a41458a4905fa308c5fe8309074610fc1ba802f015e295412f8209041612bc0c082d1064e061c39c41f9824e0eec03483e9086e01a4226818903f21d4c2a5874f1762064c03488f708c60e8c21f82c288db184454341f98a262f4c0c48193061209140fc85d8889b10dc1f4851317a6113451d846594820a2c22c88f088bb0a2c40143bb8776049a229c29f0c810eee034843707d2114c1dd806908c60e8c21f845c88c71d3c5d88463072e15fc2898bd30c222402231c0e3105229ac2378a7088bb1d4c295874f17620f0447b818b0a960b0e48180d5030204cc161817c877701a41dd83e900d21d3c1cb84ed06120914036855b049201c4206890088a701a41f484370b66144c1cb8c0317a615fc520828b146e062c06a813308a60e8c21f810f0946290a229c611148111361f48437072e15fc3d38a40879b067c00541038b2629bc53580e502050eee2178294824f01a409383cd03120fa422683bb086e1d3c3a98bb109be152c1b5828b023a1b6c17883c88777062422685b318060eea227c45911e911361f48a35148210dc1ebc6db0ea6144c26f85a702b225d2115c22b1771049e0348127079b28cc5238a530516047452481bd0be600cc4088a54869f0fa41eb412780d20d3c1f481b10ea6152c26f852b0e9e2ec402b83cd024e0fe40c5836b023a16521fcca7107f229ca093ca41146e185c115828b03161d1c0938740879b0f3451a43f98516047402f43d7872e15fc6118309053e09141fd8249065a2f3c1728478879b299452c8181044e23d21dcc7a104010d3e03483e9069e0ee421f84370e9e1d4c28983971762137c2a58bd30afe0eec308836b837e0dac53843bb81a6038c47a43698516047436d836907910ee61f4818b086e29c4182c513072e10fc182436b82fa034c061810686d3126c61d43538bbe05f217dc30905f50d3e21f83e904c710dc10ec7d31481084614687d081eb214c07a420594b2298c5308a5d087210a20d8c439086229ca0d4c18b0dad064e07186d68323148c0d440a5877611040e881930a2a11fc1b5885680f3007c1d2406980d211041a982df05ca01e454688fd14da28f41a98155152229e40c084bc80f301a447e844106a60b7c1728069075a29b451e835304222a0c0aa8a9114f206041288205014a293c06f845c80d329e45368a93147a23f41dc8a91030201a42278a8c80d328f45498a6d07722a440c0806901be031c5f5834f0a6901a61a98a3d04222a0c5498a6d087223f41b483b915220ec41288181079a087417282df073a0b740c88069036201e413183d680d301a42718452843b060410e8a8e879b036c03680df00e212d21b4ca3d15260da452743b986a605521b4c8fd06d229b41a98155152206042814369831629b21a9ca7905ee28f41a983cd15190d4e51e836914f20d4c5488a6d030223f417b83b886a70d4c53c41fd88ea07f21e6c211150623f41fa8a8e86a70d4c47e83b114da0bdc1088a83087e0e9c1d283e106d210e423843b984222a0c12884310d8215a45e28beb17a61d3c064822d07f22a3a1a9ca7907720d4c54682111506293c17b860f14790ee65278a6d03160da207acbc5176208ec07a80d286a70da45278353152228f45368181044e23f21a9c3ab06a60da61858a9286a70e9c21f83a507c2084454182f714da062c21c87530b361d3c60185c9178a034c236823b01be18321a7c3e3151d0bee21f83690c2908461088a8d147a29b41a783bd0772293c1848a9302aa2a440c082fa869f29b41088a8d147a0c241a78039859600e40a68241015e06ba1a7ca4f06120d3c2178494869f03940aa8a910302031c2928beb09b609142c9851304920f841e683a509061104549429586121252108ca6d147a0c2410884a5152508461a7818111fa089c527821107460b4a108c8fd0302089c52781b9052a1874179847904222a3a1a7ca9105b710fc17e4211885e0b6c21f8a6d15220d4c30983e3152212bc5368461065a2f042cd85db0b42129c226846508c608443aa81a70e79))))) (q (q (q (ReplayFast.packedGroup 6 0x246a169c43b07d20882123c439086a28c2122c433086e2de2117c43316e908861cb85650cce308c124829f045e18245f141af887210d458f4033877e00ca082c11d0a5214fc06285a90209066616581ae805b0b3c016415987d2056207ec03301fa0ed41848295048e0914220829f049206640788b3307d209a44d74199960a0fa413489a081e30ed40784033875e0c241228249048e0a7c07e819900662bcc1f48269133100ce1848301075e091c155826b009e0c6c0194209895e08820ccc3af04d60f0c019819906120a54122830d0746004e1d78147081e104c1e8801283330ebc18482090bda013c594418d887617c20b5c4c7051a262a07ec26b031a0d3c19c83c3037a0c242e9814d0482131418482d30746066414f83bd09a60c8c23c832d180e04cc26680fd02d610621e1c309084a06621a7c18d04d60ce40c6839f08762c141da834e873f0c241d78c2306020fe219cc04f006506ee0de811b073d066e19c819a831b0c241e18aa1031a066455c8249053e06ec1458ac0878709ac1e1803307da0ed414a8c23085e0a7c39443c3876a0f0c611842516aa17845b74425861210941fcc31b05550f0e1da8c23053e199c1248af303760a2c57d436987da0da20ddcbd503750ee6027806886fb0eac1d240fb81be03ea13cc0e302eb05d413c437985ee062435d40858e9e02145dc437397622fac1e043638106006a198c53b0aca0b6c360403d888e14ec277850900120a7c01e85ca865710ac098431f981e14ec2844315853e1422130c28d04c2031216fc315143d0b6e17b881b08010b3617b857905be2f4c3d842c387ca1d4a160c3e508b90a1623b8469093909be26f826387ce1d4a121c11b01c60c7c25f4225855a29aa10bc2b306561382105c25103e908260278b2083fb04741b141f984a207d422341a987ce24ea0c2c13908b505061f384d48207013c5b040f782961282034c00b076601a4005803301ee06141f481ad03f207f207bc03301ee05040348209035a040c1f48330820706b4072810314d20fa40d44103835a040c1f482d6835b10ec2f240f7801606b41048a3b148a01a4019843707d21d3c07b88f084130ed40054185876e292a081c0e514ea29ac081824f0a4a157c3a7822d018a09bc0c2420586120552019c0690016050453d83b3076a0e8454b803307ca2a52019c033152907f61db83b5149900de1f683970a76144c2c58beb09d603bc12986c7001221a4243803683f30e841cb82bb0a760b9416f82f70e420edc47941ad876e28ca0a0c3ab001504f629584908217045406b40f1828e053428b841d027a0dcc085402f828203c2005c00b007200ba0c1c4ff04720b942b6817385c215f43bd416185ee0cb428a40a5978a142201cc30b0149002e005803915022a5c0b082c300d22a2c1f4858f051a261a0b0c06907d2291401781f902e500e6017806907d200e451c8a7d086e1d4c26f820b07e207ac207814d028e06b4112403980d20fa4005802f030600e421b820903fa1d4c29583970afe1594102842914d611b421f8160840b085c54341fd886e0fa410281fd0852085e264858e84130e5c2b28a9505160b3411641f983620fc42078413028e06341218013802610620d8c3f1042d060e1f48a3f148210dc1cb8565030628ec2d2897483070a2c21b818282c32a240c084b1081d00e6017800b061200e2019ca6f150a10e4142400b82c200bc034800b150229f42d984df03f2082a005c1b102c200bc034800b15160fa454d828b0066299c0a289e9100608242bc40338516047453a85f3037a00cc54e421f8a521524063871b02f9002e00581f98f260fc40a3840f029a08920cfc29f0215002e03483e9086e07e40fe85210b6614ac26f854b0aca13bc1f4852714e206fc60b813305820364480818901be0944200817d045a002c1a48181033d07f65358a870a3e17cc145811d151200ce408803283f3297453185210516159422741b9854e14220d8c16103622a0454d806907d2156c2d582db153a12bc0fc41b1805e05840d88a7d05b629fc53485f303ee296a0d8c02f02c207dc03483e905b6098c0dc837906fa07f42f081b1153206fc0c0817d1846199c2a4829f0492087a0fec189078607f45fe437d87d2298c53284af0302063c4bc426394e2155c52c421f8aca15fc117860907f505ce5408a9b0aae299a0b0c069147229141f48161148605cc51d8c0f0aca11920b9ca3900d2290452284370771058603483e9148a10fc131406b8b2214f410f402f83f628cc017817308820efc525806908e229340358a5305161c3c2af8bc50e7e216c17b829f05be0b8c42b83f106fa0582035c06900d6294a0b9c1fb14a228cc525806907d200bc0b98a530b6a29542578a490302063c4bb422197960884228417383f629445198a4702e6295452485f314a505ce0fd802f1466292c0348a4708c6294a035ca4707da0a2c0358a49149a10a438781730acd0b562918490843b137c2c841fb805e07ec03483e9088228e453e8a6908762f045e183d7041507ee0fd8069005e0b5410e4285842210a44c0421d888201a41f48461152a20d441884b5050a0a545434207824a121406241fb805e07ec10e82070b6a0dae219849a840f01a4103836a87af007c608436b80d20fa4538851317d616d454c8181001a240210ec44100d2) (ReplayFast.packedGroup 6 0xc0c30589d083bf004c039805d0c0206dc06081df030217cc0a189d083bf10ec16989d2818310ec30089ab018210fc1088b2e818318045a0818113562cfc181828f018106de3008b3b08760e7a0a1c09d02362fe2050c0bd107606da039c3f102c5000621f8001001d01760098073009e017407980a1040a25fa050c43b009e00ec1f086cf067e0b4c52e405d802603cc02e89ab13a617cc4e8405d802603cc0278073003e0ec41f783a508821e4c0a6814300ba02841f5811b013a14fc29b84f917d61d244a98b7f173a0a4436440a187de2d0452e833f0e96076c05081d90562024c24582c903c2077c0f28303088906ee1f581ba829f04941488018825f0fcc19f837b03b60a740f58359011d01ce009812f037a01cc0a4c3eb028b10ec169412f802603cc59e804f14ba0cfc02a86cf16862cbc5a08929090606040a440f387de058a056c013157501ce46989cf13a203bc18c404d851a0a2c4ca403b87620aca01bc2f305c100d622b8002806711bc5944003828a000a018c43716c9000e01a8003006617c413585d5006200d42f5803304d6138c02680df006d00c601a80030bd600cc2f8826b0baa138c06f8031006f01a421b81c104b22dda001c03304d600d42ea801300062aec59189b7077a21a2001c03304d6000c0268069006a138c06f803b0baa004c01b8b2d124a2c9c590852105360aec2898281085204bc039828909de0f3201bc4e3006609ac026806901be00d42ea81c10bae046c4dd8037119d000e019826b006a1754009800315762c8c27180df16c204742eb80ad0a3d000e019826b006a175427180df0076000c0348335005e2ca417f89a6805f07042f185d6800711d40a780f3005e00cc13580350baa000a01dc03500662b04485846f157100d6019826b006a00cc13580310771000e055800300750ace21f83a7074900d602683b880630ec40a78030806700cc22180fd006a051427180df05660efc55e42b38ad611342b58ab5037a0dfc61d4033876a00d45d38bab00662b845b583e3056605145a443bd81be138a1dac14509c6037c01a83b5075e0ef41dfcb690a662c921dec3b5077a00d40a284e301be0ebc21f856b00260efc59d82fb12550efe0098533073e0bec4ac43bd806a0ebc1da8145006a15ac1db83bd16d21ae459243bd876a00d40a28b31006a05142b582b317090ed60a28035157a2b7c1ba8ab5037a139c4c943af886e10ec5b6439f972e0ace08e85fa84c704742044003853e141c00141058afe041210ec11d043a098a0b4c1c1091e041a005c3b7001502b60a783b7006302ac01d8031015a0362026c4e3076e053c28b81690db100be1d8802e806b0edc159814f09c200d402680d880070254001808e86ff2ad44c9812115bd0c0621d830086eb10ec55e436d87e60d3e19f85968673242c107c251041d05760ae8131025a08340e54329814e009a191c24f04750c26185850b03a10bee128823b8e9e2f1411d8823179d09ee21f82ed07bd02c6118823d05060a7c13d406f861602c403f836d00dd000600082e285e70bdc2d142ab85ca0cb40074223867e146461281d905ba0b8405183a304450a562888508850b110417042418482097e1f18ac084832aec55e8abf04820e5c55c824f07de07d2120c30115722b044c6858d0919083e0fa839683ef0a3414240478286011a083c11b020d07561f58b48839f2b8c56e8abd06fe2442009c59f0025069e0278a7c8333201c2fe413d87d22ad2078c3e91691022e146828080e310e42188b2a80d70f8c4ec4033887210c45b54013806603c40098309048201ac04581d480d70ab457b83b505f62dac184865f04922af40388b69126e07c407183c4802700cc15680f1157a0ed42e98b6d002607dc59283090cbe0bec1e1824916d62d9c1f5838501de24da009c033055a03c42e98abd076a01a4184842d0cbe0bec12081d516d60ca41558013164a07045b482f3023a11e4196806a80270ed414a83a30612004c32f40f181e20ce40458033055a129457183b505f62b840fb8ab5078604f456e40f1867203c4045c309048212941da82fb0cbe10b418d82ab04be073c191832903b206640d3808b00c103c619c82ad076a00cc0fb85d305f60f0c07881bd07d60d3c5d289dd12ba03bc107434f83ee174c1da82fb01e20ab41a785f3174604f61f5813c869f0fac21d82d313b503c61568b3116962d245a28181090605244954013802603c219cc2ad0771063e0c084af031d0bf61f582d2844311041d24205867e1b3a0fdc43b0bd1032e2198b9280db206c5e54033840a0ed423880fd00660fa4611829f06122f8c19684790646134a019c26b05fa032c01980fd07d207ec0c483090cce01b41248071072e08842778ab9081a24ca0fdc1fb04422ae20fdc193044224ca065c033019609ac027839f03f50c062198ac2859712bc2de40fd88760912057c437155900ce07e83bd00660c0461182cb015e0c240cc40af86ea053405742cb877a0fa42e982fb048a0c241208c23053e0b2c18d80b30a0e0762186c43716b50c0607e804f04d60c04034413d827a04cc0f7430184d60ef461181f7053e10ec184831b05560764196856b17c50b4e0de8218827b0ef406e80d90312037c1e940fd894a03f42f38af307d20ed411040fd876a03f417d82d315462c2c58485b3027a)) (q (ReplayFast.packedGroup 6 0x17402d4091854e102c373405d887e007c1db83a507c202ea02dc0070016001402d8205087e10ec1f581bd043a256417d8b8480b7001c0058005003e081421f843b076e0e941f88b3101b224aa02bc489087e11540f3832680a3094429d856505b608da023c387017d00ee1f38262802f0f8c4b14007802e001c01d8047086a0604028851317d60324085854080a301cc1fb404780e628541f68055048e0b4c4b9403b91ce28bc0c0843500760fac16a8a2b0762144c5f581ef0b52031a01dc0731421005e002804700ae005c0c08435003e0fb415385130e9e2f8c3738beb178a0cb417b80c9018e121c16e82e30236047406f824905ca0e841b38481078e0f6c4ef401780a200140238057054e0fb43a78bc5002e142401d4057800a011c1538057086a01cc02a83e900b6017459c8641136501761538c0f063e15fc4d480bd1669016e49386411199015e0028047054e001c03980f1125e2cdc12882691361014602a80fc808f001c023818100a217cc01989d880a300140038047030201440398b31135a09441c08b4680a301cc495404780aa2eac4ed843900e62d240ea82d2800f002c0028007008e01440c080ff00ae016c02485670a561504064405b8066231202bc03312d901464768a2900920fac2b2852114620fbc1a74047800e01440c0843b067e0b6402b8047009203cc470405781e62832028c33f142a23b451485b70092005614f8014800f001c19f82d900a2060421a8057008e01242f9803311ad015e0c085f300662722028c007002e00ec024855f178a0fbc028403b8292236200bc43b05fa272a003c007086a060419f82d901e6005c01d80470091014618a874a8093094419f8401045a0b9414184a8808f159c2b2852b043e031c0d980df0126025406d805b00ca0b7201dc8cd038a24b200bc9a903b209f414182151669001e03d803b008e094402489b1087600fc06c80c10e96076c27884fb053e0a0c00480070032005c27f80ed02460542024c251067e068c2db8283053e1472023c12f125d00ee0978b3680670fac0a14015814a157a005c05d000a00cc00a89e711ee002c02383ef007629c40118a6e808f001400a805d13ce207441088f7006629cc534836b07d6011c53a844105f5011e1288333063e2f3c18782f900a20a8c174850c8073057c101843c802b001402e801511c6011c019843f00de07ec50b83eb05f50056023803301fe017400280490baa025c00a80570afe00e40484015823a0edc00a855302aa14e417b8bc50d8100565a981050029025e04b857f0072148449f40bb82aa14043674097802a24da024c06f000a017402380330176012421f83e70046025c12883ef017e00ec5b985cd0a41025e04b8b54817706a4037893f02d2233a04bc3ef007502461f5852116ed01f615382510b8d015e00a8b68808f00cc02e8047144201bc511896b0862046c02b4047800a017401980bb008e012202bc3eb0121012607f805716ae178c4de812b037e094401f86f5009217da023c05d0066001405d8023012e047407f812b00fa011c1c8821c808f00fc023815f0f12053a023c0570ba2011c2fb40bb926624ec49e83e7023a01bc49f88cf0862303c1488c3b09f20d8a04bc11d16e2154c219826e804703bc36384d900461492038c55317860fac2cc403380ba00140198a0b00e2025c50d8805142e1b3c19682de812f025c038c00500ba28840798a1b100a285c01c8a23086211f450f403380ba001409a803300e20a9c05d814504a208e42b48bd30aba133c4de4145854e051205dc93302aa1b3c17b832d0176233a038c93716a6055417b89b90d8200fc2b48be9029e2da2019c135000a01740398b25124a2c8401c8b2d00e200ca0a2c9b501422d5a09ac00500ba03cc4928135164209440378b2d02aa0bdc199813b87c62ca209ac05d01e624940028b2b164201bc596807101b2082c0f88b2881b30f841d182fa818309442b98567034a142204bc43f012d01f6037824480bb01f402e843f003e02fa02ec05d009e03040c083eb0be6050c4c140c180de105c17e898480bb013c002805d0182296c47a83ef0076298c530858d07e90306027805d11ea0014532818114b609442df8978817f0edc114409d87d6027204bc3f3076e051c1c7823f0226072c0b381ff083101f6027800a80bb013c079800a805f0edc1f882b3018100561538726800b00140098abb00e62acc0de83eb121e27c44c8801515a62b1c1468ad7005b170c35a87fe802b004c002890f13e200544c8803f00e60cfc16c86cf15b20fbc0ce802d15ae04ac18183570b81005600280130faa28ea002c01300ba05145918a19136e00545ae893502360fac43f803f16a20a3427484c303ee098400286c904aa04d409d80ed020e13e40da85ab16c215542034025853e0d5200ac05d002624d41f7805d0026051459189b702360fac50c803f002a0cfc0ed874b16a20a0c14f80050d92041c27a81b309fa0ca404a4015802601744db8a19007e0edc0a28b2302360fac53585530a7214fc27e84f9002a04cc06c80df005d005600a8025012e029c03e80bf14d50516009805d143203cc5ae893501ae0e3c1db89b716c204c4050841d033d0176009805d087625bc03982fd141d03060d8815480bb004c02e80730c0206dc06081df0d9e0cb40de81451386) (q (ReplayFast.packedGroup 6 0x10ec01d4047802227d41f1801113ea011c36789ef13da0cb4145821a808f0044023804d13e500ee01d8396809b00444fb89f503e200ee0088013007627c2023c01113ee10cc008801313e227d44f7846f11b900ee1f7801113de082c46e4025854e2f8a010c2b10b6d0046009800500420094559801100762b6c1b68a3b009e004c0128aba8077004c5528437015a062c56b801307e60f8c027874f14762ec419f81db01aa1b3c141813315b2128c30c4011804a004c0088abb002600940108ab308820f5a008c02500262b4c1f48005154a00845598ac715b610dc55d818b07e200ec56b8ad505860eac5e08c030566167406a8ad9059604cc008403b831610dc1f480130dae03ac4874025804a11041d9803b07c20e9400f825e80770094220802100762ac4608801f157100ee01283b3088200ec1f783a5003e009401d83ef04d6004c120864f06020ce201dc0250882008401d83d7156a10ec02a403b804a008401d83f1008e193c55e844106020242023c01300a2090201dcab7156a0e2c1288908804b009401d83e3159900ee012804700760f8c573403b84be001c01d818b00b6025c1f0804f00de0e1c19f874b03b60dec14f829d05a20d6417b80930e3a1d7c2fa81c3090204cc06f836f0262186201dc013009a01e404b83e1009e00ec037407987c62b92037c3e3148101361f48240804b001c023802100f20fc403783a1087e009455c8ad1159e062c56684af0e9e2f045d8859d0bb6035409984a1022604540d98336804b01bc010804700f20fc4003804d004a2b8c1078914804b001c0268bc10b3a1d3c5d88bc5072e0e741d083f101320284414818b01be035409980250c32107c0fa824906560f62012c43f15be2b8425784a1022a2444202850908460092050c3f106722af204cc007009a1d3c5d883f1039e083c0bb8912809b0e5c2bf804d100501be010807907e2001c04c8ab9009e024451c806f15910266010807907e2001c04c83ab074a0bec00f890a81330fc404c80070026090405780a10752029411f40af87e20284027817700020cfc51f40a585b2013c0bb8a3e81430c8c56e4099800e024203cc007155e2ac403c83a301322ad40278a350e960a7c14a890880f32ac402a8ab507de013c51a806f85b20e1c1d24055854e080455b4047800a02bc02383e31551011e0028021153e0fc45518047154e00141078906808f0a9c037402d87d20242010c0130042001402a8aa4804303fc002805b005a0ecc2208021008e04e40f7801304822af41f783a505660e1c180822a808f008401683b308822a8455383ef00f1008601682a700de04e40f782a715722b04028804707160a2c180824900420342037caa115462aa421d820080ab04e40f78aba80a32ae402a8abe805b03fc003805b005a15ec560874502422632023cab904022b02016c0ff00b6001c5508aa9037a2f045e185c31311001e21d85ea800b001c0168047157a01444f6800507d201ba03ec24f030501be560807d121501562ff8ac0808f01540028007005a014448580a1087e011c17d806f0bd50286180890b00cb0fbc1074055805a001c1f580f3155d01460038ab9005b001c016805513e6014400288dd087611bc4fa4055805a001c00280f313d60fac02883ef11ba028419f874b069e000414f89f9063e27da028c02d000e27ba016c00700e600b4028800500ca10ec0528055076e02f4153891115c609444c9803f0a4207bc27781330d6e002205ec43b017a0a54488828d119102f614a84c71221029655a8099854e05aa032cac915620a9c0de898f01322b32016c005000e0fbc05081db05061d2c14f8073005a0ac419f80a5037a0014003829f050602941f583b7029a072405381a10266037403282dd05de0b22052c589121100b61f781db05062ac40de83eb121a263c0168acc8143001c039843b009e28d40de83eb071a30ea04fc5670ae612ca04cc28f02ad025e1f485ce80b70fac1f18ab680a30fa4609813c80930fac1f18b3480771d2c18981da80730a4402f4023886626fa005c3eb0add001e00280070046238c0058805142e0fa450f828b0aba15842b38565178615f42ce852b0a42288c01c8a0b023a1ac4178803a8073287c1f4838f01ae0c9c08a80c905961af40bf8a2101322872005c005000e008c471800b14360fbc3a5829f100a029450b402f84a2142427f82950ada0b942178172802b012400a874a804700140038023054e00bc01c8b5707d2025c5ba843f00a2148402d4097863e016a01cc007000a008c1f2802f00fa0a9c05089b4805f24cc49d828b07ca200c2bf8521005d008e0038005001608cc01c843f008e24dc5a98b6904a20f8c0398b25023a008c5b383a7012e015c17282ed01f6117a04bc3af047500e6003800b000a025c04f8b6b16a62da41a88073164a00e44dc409f87de011c3a581db085e0a7c141809f04a202964328048813f2d5c5ac83e3095e027c02f810b1641025e49e893712760fbc02381db097610bc14184af0792027c08a80d7124902562198b6a80bb0fac09d405b80aa2dda017c055127d001e02d805d000e001421f8097005e0254052843b05f5029621d81bd043a289a04ac097087e239421d8211118900be04a802f04a2025c21f843b0475025e1358298805f00bc506409580e6238202ec007000a) (ReplayFast.packedGroup 6 0xf22085c0090e5504260048be2820b002411a410380121d4a07fc0090b3503d6004851281d700245e040dd8012101a060c00904e902fe0048276817b002420440a38012129a050c009021100760508083003a005457e83f100262c44153801f01a206bc49180991611007600484b701ee07840a583f1134a02840418b09051a004c5888afd0876163c58d83ab08a60072050c9230012004c58883f315fa10ec1078b088133002414a408381062c0a03ac00915de01d45538219133d020e00980831619025e1d380f0812300243964083933e020c58c891d012210fc04a843915ed025600482fa8123002448e8b17086203ac58a408389262c5c0048441123a2bdc21a82fa80eb06f457b407380121d82035c0090dad017e004852e80a300243ad404980120e5a01fc0091855005e004874e800b28840048005140e004413c88ec802b00441ea8015067e005c3678a06802f005400b8a0505b20e1c11f89fb0be627f200bc015140a0e8c21f81db140e0a0c02f812512cd00564ff80091406004c5008015141210dc1cb856512ce133c12888de802b00240098a0111be11044fe843b05f627fa005c323001300fc00482ad07c2002c039807500a2028c00b8015009101460058073007e013c0484049807e0f8c583403f87c6014400b800b00120f8401f84470092082c04c405180a2005c005800907c200fc22380490416069a028c017001600241f0803f088e0124105836d067e000404c8b91024e2e3a024c013007e0024005801707c20f8c02480bf06da0cfc04a8b61000216bc113404980260f8c081403f8012002c01ec2170021002e0058009055a1812005c00b0012005c1f0801500910026004801300a100262b58009007a0f840b1403d87d20f8c58a4009802e15ac1f080970142038c128803d0532111c29d84ef0372002401f806a807b005c128809701c615ac1f0803c802f005c04140b18aa2027a051c3e314a502461f18afa80eb0f8c587401780ea005c03983e31241008622480bc802f0f8c156895101820f8403a8091016200442a78021072a12ec480895f06da1d2c1c3833f05b2076c00b82a9000207640c580b312c2028c168818101260bdc0d980f50a8a05f2060c04f097502c61f189468123020c10b807481070fa41634079875a088203ac3eb012101660278af480872ac41f4843b0e9e0044135804f00d20374484402b87d6001c3a9818b037a137c2a5835304e5001e1f58006803b0cac20d40078026001c4db802b003a1d4c26f8043000e046c3a28553044a088c50c4043800e2d74003801d01fe00ac1b48b608057001c21b8b650866124c5b1401d9576001e07f800700b20194015843f0476093c21f80ef1271001e015843f01fe001c02c801d05f601d200ec02b01fe001c02c843f05f600744678043126d01d64718937025e137c0c2893a80b303fc003802b00b20554367833f00ea046c2178437061629d449f8553066214fa03ac4370b090166367832d05ea110c02c807503a20eba03ac11b17be01e42fc849f049a0d2c0e9808300e30c1c1754059937210dc4e085e3137a0a2c2318075137500ae07f80070056016403880650162046c3a288e2816325ac2f1874480e300741cb8065127a233c08d807107de042c0fa4059800e00ac07f802300b200ec12180ac80b30164056402b81fe001c058851317d600ac4dc811b0efa24da015c02b00860da44de402b8e9e2ec45e08bc3072e15fc1c4853b02721d141538025090e200c605876b097e0e0c08c811700560d141af824d049607a40cb87e70fc61562058c0ff00aa02b407e80c1045d001e0588007157a090421f80ee800f02c400380ff060a2b02058c00701fe0e5c05883ef0416242a058c1051319001e2178301000e09ac0778240800f03fc4c68abd051a071c003409b85ee0b94058405981c60fbc270820b050614a40678543023a04f2021c51317d62f045e183970afe13e408d88690c820a3400c801b0c0e041c3be80c901c20a840218083068e075c02c809a81ff03fc0088a17026a2d5c0fe8141085e035c07280ef16a904d607f8a1700222d445a98b5703fa06142178134827b10cc4f0404d83120132065c437019503fe0a1813d01fe2ae4367833f12661744071831916ad03be1d380ee828704f40a180d712660eec4da4143959e138456682830b0e017a09ecab916ae2d4c4da89330bc6202407181910bae125c103410586022af40828ac0827710dc49f413589be04ba06ecbc501ba0de4360412f854e15cc2c080b5016e0fea095c72b05561372010c33b004102f605e89e2824703f41a7836a821723dc1118804820b0a3c2898bc109ba169c5e1815881f710cc23940f187e20df2077c3ef06f903b621d8924806f10bc01b82e281d730a40af40dd978a2ec42d8850881b70fbc06840d7887610cc5ac40d1888214c2060c28b08b2157c2b08bc50afa1b040b08274817f0f8c54340bd88823042057c441061611fa056c43312790296146858881430fa40f9409987c62d5a04ac3e3173d02461f1892c80f30fb414684d70c0d01be14687bd0399019e02788f880bb02ac033405b8846146a028c3e900a1002e02e804f0015015621d809480a30f8c5cb404d826612aa023c43b0bcd00ee21d85ee806b00d4002400380060012008c01113ea0f8c02389f313da)))) (q (q (ReplayFast.packedGroup 6 0x55c4db403f806e002c009803f16be03945b1843300822d941e7811c808300fc0098b5116be074417280411269011e2bf85650c22000201fc03f0016004c01880470746012a023c03f002600c40238b608097016c49a40478026000402382e505c20cb45f789b6808f0afc5a8403f80260eb401f818916c201fc057832d098216d45b18433095e03fc2ee80a2807f0fc40098061001600dc0a78013126900f606c805a80170044004c4b707e2052c20f80f7026208340b286d903950006004803d0016000400483f3006e040c01f80470aa22d52023c03f00120fcc005800100b600dc049854f127100fe005800100120fcc02d893300120fcc1d582b30016000402d893b127a011c467400b801200dc049800b01ae063c056400b8926000400480370126065c0c7813a800310ec005800907e600fc000833f07e6016c033403f801600241f9810300b614ac46889490302032409289468017024c01b800907e6153c0c7803f00aa013c47f803701260024005803f07e601540a880df003e013c0c7804903ea0924081854b002e171403c83ab07b6120448189050302012c0c5818708d5015600b8bc50e96076c19f829f050608f415a810a807f002c00483f3009e048a005c00907e6000419f843f012600dc2a7818f01de013c47f4009816e030400580c3012600fc128895912b6002446a403f818200dc0058055002e2f14061809302ce01cc0ac803f047211041b0830f057a0d2404a818b116222cc0404095818200dc005805502b20b94049807305ee0b7400b8bc504720a7c0b3844107460e8402881330842054c089400b887e025c04980b70186030421f800b087602544ab400b806e002c04f852b18062fc40b785708183030c01b80b7018a03045c1843b02c6062c2498b88818b030421f8096818302dc02a83f10181030e1f880b70126030c2178055075e193c5a9806d16cd030e5a980b716d2030c21f8b6b008e26e2061c093012a24da060c05b128502fe0938036816f2b240498abd15be02dc570843f06ea025448840b7886a244425c89928127024c009894d0026024c5ae803702ee2b4a02dc05b006d02c60bb803681270fcc00982170022024c16c8387067e08fc000842f01622d845a88b63008e26da058c3f3070e0b6411f842f00260cfc0008037002e2ec4081852b0782029e4a8894111a600244a940938126186409982170022004c0588b61136e049405340b1872606cc30c8133042e029c008843b006e004c02f80c3064a007c02780db1515024e10b8115012604b409980a7806e00443d480a70876005c0818bb10a5603540b680c8814f0fcc01b801316c224d45af89b700c20532049c1e102b9024615385730b02040c05a80bf085e02da036c0b1006d018601884330321016e07a8373002d011e07a8beb024a0a440af80c90896045a01bc035002600dc57a8047160206144ce4047802600dc580899d008e020c21f843b02ad00de02d801d006e011c0418aa300c22c2c218806d002a00940b4832d05ee2bcc16e818105ca03ec583406d80b6007401b8061161610c4081852b154603dc08a874915e5018601b84411822007c579405b80c200dc0098047010601b41cc83a7160e2c141328aa301f20dc41298091022a031418e8525053e0a9c2c980150796052c02d4091808e020c07b86ad002a121c082856907fe180a036c43f00c200dc00980f1160a099407c837104a6011c5838083052e201c3624061923600de0308251006e01b401f403780c2011c041806d04a200dc196809304590186030843b12310186030891f008e020c214892080c30fc41d582b3003a241c0308435123101861f883ab0566018400a80f7022a105404840938ac215f4060406d808e06640414061808e020c03080bb003a01b4016843515f501b6153842f03322ffa031c42f02860b3423d4061854e0a2c160820108f615e421782f717a601b202cc32d0211011e079801307e6011c19f805900c2007421f815501de0bdc40b80630876013c04a88f280c7266457d848d15f101862198049033e205a02cc047067e03cc0098058808f01841f9827f06f60a7416882f701e6165c02385b7053e004c024853b047a0162030c3f304fe0dec14e82d101e600041ac83fd0b2e011c2db829f042e00540478093014e018c0e18061042604c4087826d0091067e0cf804f149a082c479419f93322bec57a84b9123106760c08090828f0a340a3402b886e00aa0cbc43b061902b621d80ac832710cc1044085810a001a0c8c64f16c5063e1f981f880872ad40218aae830b007457a8b0f00122a920c1c013154905fe146803e82ef038c0a84175800e2bd20b9c231158e2dfc19e8b5080b30164526401d803a2aaa0b5c2a7005d007657e816b163a007457881bd043905ae21d8afc801300240c7412b801204aa012c0090049019600480648177002405d407d801201f2017c009005d05a600486e68083002402041078012041a0b3c0090475058e004840282c3002424f4085801202120afc009093105660048bce82af00241084151801205d20a7c009032505360048190828f00240e3414580120aba0a1c00910050506004853480970024025413d8012181a09ac0090c8104be004852082530024094412780120b5a08ec0090709046e00482b6823300242c741178012) (q (ReplayFast.packedGroup 6 0x46c2b084f717861674400801b0b7610f40ee834d0033125c08c8427010e16e200bc00315f5001e00b81c1000e048414885bb0a7e14dc27c85650b4e006400d85a5045a08c421e80dd058a0d2c12684af02b60bac36a8582800f005c0018007006a2bea00bc0010022000c59440118006004200ac12f126100461488001006a2abc5748125019e2492006c437169500260018b22800b001c001c04f000600040028a35087625d40de84e714810016027800300d2007c06d8035009e000c000800514ce291c0c58439029e23d2002c003009e06b401a81bd000a08745294005837a000c02781ad043a00ac54d4003800600141848010800b000c00480050026074403f82e505ea0cb419f800d138606ec5bf400d802600344e989cd0302064c4e8400d82c206ec5cc4003801200140098003001a05244e1400d80262b1a001c00300120014009800d0022060c421884513222b6c111818b087203ac02480f515a6243c0f7806b178615f42b28beb00de0a3409e84cf04aa095c073813701d20a4c21f8bb302e60d741a1811f0ab100360018009000a004c006899d00562752006c00300120014009802d0b02159c0068015087e1b3c0aa806f067e00ac268400d813a14dc5f5800c802b158c0814009800a00040098ab313562cbc01a8aed087600245a1818b029e24a2004c0010026074403f82e5065a0cfc0b08b3a800b00d400a800500120042002c015003a054407180050002249a002c0150002001419f807f031a012402a853b0aca0e8c171809b05c1001600e801702a203340718015000204cc01080051255008600080ec800b0544071800101d603fc2be854700460a3409a8143053e00840958771000900860c0819d02fa06cc010402380022332010c28d027a050c19682670a99007600a8035000210ec4cb8aeb0042245a00ac035002e04cc0118029002a10ec0a483ef00aa266a00ac017006a008c0998029003a00540418025012200b629584df03c605c40834025802a232c0b5899a803b1dc4012829f003a10d40c080331336026446540298022241c111877101060a7c4c480a51545008e00b8133006a008c01682230ee21b6414f82cf00520c0415c80490a7612ac11e82f7068206ac029831b011a02cc0ca8441064100a60998771053e054407180cd005210ec05580490a7608f417b834100a6256c02c808e805310d40c08029020500b609c8011007600140a8810303020334014c52b0a960324080817c8047005c0998023004b066c21f827b0ee21b6413884668047005c09c801102a2038c0a488c4802f008c0128023002e000407688cd124e01440c58931088201fc0ab8027867e24aa012c08502f605e45da80a08047005c01a800103de245a00bc017006a00040f7843b132e2bac010c25102fe0194041401782ee00d400881ef0013088c004400d887600040098aa5133a0cf400e843f0d9e2c04037833f00e9002e000801302ea2c8a004c00100262a7c0218ab2800300c400080090176005c0068b8f000200c40068009054e002c017843b026a2362005c00b00020024006803101762d62005c001006200241538017001a002c016807d00c60e6c14680f11375002e00b800d087e2dd2004c0170012287c004800d000a10fc00b80310876002c1cd802102ce03c42084021801600240068005087e025c512400b887602fc00540178012003400b8005087e008401183d703f5008e0108009002e002c05888e50012005c024800d000a10fc02340218062002400b800d000a10fc00583f1142e01b404b8a1c802f00340188001054e005c010802d040210fc5ac4021802e00840068b59006202ec0004017887600c4005800101220f7415380370162005c01281690dd608045e2835b051e0a1c2438311009e054405f80e104b615d42bb84f301120114013802903da02a2010c03100020a2c031400d801a110c000802101fa074403f82e5065a035c0b0802280430004135802100d20034005803d07e2016a01ec9330116233a010c021001a110c000803d01fa051c011403d8016008403d800d0062000402485650afe0b9c01e87bf0f86233c09a813d0a1e0a94150832f06ed0086006800b088600dc01080cb136a24cc0a68b56804300dc0068031000211040108017005a2f145d88a17007e017c02680d28043110c06b400d801600c4000826b086a060407a8beb00420034220802d009e01a400580c7007f00dc1848316801b002c21a8181007e008401b80f517d600344a5403f81ea2fac07f8547006e062c064805102fa04540204021801610d407a8beb01fe151c0c08037000206740068115007e0e8c0ab802111b6062c028817d008304cc086402188c200040ab8049008e008201fc4350016067408a803701ea2fac0c0800d0062000413580490aca0b9c0878111009e007c09981b300d20c940e180d1006e00c400b8bb1026603540c48001007e23bc09f807700b900fe024857f002e13f45e282a7004a02d42438143005204d41ad824b068a02e43fd8080806300c401b800b087603d45f58041030200340098031001600fc0534041802600fc4a98031006e05dc005403f806200dc005817705ea00fc00981d112a900fe018843901ea2fac00b8bb1087e002c01b801307e2025c1b2894e8063004c0008b51007e10fc17a81d10062) (ReplayFast.packedGroup 3 0xa145a781411655005600c8001002a15fc00f801c80430004196833f027a2d2200fc251000e0004007832d027a009c47a400d8002003421b8a66801b000419f800c802b00640008015003b000c5954015849e000400a812f03a22d3200ac0010492094414881290029006e0008b45067e298200cc2910242006400d84f709f214fc2d585bb087a125c0754019803a0a440038019087a16ac2d6856509be08b42dd824d03a6007a00cc1dd02420a440118801003200840a2402383ba0a4427b8561004500660ee82910032008e1168021849a007e1a58070803307741a582910ac22f0c00c85ba803b048414880070462))) (q (ReplayFast.packedGroup 2 0x10fc12e4007800e00045328021025e0a145a7400d80320004128892f002a12b4127825100320a4400680bd024a0004484400d801e0cb400385ab0b3a15fc09e801b074e015c006800e802b093c00c8007002a16ac2ce857f003e003c196813d0036132c006c00d01d5007e2d5857f0b4e001c0008a650042) (q (ReplayFast.packedGroup 1 0x5c001803515e600d44cc8007001500360008b29164200444d340078022048401c80010032007417a8291001a08b42af8bc5003215942b0857d000e) (ReplayFast.packedGroup 0 0x4001800500190006002800100260022002c005006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20238 : (runProg 6 (evenMask 217) (s20238,get4 s20238 0) p20238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h61 h66 h74 h75 h89 h105 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20238 := ⟨⟨⟨⟨⟨⟨Z158,Z6120,Z158,Z158⟩,⟨(R u32 Z1628 32),Z7098,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2754,Z4848⟩,⟨⟨Z622,(R Z6498 u89 89),Z622,Z622⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7451 u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3052,Z5233⟩,⟨⟨Z1044,(R (R Z6788 u68 68) u118 118),Z1044,Z1044⟩,⟨(R u75 Z2224 75),(R Z7588 u98 98),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3388,Z5462⟩,⟨⟨Z1316,(R Z6940 u70 70),Z1316,Z1316⟩,⟨(R u112 Z2476 112),(R Z7739 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3670,Z5757⟩⟩,⟨⟨⟨Z309,(R Z6307 u89 89),Z309,Z309⟩,⟨(R u96 Z1656 96),(R Z7125 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 Z2839 119),Z4927⟩,⟨⟨(R u74 Z703 74),Z6578,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1978,(R (R Z7490 u82 82) u89 89),Z1978,Z1978⟩,(R u61 Z3120 61),Z5304⟩,⟨⟨Z1105,(R (R Z6813 u68 68) u118 118),Z1105,Z1105⟩,⟨(R u112 Z2275 112),(R (R Z7633 u89 89) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3460,Z5533⟩,⟨⟨(R u32 Z1426 32),(R Z6965 u70 70),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2512 113),Z7794,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3793,Z5813⟩⟩,⟨⟨⟨Z377,(R (R Z6364 u82 82) u98 98),Z377,Z377⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7406 u82 82) u118 118),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u113 (R u105 Z2933 105) 113),Z5072⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6684 u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2044 48),(R (R (R Z7517 u82 82) u89 89) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3211,Z5370⟩,⟨⟨Z1180,(R (R Z6839 u68 68) u98 98),Z1180,Z1180⟩,⟨(R Z2345 u125 125),Z7657,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3525,Z5654⟩,⟨⟨(R u61 Z1486 61),(R (R Z6990 u70 70) u89 89),(R u61 Z1486 61),(R u61 Z1486 61)⟩,Z2645,Z3848,(R (R Z5986 u68 68) u89 89)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6432 u118 118),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R Z1865 u98 98),Z7428,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2999,Z5148⟩,⟨⟨Z990,(R Z6736 u68 68),Z990,Z990⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),(R Z7543 u82 82),(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,Z3331,Z5413⟩,⟨⟨(R u96 Z1236 96),(R (R Z6875 u68 68) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2406 48),(R (R Z7700 u89 89) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3635,Z5707⟩,⟨⟨(R u96 Z1547 96),(R (R Z7028 u70 70) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2681,Z3875,(R Z6056 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6136,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1643 96),Z7105,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2759 u50 50),Z4859⟩,⟨⟨Z647,(R (R Z6516 u89 89) u118 118),Z647,Z647⟩,⟨Z1929,Z7458,Z1929,Z1929⟩,Z3080,Z5259⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6794 u68 68) u82 82),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u105 (R u75 Z2230 75) 105),(R Z7594 u98 98),(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,Z3397,Z5477⟩,⟨⟨Z1360,(R (R Z6946 u70 70) u82 82),Z1360,Z1360⟩,⟨(R u112 Z2481 112),(R Z7746 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3756,Z5765⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6316,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7134 u98 98),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2866,Z4955⟩,⟨⟨(R Z747 u11 11),Z6596,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u119 Z2006 119),(R (R Z7496 u82 82) u118 118),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u61 Z3127 61),Z5310⟩,⟨⟨(R (R Z1143 u82 82) u118 118),(R Z6820 u68 68),(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨(R u112 Z2286 112),(R (R Z7638 u89 89) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3495,Z5541⟩,⟨⟨(R u96 Z1444 96),(R (R Z6972 u70 70) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u118 118),(R Z7810 u118 118),(R (R (R Z2574 u82 82) u98 98) u118 118),(R (R (R Z2574 u82 82) u98 98) u118 118)⟩,Z3813,Z5857⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),(R Z6372 u82 82),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1818,(R Z7412 u89 89),Z1818,Z1818⟩,Z2962,Z5103⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z6717 u68 68) u70 70) u82 82),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2058 112),(R (R Z7523 u82 82) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5376⟩,⟨⟨Z1188,(R (R Z6845 u68 68) u98 98),Z1188,Z1188⟩,⟨(R u48 Z2359 48),Z7664,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3560,Z5668⟩,⟨⟨(R (R Z1514 u89 89) u125 125),(R (R (R Z6996 u70 70) u98 98) u118 118),(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,(R (R Z2649 u50 50) u51 51),Z3855,(R (R Z5992 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6452 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z7434 u89 89) u98 98),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,Z3018,Z5167⟩,⟨⟨Z997,(R Z6742 u68 68),Z997,Z997⟩,⟨Z2153,(R Z7567 u89 89),Z2153,Z2153⟩,Z3339,Z5420⟩,⟨⟨(R u96 Z1244 96),(R Z6889 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2429 112),(R (R Z7707 u89 89) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3642,Z5715⟩,⟨⟨(R u32 Z1573 32),Z7080,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u61 (R u49 Z2698 49) 61),Z4758,(R (R Z6062 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z263,Z6164,Z263,Z263⟩,⟨(R u96 Z1647 96),Z7110,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 Z2827 119),Z4874⟩,⟨⟨(R Z667 u73 73),(R Z6536 u98 98),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1943,Z7465,Z1943,Z1943⟩,(R u61 Z3108 61),Z5265⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R Z6798 u68 68) u82 82),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u48 Z2247 48),Z7602,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3433,Z5491⟩,⟨⟨(R u75 Z1403 75),(R (R Z6950 u70 70) u82 82),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2485 112),(R (R Z7761 u98 98) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763,Z5784⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6329 u118 118),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7170,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u49 Z2895 49),Z5007⟩,⟨⟨Z777,Z6621,Z777,Z777⟩,⟨(R u119 Z2017 119),(R (R Z7502 u82 82) u98 98),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u61 Z3164 61),Z5336⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R Z6827 u68 68),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R u61 Z2305 61),(R Z7644 u98 98),(R u61 Z2305 61),(R u61 Z2305 61)⟩,Z3501,Z5576⟩,⟨⟨(R u96 Z1458 96),(R Z6979 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2605 113),Z3827,Z5871⟩⟩,⟨⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),(R Z6396 u82 82),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨Z1822,Z7417,Z1822,Z1822⟩,(R Z2971 u50 50),Z5138⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z6721 u68 68) u70 70) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2071 112),(R (R Z7529 u82 82) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5388⟩,⟨⟨Z1195,(R (R Z6851 u68 68) u118 118),Z1195,Z1195⟩,⟨(R u112 Z2376 112),(R (R Z7688 u89 89) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3613,Z5684⟩,⟨⟨(R (R Z1518 u89 89) u125 125),(R (R Z7004 u70 70) u118 118),(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,Z2673,Z3862,(R Z6008 u68 68)⟩⟩,⟨⟨⟨Z565,Z6472,Z565,Z565⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7439 u89 89) u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z3032,Z5185⟩,⟨⟨Z1022,(R (R Z6779 u68 68) u82 82),Z1022,Z1022⟩,⟨(R u105 Z2168 105),Z7575,(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3359,Z5441⟩,⟨⟨(R u9 Z1260 9),(R (R Z6896 u70 70) u118 118),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2433 112),(R Z7720 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3649,Z5724⟩,⟨⟨(R u96 Z1599 96),(R Z7086 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u119 (R u113 Z2720 113) 119),Z4779,(R Z6078 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6302,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1652 96),(R Z7119 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u119 Z2835 119),Z4910⟩,⟨⟨(R Z692 u10 10),(R (R Z6552 u98 98) u118 118),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1974 u70 70) u118 118),(R Z7480 u118 118),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,(R u61 Z3114 61),Z5280⟩,⟨⟨Z1100,(R (R Z6807 u68 68) u89 89),Z1100,Z1100⟩,⟨(R u48 Z2260 48),Z7610,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3452,Z5508⟩,⟨⟨(R u32 Z1419 32),(R (R Z6960 u70 70) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2506 113),Z7773,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3769,Z5807⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6338,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7401 u82 82) u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u49 Z2908 49),Z5062⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6664,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u119 Z2023 119),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R (R Z3205 u118 118) u125 125),Z5359⟩,⟨⟨Z1160,(R (R Z6833 u68 68) u89 89),Z1160,Z1160⟩,⟨(R u105 Z2328 105),(R Z7650 u98 98),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3519,Z5623⟩,⟨⟨(R u61 Z1479 61),(R (R Z6984 u70 70) u89 89),(R u61 Z1479 61),(R u61 Z1479 61)⟩,(R u113 Z2615 113),Z3831,(R (R Z5954 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),(R Z6412 u98 98),(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨Z1834,(R Z7423 u89 89),Z1834,Z1834⟩,Z2995,Z5144⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6728 u68 68) u70 70),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u105 Z2110 105),(R Z7536 u82 82),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3320,Z5404⟩,⟨⟨(R u32 Z1218 32),(R (R Z6858 u68 68) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2389 112),(R (R Z7694 u89 89) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3619,Z5702⟩,⟨⟨(R u32 Z1533 32),(R (R Z7011 u70 70) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2677,Z3868,(R Z6042 u70 70)⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),Z6488,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1899,(R Z7445 u98 98),Z1899,Z1899⟩,Z3048,Z5217⟩,⟨⟨(R (R Z1038 u68 68) u82 82),(R (R Z6783 u68 68) u98 98),(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨Z2206,(R Z7582 u89 89),Z2206,Z2206⟩,Z3378,Z5457⟩,⟨⟨(R u9 Z1270 9),(R Z6934 u70 70),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2472 112),(R Z7730 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3661,Z5745⟩,⟨⟨(R u96 Z1604 96),(R Z7093 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2744,Z4803,(R Z6094 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z6124,Z159,Z159⟩,⟨(R u32 Z1629 32),Z7099,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2755 u50 50),Z4849⟩,⟨⟨(R u9 Z624 9),(R Z6500 u89 89),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1924,Z7453,Z1924,Z1924⟩,Z3054,Z5248⟩,⟨⟨(R Z1064 u17 17),(R Z6790 u68 68),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u105 Z2226 105),(R Z7589 u98 98),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3390,Z5464⟩,⟨⟨Z1322,(R (R Z6941 u70 70) u118 118),Z1322,Z1322⟩,⟨(R u112 Z2478 112),(R Z7742 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3712,Z5758⟩⟩,⟨⟨⟨Z310,(R Z6308 u89 89),Z310,Z310⟩,⟨(R u96 Z1657 96),(R Z7126 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2840,Z4932⟩,⟨⟨(R u74 Z704 74),Z6580,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1984,(R (R Z7491 u82 82) u98 98),Z1984,Z1984⟩,(R u61 Z3121 61),Z5305⟩,⟨⟨Z1112,(R Z6815 u68 68),Z1112,Z1112⟩,⟨(R u112 Z2279 112),(R Z7634 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3488,Z5537⟩,⟨⟨(R u32 Z1430 32),(R (R Z6966 u70 70) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2515 113),(R Z7803 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3794,Z5814⟩⟩,⟨⟨⟨Z378,(R Z6365 u82 82),Z378,Z378⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7408 u82 82),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2946,Z5078⟩,⟨⟨Z894,Z6704,Z894,Z894⟩,⟨(R u48 Z2047 48),(R (R Z7519 u82 82) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u61 Z3224 61),Z5372⟩,⟨⟨(R u119 Z1181 119),(R (R Z6840 u68 68) u98 98),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2349 48),Z7658,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3553,Z5659⟩,⟨⟨Z1500,(R (R Z6992 u70 70) u98 98),Z1500,Z1500⟩,Z2646,Z3849,(R (R Z5987 u68 68) u89 89)⟩⟩,⟨⟨⟨(R u75 Z545 75),Z6440,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7429 u118 118),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,Z3005,Z5160⟩,⟨⟨Z992,(R (R Z6737 u68 68) u89 89),Z992,Z992⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),(R Z7544 u82 82),(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,Z3333,Z5414⟩,⟨⟨(R u96 Z1238 96),(R (R Z6876 u68 68) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2408 48),(R Z7702 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3637,Z5708⟩,⟨⟨(R u96 Z1548 96),(R (R Z7029 u70 70) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u61 (R u49 Z2686 49) 61),Z3881,(R (R Z6057 u70 70) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6140,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1644 96),(R Z7107 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u119 Z2815 119),Z4861⟩,⟨⟨Z648,(R Z6524 u89 89),Z648,Z648⟩,⟨Z1930,Z7459,Z1930,Z1930⟩,Z3101,Z5260⟩,⟨⟨Z1070,(R (R (R Z6795 u68 68) u82 82) u89 89),Z1070,Z1070⟩,⟨(R u105 (R u75 Z2231 75) 105),(R Z7595 u98 98),(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,Z3399,Z5478⟩,⟨⟨Z1375,(R (R Z6947 u70 70) u82 82),Z1375,Z1375⟩,⟨(R u112 Z2482 112),(R (R Z7754 u98 98) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3759,Z5775⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6318,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1734 u2 2) u33 33),Z7146,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u119 Z2873 119),Z4969⟩,⟨⟨(R u75 Z761 75),Z6608,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u119 Z2009 119),(R Z7498 u82 82),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u61 Z3130 61),Z5312⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u118 118),(R Z6821 u68 68),(R (R (R Z1144 u70 70) u82 82) u118 118),(R (R (R Z1144 u70 70) u82 82) u118 118)⟩,⟨(R u112 Z2287 112),(R Z7640 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3496,Z5547⟩,⟨⟨(R u96 Z1445 96),(R Z6973 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7815,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3816,Z5860⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z6380 u82 82),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1819,(R Z7413 u98 98),Z1819,Z1819⟩,Z2965,Z5104⟩,⟨⟨Z936,(R (R Z6718 u68 68) u70 70),Z936,Z936⟩,⟨(R u112 Z2061 112),(R (R Z7525 u82 82) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5377⟩,⟨⟨(R u119 Z1190 119),(R (R Z6846 u68 68) u98 98),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2361 48),Z7665,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3561,Z5669⟩,⟨⟨(R (R Z1515 u89 89) u125 125),(R (R Z6998 u70 70) u98 98),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R (R Z2651 u50 50) u51 51),Z3858,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6456 u98 98),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1871,(R Z7435 u89 89),Z1871,Z1871⟩,(R Z3021 u51 51),Z5178⟩,⟨⟨Z999,(R (R Z6743 u68 68) u118 118),Z999,Z999⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z7568 u98 98),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3351,Z5432⟩,⟨⟨(R u96 Z1245 96),(R (R Z6890 u70 70) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2430 112),(R Z7709 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3644,Z5716⟩,⟨⟨(R u32 Z1575 32),(R Z7083 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u61 (R u49 Z2699 49) 61),Z4763,(R (R Z6064 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z6294 u82 82),Z267,Z267⟩,⟨(R u96 Z1649 96),(R Z7113 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 Z2832 119),Z4875⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6540 u98 98),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1971 u98 98) u118 118),Z7466,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u61 Z3109 61),Z5266⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z6800 u68 68) u82 82),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u48 Z2248 48),Z7606,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3434,Z5492⟩,⟨⟨(R u75 Z1406 75),(R (R Z6951 u70 70) u82 82),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2487 112),(R Z7766 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3764,Z5785⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6330 u118 118),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1765,(R Z7398 u82 82),Z1765,Z1765⟩,(R u61 (R u49 Z2898 49) 61),Z5016⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6623,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u119 Z2019 119),(R Z7503 u82 82),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u61 Z3165 61),Z5337⟩,⟨⟨Z1148,(R (R (R Z6829 u68 68) u89 89) u98 98),Z1148,Z1148⟩,⟨(R u61 Z2311 61),(R Z7646 u98 98),(R u61 Z2311 61),(R u61 Z2311 61)⟩,Z3505,Z5581⟩,⟨⟨Z1466,(R Z6980 u70 70),Z1466,Z1466⟩,(R u119 (R u113 Z2612 113) 119),Z3828,(R Z5879 u70 70)⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z6402,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨Z1828,(R Z7418 u118 118),Z1828,Z1828⟩,Z2986,Z5139⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6722 u68 68) u70 70),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2073 112),(R Z7531 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5389⟩,⟨⟨(R u32 Z1209 32),(R Z6853 u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2377 112),(R (R Z7689 u89 89) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3616,Z5692⟩,⟨⟨(R u32 Z1522 32),(R Z7006 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2674,Z3863,(R (R Z6012 u68 68) u118 118)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),(R Z6474 u118 118),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7441 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3044,Z5186⟩,⟨⟨Z1024,(R Z6780 u68 68),Z1024,Z1024⟩,⟨(R u105 (R u74 Z2169 74) 105),(R (R Z7578 u89 89) u98 98),(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,Z3372,Z5453⟩,⟨⟨Z1261,(R Z6898 u70 70),Z1261,Z1261⟩,⟨(R u112 Z2435 112),(R Z7721 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3651,Z5727⟩,⟨⟨(R u96 Z1600 96),(R Z7087 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2726 113),Z4782,(R Z6080 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6304,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1653 96),(R Z7120 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 Z2836 119),Z4911⟩,⟨⟨(R Z694 u10 10),(R Z6560 u98 98),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z7481 u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,(R u61 Z3115 61),Z5287⟩,⟨⟨Z1101,(R (R Z6808 u68 68) u98 98),Z1101,Z1101⟩,⟨(R u48 Z2261 48),Z7620,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3455,Z5521⟩,⟨⟨(R u32 Z1420 32),(R (R Z6961 u70 70) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2507 113),Z7774,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3771,Z5809⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6344,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7402 u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u61 (R u49 Z2911 49) 61),Z5063⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6668,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2025,(R (R Z7513 u82 82) u89 89),Z2025,Z2025⟩,(R (R Z3206 u118 118) u125 125),Z5360⟩,⟨⟨Z1162,(R (R (R Z6834 u68 68) u89 89) u118 118),Z1162,Z1162⟩,⟨(R u105 Z2332 105),Z7652,(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3521,Z5624⟩,⟨⟨(R u61 Z1482 61),(R (R Z6986 u70 70) u89 89),(R u61 Z1482 61),(R u61 Z1482 61)⟩,(R u113 Z2616 113),Z3832,(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z6416,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨Z1844,(R Z7424 u98 98),Z1844,Z1844⟩,Z2996,Z5145⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6729 u68 68) u70 70),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u105 Z2121 105),(R Z7537 u82 82),(R u105 Z2121 105),(R u105 Z2121 105)⟩,Z3322,Z5405⟩,⟨⟨(R u32 Z1221 32),(R Z6860 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2402 48),(R (R Z7695 u89 89) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3620,Z5704⟩,⟨⟨(R u32 Z1534 32),(R Z7013 u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2678,Z3869,(R (R Z6046 u70 70) u82 82)⟩⟩,⟨⟨⟨Z618,(R (R Z6494 u89 89) u98 98),Z618,Z618⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7447 u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3049,Z5224⟩,⟨⟨(R (R Z1039 u68 68) u82 82),(R Z6784 u68 68),(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z7583 u89 89) u118 118),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3380,Z5458⟩,⟨⟨(R u9 Z1273 9),(R (R Z6935 u70 70) u89 89),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2473 112),(R Z7733 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3663,Z5746⟩,⟨⟨(R u96 Z1605 96),Z7095,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2748,Z4811,(R Z6095 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R Z6128 u89 89),Z160,Z160⟩,⟨(R u32 Z1631 32),(R Z7102 u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R Z2756 u50 50),Z4850⟩,⟨⟨Z628,(R Z6504 u89 89),Z628,Z628⟩,⟨Z1925,Z7455,Z1925,Z1925⟩,Z3075,Z5256⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6791 u68 68),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u105 (R u75 Z2228 75) 105),(R Z7591 u98 98),(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,Z3394,Z5473⟩,⟨⟨(R Z1330 u10 10),(R Z6943 u70 70),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2479 112),(R (R Z7743 u98 98) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3715,Z5759⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6310 u98 98),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1658 96),(R Z7131 u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2864 u55 55),Z4935⟩,⟨⟨(R Z721 u70 70),(R Z6584 u118 118),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1988,(R Z7492 u82 82),Z1988,Z1988⟩,(R u61 Z3124 61),Z5306⟩,⟨⟨Z1114,(R (R Z6818 u68 68) u89 89),Z1114,Z1114⟩,⟨(R u112 Z2280 112),(R Z7635 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3489,Z5538⟩,⟨⟨(R u32 Z1432 32),(R Z6968 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7806,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3799,Z5816⟩⟩,⟨⟨⟨Z379,(R Z6367 u82 82),Z379,Z379⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7409 u82 82),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2958,Z5091⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6713 u68 68) u70 70),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2048 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3260 u125 125),Z5373⟩,⟨⟨Z1186,(R (R Z6842 u68 68) u98 98),Z1186,Z1186⟩,⟨(R u48 Z2350 48),Z7661,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3555,Z5660⟩,⟨⟨Z1506,(R (R Z6993 u70 70) u98 98),Z1506,Z1506⟩,Z2647,Z3852,(R (R Z5988 u68 68) u89 89)⟩⟩,⟨⟨⟨(R u75 Z557 75),Z6444,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1867 u68 68) u98 98),Z7431,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,Z3006,Z5163⟩,⟨⟨Z993,(R (R Z6738 u68 68) u98 98),Z993,Z993⟩,⟨Z2136,(R (R Z7552 u82 82) u118 118),Z2136,Z2136⟩,Z3335,Z5415⟩,⟨⟨(R u96 Z1241 96),(R (R Z6887 u70 70) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2410 48),(R Z7703 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3639,Z5713⟩,⟨⟨(R u96 Z1549 96),Z7069,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 Z2687 49),Z4741,(R (R Z6058 u70 70) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z261,Z6148,Z261,Z261⟩,⟨(R u96 Z1645 96),(R Z7108 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u119 Z2821 119),Z4865⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6528 u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1931,Z7462,Z1931,Z1931⟩,Z3104,Z5263⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R (R Z6796 u68 68) u82 82) u98 98),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u75 Z2235 75),Z7597,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3403,Z5479⟩,⟨⟨(R Z1383 u11 11),(R (R (R Z6948 u70 70) u82 82) u89 89),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2483 112),(R Z7757 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3760,Z5776⟩⟩,⟨⟨⟨Z336,Z6326,Z336,Z336⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7147 u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2892 u118 118),Z4992⟩,⟨⟨(R u75 Z767 75),(R Z6612 u118 118),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u119 Z2015 119),(R Z7499 u82 82),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3158,Z5317⟩,⟨⟨(R (R Z1145 u70 70) u118 118),(R (R Z6824 u68 68) u118 118),(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z2295,(R Z7641 u89 89),Z2295,Z2295⟩,Z3498,Z5548⟩,⟨⟨(R u96 Z1456 96),(R Z6974 u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2603 113),Z3817,Z5866⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R (R Z6384 u82 82) u118 118),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1820,Z7414,Z1820,Z1820⟩,(R Z2968 u50 50),Z5105⟩,⟨⟨Z941,(R (R Z6719 u68 68) u70 70),Z941,Z941⟩,⟨(R u112 Z2064 112),(R (R (R Z7526 u82 82) u98 98) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5380⟩,⟨⟨(R u119 Z1192 119),(R Z6848 u68 68),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2364 48),Z7676,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3568,Z5671⟩,⟨⟨(R Z1516 u125 125),(R Z7001 u70 70),(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R (R Z2652 u50 50) u51 51),Z3860,(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z6460,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1873,(R Z7436 u89 89),Z1873,Z1873⟩,(R Z3023 u51 51),Z5183⟩,⟨⟨Z1003,(R Z6745 u68 68),Z1003,Z1003⟩,⟨(R u105 Z2165 105),Z7569,(R u105 Z2165 105),(R u105 Z2165 105)⟩,Z3352,Z5436⟩,⟨⟨(R u9 Z1257 9),(R (R Z6891 u70 70) u98 98),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2431 112),(R Z7710 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3645,Z5720⟩,⟨⟨(R u32 Z1580 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u49 Z2700 49),Z4773,(R Z6066 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6298,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1650 96),Z7115,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 Z2833 119),Z4900⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6546 u98 98),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z7474 u118 118),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R u61 Z3111 61),Z5267⟩,⟨⟨Z1095,(R (R Z6804 u68 68) u82 82),Z1095,Z1095⟩,⟨(R u48 Z2255 48),(R Z7607 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3436,Z5505⟩,⟨⟨(R Z1408 u89 89),(R (R (R Z6954 u70 70) u82 82) u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u49 Z2499 49),Z7770,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3765,Z5786⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6331 u118 118),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7399 u82 82),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u49 Z2902 49),Z5020⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6624,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u119 Z2020 119),(R Z7504 u82 82),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u61 Z3166 61),Z5352⟩,⟨⟨Z1151,(R (R Z6830 u68 68) u89 89),Z1151,Z1151⟩,⟨(R u61 Z2315 61),(R (R Z7647 u98 98) u118 118),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3506,Z5585⟩,⟨⟨(R u61 Z1475 61),(R (R (R Z6982 u70 70) u89 89) u98 98),(R u61 Z1475 61),(R u61 Z1475 61)⟩,(R u119 (R u113 Z2613 113) 119),Z3829,Z5895⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z6404,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨Z1831,Z7420,Z1831,Z1831⟩,Z2993,Z5140⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6723 u68 68) u70 70),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2074 112),(R Z7533 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5393⟩,⟨⟨(R u32 Z1210 32),(R Z6854 u68 68),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2385 112),(R (R Z7691 u89 89) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3617,Z5696⟩,⟨⟨(R u32 Z1530 32),(R Z7007 u70 70),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2675,Z3864,(R Z6024 u68 68)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R Z6476 u118 118),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7442 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3046,Z5198⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6781 u68 68),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u105 (R u74 Z2172 74) 105),(R Z7579 u89 89),(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,Z3373,Z5454⟩,⟨⟨(R u9 Z1264 9),(R (R Z6932 u70 70) u82 82),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2436 112),(R (R Z7724 u89 89) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3652,Z5743⟩,⟨⟨(R u96 Z1601 96),(R (R Z7090 u82 82) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2742,Z4789,(R (R Z6084 u70 70) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z6305 u89 89),Z300,Z300⟩,⟨(R u96 Z1654 96),(R Z7122 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 Z2837 119),Z4916⟩,⟨⟨Z695,(R Z6564 u98 98),Z695,Z695⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),Z7486,(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,(R u61 Z3117 61),Z5290⟩,⟨⟨Z1102,(R Z6810 u68 68),Z1102,Z1102⟩,⟨(R u112 Z2269 112),(R Z7624 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3456,Z5526⟩,⟨⟨(R u32 Z1424 32),(R Z6962 u70 70),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2508 113),(R Z7788 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3773,Z5810⟩⟩,⟨⟨⟨Z353,(R Z6356 u82 82),Z353,Z353⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7403 u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2921 113),Z5068⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6678 u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2032 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3207 u125 125),Z5363⟩,⟨⟨Z1175,(R (R Z6836 u68 68) u89 89),Z1175,Z1175⟩,⟨(R u105 Z2334 105),Z7654,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3522,Z5641⟩,⟨⟨(R u61 Z1484 61),(R (R (R Z6987 u70 70) u89 89) u118 118),(R u61 Z1484 61),(R u61 Z1484 61)⟩,(R u113 Z2617 113),Z3842,(R Z5980 u68 68)⟩⟩,⟨⟨⟨(R u74 Z504 74),Z6420,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1850,Z7425,Z1850,Z1850⟩,Z2997,Z5146⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6734 u68 68) u82 82),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z7540 u82 82),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,Z3326,Z5409⟩,⟨⟨(R u96 Z1229 96),(R Z6861 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2403 48),(R Z7697 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3632,Z5705⟩,⟨⟨(R u32 Z1535 32),(R Z7014 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2679,Z3870,(R (R Z6048 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u9 Z619 9),(R (R Z6496 u89 89) u98 98),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7448 u98 98) u118 118),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3050,Z5225⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R Z6785 u68 68),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u105 Z2217 105),(R Z7585 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3384,Z5460⟩,⟨⟨(R Z1276 u17 17),(R (R Z6936 u70 70) u98 98),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2474 112),(R (R Z7736 u98 98) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3665,Z5747⟩,⟨⟨(R u96 Z1606 96),(R Z7096 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2749,Z4828,Z6110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6132 u98 98),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1642 32),Z7104,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2757 u50 50),Z4854⟩,⟨⟨Z634,(R Z6512 u89 89),Z634,Z634⟩,⟨Z1927,(R Z7456 u118 118),Z1927,Z1927⟩,Z3077,Z5258⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z6793 u68 68) u82 82),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u105 Z2229 105),(R (R Z7592 u98 98) u118 118),(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3395,Z5476⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z6944 u70 70),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2480 112),(R Z7745 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3719,Z5764⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z6314,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1723,(R (R Z7132 u98 98) u118 118),Z1723,Z1723⟩,(R Z2865 u55 55),Z4942⟩,⟨⟨Z724,Z6592,Z724,Z724⟩,⟨Z1990,(R Z7493 u82 82),Z1990,Z1990⟩,(R u61 Z3126 61),Z5308⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R (R Z6819 u68 68) u98 98),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u112 Z2281 112),(R Z7637 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3491,Z5540⟩,⟨⟨(R u96 Z1440 96),(R (R Z6971 u70 70) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2550 113),(R Z7809 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3810,Z5832⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),(R Z6368 u82 82),(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R (R Z1817 u67 67) u97 97),Z7411,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2959,Z5092⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6716 u68 68) u70 70),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2050 48),(R (R Z7522 u82 82) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3264,Z5374⟩,⟨⟨(R u119 Z1187 119),(R (R (R Z6843 u68 68) u98 98) u118 118),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2352 48),(R Z7662 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3559,Z5661⟩,⟨⟨(R Z1513 u89 89),(R (R Z6995 u70 70) u98 98),(R Z1513 u89 89),(R Z1513 u89 89)⟩,Z2648,Z3854,(R (R Z5990 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6450 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1868 u68 68) u98 98),Z7432,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,Z3009,Z5164⟩,⟨⟨Z995,(R Z6740 u68 68),Z995,Z995⟩,⟨Z2150,(R (R Z7559 u82 82) u118 118),Z2150,Z2150⟩,Z3337,Z5416⟩,⟨⟨(R u96 Z1242 96),(R Z6888 u70 70),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2428 112),(R Z7706 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3641,Z5714⟩,⟨⟨(R u96 Z1558 96),(R Z7071 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u49 Z2688 49),Z4757,(R (R Z6059 u70 70) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z6152 u118 118),Z262,Z262⟩,⟨(R u96 Z1646 96),Z7109,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u119 Z2822 119),Z4871⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6534 u98 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1934,(R Z7463 u118 118),Z1934,Z1934⟩,(R u61 Z3106 61),Z5264⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z6797 u68 68) u82 82),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u48 Z2243 48),(R Z7600 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3410,Z5480⟩,⟨⟨(R u75 Z1394 75),(R (R (R Z6949 u70 70) u82 82) u98 98),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2484 112),(R (R Z7760 u98 98) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3762,Z5780⟩⟩,⟨⟨⟨Z346,Z6328,Z346,Z346⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7149,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2893,Z5001⟩,⟨⟨Z774,Z6620,Z774,Z774⟩,⟨Z2016,(R (R Z7501 u82 82) u89 89),Z2016,Z2016⟩,(R u61 Z3163 61),Z5330⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u118 118),(R Z6826 u68 68),(R (R (R Z1146 u70 70) u82 82) u118 118),(R (R (R Z1146 u70 70) u82 82) u118 118)⟩,⟨(R u61 Z2303 61),(R Z7643 u98 98),(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3500,Z5574⟩,⟨⟨(R u96 Z1457 96),(R Z6976 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2604 113),Z3823,Z5869⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R Z6392 u82 82),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1821,Z7415,Z1821,Z1821⟩,(R Z2970 u50 50),Z5137⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R (R Z6720 u68 68) u70 70) u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u112 Z2065 112),(R (R Z7528 u82 82) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5381⟩,⟨⟨(R u119 Z1193 119),(R Z6850 u68 68),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2375 112),Z7685,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3572,Z5679⟩,⟨⟨(R (R Z1517 u89 89) u125 125),(R Z7003 u70 70),(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,Z2669,Z3861,(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6464,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1874,(R Z7438 u89 89),Z1874,Z1874⟩,Z3031,Z5184⟩,⟨⟨Z1005,(R Z6746 u68 68),Z1005,Z1005⟩,⟨(R u105 (R u74 Z2166 74) 105),Z7570,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,Z3357,Z5440⟩,⟨⟨Z1258,(R Z6892 u70 70),Z1258,Z1258⟩,⟨(R u112 Z2432 112),(R (R Z7718 u89 89) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3647,Z5723⟩,⟨⟨(R u32 Z1582 32),(R (R Z7085 u82 82) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u119 (R u113 Z2719 113) 119),Z4774,(R Z6072 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z6300,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1651 96),(R (R Z7118 u89 89) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 Z2834 119),Z4903⟩,⟨⟨Z671,(R Z6548 u98 98),Z671,Z671⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),Z7477,(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z1973 u70 70) u98 98) u118 118)⟩,(R u61 Z3112 61),Z5274⟩,⟨⟨Z1096,(R Z6806 u68 68),Z1096,Z1096⟩,⟨(R u48 Z2259 48),Z7609,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3439,Z5506⟩,⟨⟨(R u32 Z1418 32),(R Z6959 u70 70),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7771 u118 118),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3767,Z5787⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6332 u118 118),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7400 u82 82) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u61 (R u49 Z2904 49) 61),Z5027⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6656 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u119 Z2022 119),(R (R Z7507 u82 82) u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3184,Z5353⟩,⟨⟨Z1159,(R (R Z6831 u68 68) u89 89),Z1159,Z1159⟩,⟨(R u105 Z2326 105),(R Z7649 u98 98),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3517,Z5597⟩,⟨⟨(R u61 Z1476 61),(R (R Z6983 u70 70) u89 89),(R u61 Z1476 61),(R u61 Z1476 61)⟩,(R u119 (R u113 Z2614 113) 119),Z3830,(R Z5934 u118 118)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6408 u89 89),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1833,Z7421,Z1833,Z1833⟩,Z2994,Z5143⟩,⟨⟨Z967,(R (R (R Z6726 u68 68) u70 70) u118 118),Z967,Z967⟩,⟨Z2079,(R (R Z7534 u82 82) u118 118),Z2079,Z2079⟩,Z3318,Z5394⟩,⟨⟨(R u32 Z1216 32),(R Z6857 u68 68),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7692 u89 89) u98 98) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3618,Z5699⟩,⟨⟨(R u32 Z1531 32),(R Z7010 u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2676,Z3866,(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R u75 (R u74 Z594 74) 75),Z6484,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7444 u98 98),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3047,Z5211⟩,⟨⟨(R Z1037 u82 82),(R (R Z6782 u68 68) u89 89),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2189,(R Z7580 u89 89),Z2189,Z2189⟩,Z3375,Z5455⟩,⟨⟨(R u9 Z1266 9),(R Z6933 u70 70),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2471 48),(R (R Z7725 u89 89) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3660,Z5744⟩,⟨⟨(R u96 Z1602 96),(R Z7092 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2743,Z4802,(R Z6092 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z308,(R Z6306 u89 89),Z308,Z308⟩,⟨(R u96 Z1655 96),(R (R Z7123 u89 89) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 Z2838 119),Z4926⟩,⟨⟨(R Z697 u10 10),Z6572,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1977,(R Z7489 u82 82),Z1977,Z1977⟩,(R u61 Z3119 61),Z5303⟩,⟨⟨Z1103,(R Z6812 u68 68),Z1103,Z1103⟩,⟨(R u112 Z2273 112),Z7630,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3458,Z5529⟩,⟨⟨(R u32 Z1425 32),(R Z6963 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2511 113),(R Z7789 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3774,Z5812⟩⟩,⟨⟨⟨Z354,(R (R Z6360 u82 82) u89 89),Z354,Z354⟩,⟨Z1796,(R Z7405 u82 82),Z1796,Z1796⟩,(R u113 (R u105 Z2927 105) 113),Z5071⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6680 u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2039 48),(R (R Z7516 u82 82) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3208 u118 118) u125 125),Z5369⟩,⟨⟨Z1177,(R (R Z6837 u68 68) u89 89),Z1177,Z1177⟩,⟨(R u105 Z2339 105),(R Z7655 u118 118),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3524,Z5653⟩,⟨⟨(R u61 Z1485 61),(R (R Z6989 u70 70) u89 89),(R u61 Z1485 61),(R u61 Z1485 61)⟩,Z2628,Z3847,(R (R Z5985 u68 68) u89 89)⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z6428,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨Z1852,Z7426,Z1852,Z1852⟩,Z2998,Z5147⟩,⟨⟨Z989,(R Z6735 u68 68),Z989,Z989⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),(R (R Z7541 u82 82) u118 118),(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,Z3328,Z5412⟩,⟨⟨(R u96 Z1235 96),(R (R Z6869 u68 68) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2405 48),(R Z7699 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3633,Z5706⟩,⟨⟨(R u96 Z1546 96),(R (R Z7022 u70 70) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2680,Z3874,(R Z6050 u70 70)⟩⟩,⟨⟨⟨Z621,(R Z6497 u89 89),Z621,Z621⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7450 u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3051,Z5230⟩,⟨⟨Z1042,(R Z6787 u68 68),Z1042,Z1042⟩,⟨(R u105 (R u75 Z2219 75) 105),(R Z7586 u89 89),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,Z3385,Z5461⟩,⟨⟨Z1307,(R Z6937 u70 70),Z1307,Z1307⟩,⟨(R u112 Z2475 112),(R Z7738 u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3668,Z5751⟩,⟨⟨(R u96 Z1607 96),(R Z7097 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2750,Z4839,Z6112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20238 ok20238)
