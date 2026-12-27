import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s35162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 6936741460621285212172) (lf 57349)) (node (lf 86441664369572614215221262) (lf 138549404860480) (lf 7674728341350577111096) (lf 86441664369572614215221262)) (node (lf 44535120437257) (lf 100059853537326) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584210991) (lf 114355585286180) (lf 7584210991) (lf 7584210991))) (node (node (lf 9739988966106397196292) (lf 3178869) (lf 1098959680723779604) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 4832215056) (lf 9003056050843736145988) (lf 58827831894059)) (node (lf 53331750412305) (lf 1135043457619820664) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986798679) (lf 1098983325056270396) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 83567178965016) (lf 891806189405683748) (lf 10134659219)) (node (lf 65424767508531) (lf 810733705034432536) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407855819) (lf 1135026961187029064) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 6567671468958578475016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893321) (lf 102266661527610) (lf 7305757421183091310630) (lf 10268893321)) (node (lf 1423172670715281436) (lf 1116976278525575192) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852564517) (lf 765688908842614796) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 7231970428395444469768) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335431) (lf 3490121) (lf 7748461250260765179916) (lf 1335431)) (node (lf 2214830097) (lf 1008919579315667022) (lf 8707800052675719594040) (lf 2214830097)) (node (lf 5436432453) (lf 138546787188782) (lf 5436432453) (lf 5436432453)) (node (lf 13577380161132323209296) (lf 1062954526560845862) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476770955) (lf 3359103) (lf 7748461254658811691028) (lf 11476770955)) (node (lf 1941645) (lf 138550545711120) (lf 8707800062571324244042) (lf 1941645)) (node (lf 15034097870) (lf 9150593966940080570422) (lf 15034097870) (lf 15034097870)) (node (lf 70926621122617) (lf 1062972120760156228) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1243008891927830532) (lf 89620667023388) (lf 1044936275599491108) (lf 1243008891927830532)) (node (lf 9076653869361651826838) (lf 1008889885857529880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402653) (lf 9298167939321234718810) (lf 8389402653) (lf 8389402653)) (node (lf 1007727) (lf 7231790284410349322248) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 136351522775160) (lf 9002839863767970807850) (lf 6107389979)) (node (lf 532543) (lf 981883685282988060) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 945860934504169484) (lf 15638257863) (lf 15638257863)) (node (lf 3244315) (lf 7748524298456525225992) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 8560172032700990390284) (lf 2483200005)) (node (lf 352291) (lf 1117015865977405536) (lf 8707755018878469062716) (lf 352291)) (node (lf 892997) (lf 102266661568570) (lf 892997) (lf 892997)) (node (lf 16577880243) (lf 846774592856358962) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 10939121680) (lf 8707745989688981749780) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 117653516058640) (lf 9003074085033454960744) (lf 11289920815357025861650)) (node (lf 14161584277) (lf 9298276008120105762874) (lf 14161584277) (lf 14161584277)) (node (lf 17249018041) (lf 945866985240674378) (lf 17249018041) (lf 17249018041))) (node (node (lf 6641530511650192507012) (lf 1008913529384468508) (lf 1098986069003108388) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 8264961083723387158552) (lf 12416622745) (lf 12416622745)) (node (lf 17248821409) (lf 860268901815189512) (lf 17248821409) (lf 17248821409)) (node (lf 1958079) (lf 936823494652755976) (lf 1958079) (lf 1958079))) (node (node (lf 4093878299) (lf 1008913531129298998) (lf 7674674294856513683506) (lf 4093878299)) (node (lf 680003) (lf 981870486714056732) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 801722103908155412) (lf 16712016101) (lf 16712016101)) (node (lf 3227943) (lf 8707908112678497615880) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9002947933666353479692) (lf 9597689991)) (node (lf 15503646887) (lf 83570400100368) (lf 8560181070686570725444) (lf 15503646887)) (node (lf 131405532717255) (lf 12080513096) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 945860937456959544) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035172900632860393480) (lf 123156241842192) (lf 9002947938064399990804) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 1117005965339246608) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761433) (lf 1117015860944044096) (lf 1761433) (lf 1761433)) (node (lf 16846315707) (lf 1098992671106433104) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 113262784528430) (lf 1044950569250865188) (lf 14429905047)) (node (lf 103916399648939) (lf 981868287690866712) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 936823495659749384) (lf 1892515) (lf 1892515)) (node (lf 141304157634784) (lf 9002776794681489833992) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 6936696433977169445004) (lf 1116999922454822970) (lf 7748569357542543196210) (lf 6936696433977169445004)) (node (lf 98531217821732469624815622) (lf 9298140883638609985564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 1062954525352886292) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 846753699786424332) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 6789203536828359393292) (lf 155655)) (node (lf 1564833) (lf 117660831105096) (lf 9002893914660080746552) (lf 1564833)) (node (lf 12101532530700077006856) (lf 1135009369000722478) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449731119) (lf 127550328922148) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268778631) (lf 3342709) (lf 6789167512429386874900) (lf 10268778631)) (node (lf 10994736881380117200906) (lf 136347495284752) (lf 7748569368537659473990) (lf 10994736881380117200906)) (node (lf 5436416017) (lf 927841584031465526) (lf 5436416017) (lf 5436416017)) (node (lf 16712130743) (lf 909834889686761540) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 107212584845336) (lf 882803388063301668) (lf 12013723795)) (node (lf 65424633258023) (lf 702645109585575960) (lf 65424633258023) (lf 65424633258023)) (node (lf 999919527894007962) (lf 136347495825480) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304224719037) (lf 7305541231908302716936) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416393365) (lf 13087703104) (lf 7748515307749944885286) (lf 12416393365)) (node (lf 12685107381) (lf 85766202310684) (lf 12685107381) (lf 12685107381)) (node (lf 15638241477) (lf 846753702135431180) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 8560136001704948105224) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3359055) (lf 7231970430594467725324) (lf 1597579)) (node (lf 4362346521) (lf 1008923977362178134) (lf 9003056044246666379320) (lf 4362346521)) (node (lf 614469) (lf 1117015860944044078) (lf 614469) (lf 614469)) (node (lf 8255348851) (lf 882810541734133802) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476885643) (lf 3473791) (lf 7231970434992514236436) (lf 11476885643)) (node (lf 61026049810471) (lf 1008906378532012048) (lf 9002956974950468698186) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 981886979388473402) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950943288) (lf 945864786217418822) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 819744752848519196) (lf 891816085010481188) (lf 10537312403)) (node (lf 66524816023607) (lf 837768496938434584) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 9298276029010826690656) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 7748299118475156291592) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 138550546030716) (lf 7674728333653995716650) (lf 12550643867)) (node (lf 1564859) (lf 1135006072613863452) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 1062926485121654796) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 7674755336560062316552) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3244381) (lf 7748524300655548481548) (lf 10000343173)) (node (lf 1466531) (lf 138549404860528) (lf 9002920938456868274236) (lf 1466531)) (node (lf 12249124497688330010636) (lf 1116994974249844794) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 9224480056519836713138) (lf 936853737799548978) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 13087703056) (lf 7748524305053594992660) (lf 3154255887)) (node (lf 133602945179827) (lf 136347495432208) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007189) (lf 7516782656) (lf 2007189) (lf 2007189)) (node (lf 8389615731) (lf 1062960575552520266) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 1116999920441557020) (lf 1044943972181000228) (lf 3691175955)) (node (lf 1531963) (lf 837753097870065688) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 747672311309844488) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 1098953083654012936) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 8707709977384637136946) (lf 33537050976269)) (node (lf 1728707) (lf 1134992876326354972) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 882810540257738772) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 6789068428839538032652) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8707908114877520871436) (lf 11208351879)) (node (lf 1515687) (lf 98966515712016) (lf 7748542345840383574084) (lf 1515687)) (node (lf 8191291231262545068174) (lf 1117005969366122574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549861) (lf 1062954527768805432) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035389081661512728584) (lf 136350381572112) (lf 9003056024455457079316) (lf 10035389081661512728584)) (node (lf 103916265447573) (lf 117655261069328) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843353) (lf 1135043453861691456) (lf 1843353) (lf 1843353)) (node (lf 9298289549712696230074) (lf 1062964973599031378) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301641) (lf 119859854393390) (lf 1099005860212703268) (lf 31337759301641)) (node (lf 138001260109995) (lf 1134990677303164952) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 1044909887320743944) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 7453286321284087955464) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 13086818368) (lf 9002956961756329164850) (lf 846763051944411276)) (node (lf 127007486173319) (lf 1116978477548830748) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584194667) (lf 105014500835364) (lf 7584194667) (lf 7584194667)) (node (lf 3506487) (lf 936825693676011532) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 7674647252368028483596) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 7516782627) (lf 8707755016679445807160) (lf 1564827)) (node (lf 7181393995) (lf 123151745286190) (lf 7181393995) (lf 7181393995)) (node (lf 62129856946281) (lf 134148203995172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812045835) (lf 3449251) (lf 7231925398996240449556) (lf 1812045835)) (node (lf 1053944578863022218) (lf 12080119824) (lf 8560235114981610897478) (lf 1053944578863022218)) (node (lf 62128917192777) (lf 1135007169977516086) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 936856481008582724) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 981891931351760920) (lf 1062947375842476068) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 9150287705672744402968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794715) (lf 9150548944137946316878) (lf 794715) (lf 794715)) (node (lf 9445872513900345131196) (lf 8559919828922833928200) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6789122479188201341064) (lf 117660831875158) (lf 8707755006783841157158) (lf 6789122479188201341064)) (node (lf 16980091067) (lf 85769423536156) (lf 16980091067) (lf 16980091067)) (node (lf 1099008067021611204) (lf 891817738975625228) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 7453367386077380771848) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3162451) (lf 7748479264659274694668) (lf 1089541)) (node (lf 6510092321) (lf 1135024766928781398) (lf 7674728343549600366652) (lf 6510092321)) (node (lf 614413) (lf 837769598329110582) (lf 614413) (lf 614413)) (node (lf 8255332435) (lf 945860936517435434) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944059559947) (lf 10939293712) (lf 7748479269057321205780) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 102258876825616) (lf 8560235120479169036368) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 1135009369000771642) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710125199416) (lf 1062958376529264710) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537345173) (lf 89620667170844) (lf 1044938474622779428) (lf 10537345173)) (node (lf 1405189058732695606) (lf 1008905282778824728) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1843423) (lf 107764958093380) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 747672307484622856) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 878304194132918326) (lf 7674737340853250474026) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 9150404801462079504412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 1098983321835044876) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 9002920909869565952008) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 7674755338759085572108) (lf 13221666949)) (node (lf 1315106069256880132) (lf 98966247243792) (lf 8707809062073997606972) (lf 1315106069256880132)) (node (lf 100949364644900102929465358) (lf 119858847760448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675407239156768882) (lf 1098976173398417458) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5301985295) (lf 107214866432016) (lf 7674755343157132083220) (lf 5301985295)) (node (lf 133602945163411) (lf 119852807815184) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248672278) (lf 113257214492736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332411) (lf 1098989367538212938) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268893331) (lf 13087703086) (lf 945866977925742628) (lf 10268893331)) (node (lf 67624059232299) (lf 9297996766251510611992) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 860290892048072712) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 9002758780282980319240) (lf 8658034785) (lf 8658034785))) (node (node (lf 85835946946058649289785356) (lf 963872585778118714) (lf 7674728338052042227762) (lf 85835946946058649289785356)) (node (lf 125357547602052) (lf 1008892084880998428) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 909832138022010900) (lf 16040960235) (lf 16040960235)) (node (lf 3440943) (lf 7674512144379207122956) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 846758097832935444) (lf 13356032135)) (node (lf 15637880999) (lf 927827290380009488) (lf 7748569367438147846212) (lf 15637880999)) (node (lf 1712209) (lf 1008926175378800730) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513076) (lf 882808887433527356) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1812111379) (lf 878287699444989976) (lf 882796790993436708) (lf 1812111379)) (node (lf 846777897163571348) (lf 1117012562409111568) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794139) (lf 113257214492744) (lf 1794139) (lf 1794139)) (node (lf 8658067573) (lf 1062977068226936936) (lf 8658067573) (lf 8658067573))) (node (node (lf 10330320810210796666888) (lf 13087146030) (lf 6936777503711955402790) (lf 10330320810210796666888)) (node (lf 9224227824150620029082) (lf 8043744270026546003992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 1098983321566609416) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 9002812823478508863496) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 119859854393408) (lf 7231970454783723536440) (lf 270351)) (node (lf 1035945575395639430) (lf 102266661453870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 105015977410596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 1098955282677268492) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7231952416195958210572) (lf 1335429)) (node (lf 1564815) (lf 136352529055816) (lf 8707773031077955321912) (lf 1564815)) (node (lf 981897982089117834) (lf 119852807815214) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084153425) (lf 882810541465698342) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 2885902347) (lf 3187075) (lf 7231952420594004721684) (lf 2885902347)) (node (lf 15906349227) (lf 119858847760400) (lf 9003056051943247773766) (lf 15906349227)) (node (lf 15034097870) (lf 1135007169977581622) (lf 15034097870) (lf 15034097870)) (node (lf 66528440393833) (lf 1044942872669577284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182728842672787832836) (lf 107212585173016) (lf 891813885987192868) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 837753097467314200) (lf 135801968418983) (lf 135801968418983)) (node (lf 745501) (lf 1135024762163953750) (lf 745501) (lf 745501)) (node (lf 1153060609204256956) (lf 6272559592575707807752) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 3959660571) (lf 12080930928) (lf 9003074048749571244070) (lf 3959660571)) (node (lf 139100905971869) (lf 837768497206870044) (lf 139100905971869) (lf 139100905971869)) (node (lf 7986798631) (lf 1004413776973873164) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 8707745983091911983112) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 7305793435686459179020) (lf 4630585349)) (node (lf 123156108116120) (lf 1117012567442522202) (lf 9002893916859104002108) (lf 123156108116120)) (node (lf 5436383245) (lf 100067638640694) (lf 5436383245) (lf 5436383245)) (node (lf 16846332147) (lf 1098983323848310826) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140957189) (lf 89620398407696) (lf 7305793440084505690132) (lf 1140957189)) (node (lf 63225878437907) (lf 1116994970222805008) (lf 9003056057440805912656) (lf 63225878437907)) (node (lf 1728709) (lf 1135009369000837178) (lf 1728709) (lf 1728709)) (node (lf 16712114409) (lf 936859785985917002) (lf 16712114409) (lf 16712114409))) (node (node (lf 99516339626117) (lf 927848736091652124) (lf 909834881834975268) (lf 99516339626117)) (node (lf 101717107974297) (lf 6863008534118911098904) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 115461539487826) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 846751500763168776) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 107214598111286) (lf 8560226092389193351210) (lf 1286173)) (node (lf 1597507) (lf 837755300114546716) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 860278798225293332) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 9002947931467330224136) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 9002920912068589207564) (lf 4764803079)) (node (lf 56628540203047) (lf 927825091356721168) (lf 9003074060844199149628) (lf 56628540203047)) (node (lf 114912858300559) (lf 138550545711168) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028083) (lf 846777891391242296) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 113262784528400) (lf 9002920916466635718676) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 138546787188752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430036119) (lf 1008926169741606976) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 1044949469739343952) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 10939269166) (lf 945870276460675108) (lf 12282159251)) (node (lf 67623924949019) (lf 1008889885857677336) (lf 67623924949019) (lf 67623924949019)) (node (lf 1876131) (lf 891787499385962504) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 7453250292487068925960) (lf 8657838145) (lf 8657838145))) (node (node (lf 88521223348365) (lf 1008913531397734458) (lf 8560181060790966075442) (lf 88521223348365)) (node (lf 56630687883271) (lf 927827292662120476) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 945860935041040404) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 9002677717688710758412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852209159) (lf 3457393) (lf 936830091722522644) (lf 40133852209159)) (node (lf 1908873) (lf 1134992876326060048) (lf 8560235113882099269700) (lf 1908873)) (node (lf 5436465169) (lf 1117015864970772576) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 936852082962071612) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 107214464548888) (lf 1098969576328445988) (lf 3422773267)) (node (lf 1098981675520925844) (lf 136347495825424) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6107521051) (lf 117655261069384) (lf 6107521051) (lf 6107521051)) (node (lf 68727329366077) (lf 1099008064269221996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345582600) (lf 138551552344110) (lf 6936804525309719674918) (lf 10330428900450345582600)) (node (lf 35738222026781) (lf 9150566928849641881624) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 105012755988492) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 7674674271766769500168) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 7516741696) (lf 8707709980683172020280) (lf 778267)) (node (lf 57729796874311) (lf 123157382692910) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 108858027065380) (lf 1957999) (lf 1957999)) (node (lf 3277117) (lf 7231871351402665394188) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 7231889365801174908940) (lf 90117)) (node (lf 1319067) (lf 138546787147840) (lf 7748515317645549535288) (lf 1319067)) (node (lf 57729259970569) (lf 1116992771199516718) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 115461539381284) (lf 7449960527) (lf 7449960527))) (node (node (lf 9740205138888510980100) (lf 3195253) (lf 7231871355800711905300) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 117653515911184) (lf 9003074065242245660740) (lf 10994520702000933650442)) (node (lf 62127843434513) (lf 837769590544482358) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 1098981670956818492) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 89620398735384) (lf 1062942977795899428) (lf 10403094675)) (node (lf 31339772698647) (lf 6715317487938654404632) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410684874907) (lf 123152819290184) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 6789032397843495747592) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88520954912905) (lf 107214867431482) (lf 7748479278952925855782) (lf 88520954912905)) (node (lf 1423205656265465914) (lf 1134990677303492632) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6778560549) (lf 860285394758287372) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 7305757404690416893960) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597575) (lf 3162443) (lf 8560117989505461846028) (lf 1597575)) (node (lf 4362346525) (lf 113262784806990) (lf 9002947957855609290808) (lf 4362346525)) (node (lf 663627) (lf 119854284357678) (lf 663627) (lf 663627)) (node (lf 13577380161132188991568) (lf 1062940778773078054) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13624254603) (lf 3383707) (lf 8560117993903508357140) (lf 13624254603)) (node (lf 15906349197) (lf 100059853537296) (lf 9002947967751213940810) (lf 15906349197)) (node (lf 1835217) (lf 1116992771199991862) (lf 1835217) (lf 1835217)) (node (lf 66528306077753) (lf 1098986074036666436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321931657363) (lf 107212853067804) (lf 1062950674377408548) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 1116976278525034520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1024029) (lf 9298276025712291807322) (lf 1024029) (lf 1024029)) (node (lf 974959) (lf 7305577260705321746440) (lf 974959) (lf 974959))) (node (node (lf 85232590957988797898440714) (lf 136351522422851) (lf 7231970447087142141994) (lf 85232590957988797898440714)) (node (lf 516155) (lf 1008905283047260188) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 945832893937762316) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 8560181037701221892104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 8707745985290935238668) (lf 4630683653)) (node (lf 417827) (lf 1135030264486920288) (lf 7674755365147364638780) (lf 417827)) (node (lf 565261) (lf 963872586918969402) (lf 565261) (lf 565261)) (node (lf 16846315731) (lf 882810542271004722) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771370446980) (lf 13086605328) (lf 9002893894868871446548) (lf 85771370446980)) (node (lf 92487031319406406267060242) (lf 119852807749648) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443400341) (lf 113254932742208) (lf 16443400341) (lf 16443400341)) (node (lf 16712016057) (lf 945866978798223434) (lf 16712016057) (lf 16712016057))) (node (node (lf 1237015) (lf 89620667564060) (lf 909835981346619428) (lf 1237015)) (node (lf 16711622837) (lf 819738702581776408) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564843680) (lf 666607518017028104) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445859000902036996286) (lf 945830694041714696) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 100066497790006) (lf 9002839868166017318962) (lf 18143888187405)) (node (lf 1614019) (lf 1008892084880932892) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 860288693830090772) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260711) (lf 9003056017858387312648) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 8560235083095773691916) (lf 10134560903)) (node (lf 15503515783) (lf 1116976278524854288) (lf 8707755023276515573828) (lf 15503515783)) (node (lf 113813078204559) (lf 136351522422856) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028021) (lf 945857083193573432) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907356971112272592904) (lf 123158389325840) (lf 8560235087493820203028) (lf 82209907356971112272592904)) (node (lf 103915996995733) (lf 1135020364117164048) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950551) (lf 1135030259721961536) (lf 16711950551) (lf 16711950551)) (node (lf 16846250203) (lf 1098992666073096272) (lf 16846250203) (lf 16846250203))) (node (node (lf 7896026202252887867526) (lf 117658683621422) (lf 1062964968028782628) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 1008889885857742872) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 945860934235734024) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 6936777487219280986120) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 1135014320964337722) (lf 8560226096787239862322) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 1008892085954936860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 1062930883168428052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 882782497342259212) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 6936777489418304241676) (lf 155659)) (node (lf 1826977) (lf 119859854393416) (lf 7674737348549831868472) (lf 1826977)) (node (lf 1663051) (lf 4832362542) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 129755190755364) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268778629) (lf 3252619) (lf 7231889370199221420052) (lf 10268778629)) (node (lf 12550758539) (lf 138546786975760) (lf 8560226107782356140102) (lf 12550758539)) (node (lf 7584096337) (lf 1008906378532094006) (lf 7584096337) (lf 7584096337)) (node (lf 16577880279) (lf 909834883244310596) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 927848735823216664) (lf 891810587452260388) (lf 14161207443)) (node (lf 65424633258007) (lf 8043483061248158040088) (lf 65424633258007) (lf 65424633258007)) (node (lf 1126021967331868826) (lf 138546787516488) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224653501) (lf 7453115184498247565320) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101715631349897) (lf 13087703112) (lf 8707745999584586399782) (lf 101715631349897)) (node (lf 103916399665309) (lf 85766739181596) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443613413) (lf 882810539720867852) (lf 16443613413) (lf 16443613413)) (node (lf 3391763) (lf 8707709954294892953608) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1335443) (lf 3457359) (lf 7305757406889440149516) (lf 1335443)) (node (lf 6509830169) (lf 117658683834454) (lf 9003074058645175894072) (lf 6509830169)) (node (lf 7315480645) (lf 1135030259721961518) (lf 7315480645) (lf 7315480645)) (node (lf 7852679251) (lf 882798991828877354) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 3506559) (lf 7305757411287486660628) (lf 13624369291)) (node (lf 61026049810447) (lf 100063074762768) (lf 8707908148962381332554) (lf 61026049810447)) (node (lf 12470404365078690807826) (lf 1008908577555349562) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259515448) (lf 945864779774967878) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12147925139) (lf 878301993364799516) (lf 909830483788398628) (lf 12147925139)) (node (lf 66524279136281) (lf 98966247571480) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 1135043453861691504) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 8559955857719852957704) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 138550545711171) (lf 8560172049193664806954) (lf 14698127515)) (node (lf 1564855) (lf 6863008536317934354460) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1062954524816015372) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 7748542312855034740744) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3293533) (lf 8560181039900245147660) (lf 13221568645)) (node (lf 160531180961796) (lf 138551552344176) (lf 7748569363040101335100) (lf 160531180961796)) (node (lf 1695823) (lf 1135009372759359546) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 945860937054306354) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 100066497314832) (lf 8560181044298291658772) (lf 5301739535)) (node (lf 102816485367955) (lf 138546787123216) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443285653) (lf 136347495497792) (lf 16443285653) (lf 16443285653)) (node (lf 8389615723) (lf 1062960569982378058) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691175943) (lf 1134996726765027356) (lf 1062958370958917668) (lf 3691175943)) (node (lf 33539064487979) (lf 837753098406936600) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 860280996443275272) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 7231871349203642138632) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946329101) (lf 102265520652346) (lf 9002857882564526833714) (lf 1946329101)) (node (lf 1613893) (lf 927827290380369948) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 882786897200971796) (lf 7449960491) (lf 7449960491)) (node (lf 3244331) (lf 6936642381429482881036) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 9003056020057410568204) (lf 13355835527)) (node (lf 1368201) (lf 837755296490422288) (lf 8560199085085080240196) (lf 1368201)) (node (lf 8781650092566125297806) (lf 981902378591273046) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664461493) (lf 1062950674377728056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10035389081661512712200) (lf 136352529055760) (lf 9003074038853966594068) (lf 10035389081661512712200)) (node (lf 134702859493557) (lf 1117010363385823248) (lf 134702859493557) (lf 134702859493557)) (node (lf 2039961) (lf 963883575726948424) (lf 2039961) (lf 2039961)) (node (lf 2072701) (lf 1062964968028889170) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 123156241842222) (lf 1099008059235991588) (lf 18143619751945)) (node (lf 138001260109979) (lf 7896134288639582126104) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 1062954524547579912) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 7674647250169005228040) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413179532) (lf 117658683621440) (lf 8707908135768241799218) (lf 846764701413179532)) (node (lf 1035945575865442498) (lf 1134992876326748188) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389501035) (lf 105014769303588) (lf 8389501035) (lf 8389501035)) (node (lf 3211577) (lf 945832893064970252) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 8707664920497642422284) (lf 1106053)) (node (lf 1826971) (lf 10939662408) (lf 9002902921859335503928) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 7516717102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 860285396503117862) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885787659) (lf 3473785) (lf 8707664924895688933396) (lf 2885787659)) (node (lf 1548459) (lf 12080185360) (lf 8707809067571555745862) (lf 1548459)) (node (lf 53331750363153) (lf 1008906378532159542) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 945863686705791044) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 1008895936929988632) (lf 1098976173398310948) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9297861658262689251352) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402715) (lf 8265123247394833252438) (lf 8389402715) (lf 8389402715)) (node (lf 1153060609606975676) (lf 8707493781512778776584) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269787) (lf 119859855130714) (lf 9002902911963730853926) (lf 1269787)) (node (lf 139100906021021) (lf 1116978477548290076) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 891789698409218060) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 7674728314962298044424) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3195219) (lf 8560136003903971360780) (lf 872488965)) (node (lf 10805813401) (lf 1008926176385433690) (lf 7748515319844572790844) (lf 10805813401)) (node (lf 7315480589) (lf 100067638247478) (lf 7315480589) (lf 7315480589)) (node (lf 8255332403) (lf 1044940128319766570) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140957195) (lf 10939293760) (lf 8560136008302017871892) (lf 1140957195)) (node (lf 11142328850567594819598) (lf 102259413696528) (lf 8707809073069113884752) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 981886979388538938) (lf 14430134419) (lf 14430134419)) (node (lf 16712130793) (lf 1062958370959122502) (lf 16712130793) (lf 16712130793))) (node (node (lf 99516071190661) (lf 107212853215260) (lf 1062952873400696868) (lf 99516071190661)) (node (lf 1405189058262908952) (lf 98966247964696) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827035) (lf 108864469721158) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 765686706262540296) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 100066497396790) (lf 7748524317148222898218) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 837755297430192156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 1098955282677751820) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 7748569334452799012872) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882786900221427845) (lf 3440993) (lf 7748542315054057996300) (lf 882786900221427845)) (node (lf 1315106069256880132) (lf 819738698689216528) (lf 9002956967253887303740) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 123157382692928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675405039932162148) (lf 1098983324385181746) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13892706443) (lf 10939269136) (lf 7748542319452104507412) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 123151745351696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248573974) (lf 1117005965339246656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266875) (lf 945870276460675135) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893319) (lf 107214597963822) (lf 1044946171204288548) (lf 10268893319)) (node (lf 67624059232283) (lf 83567716073496) (lf 67624059232283) (lf 67624059232283)) (node (lf 1925349) (lf 882810539452432392) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 6936741458422261956616) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 981886984287633466) (lf 8560172053591711318066) (lf 86322065875085)) (node (lf 1630279) (lf 85769423749148) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 7748299120674179547148) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 882786895388770324) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 963856087935844368) (lf 8560226106682844512324) (lf 15637733513)) (node (lf 5436465225) (lf 1117012566435889242) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 891817742196850748) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 89620398587928) (lf 891803990382395428) (lf 3422724115)) (node (lf 1098981675520925874) (lf 123152819290128) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6107586635) (lf 1135020364117164104) (lf 6107586635) (lf 6107586635)) (node (lf 70926889558077) (lf 1062977062656868447) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330428900450345598996) (lf 136350381572142) (lf 7231925408891845099558) (lf 10330428900450345598996)) (node (lf 9224227824150619963546) (lf 963853890657894424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 1098953083654496264) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 6936804508817045258248) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 123156241842240) (lf 7305757431078695960632) (lf 778273)) (node (lf 44535120453701) (lf 12080119854) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484331) (lf 107764957872164) (lf 16980484331) (lf 16980484331)) (node (lf 3506491) (lf 6567788564747913576460) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 7305739392490930634764) (lf 1597573)) (node (lf 8191210140627507527822) (lf 138551552344136) (lf 9002920936257845018680) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 123151745351726) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 882796792805621798) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 3219847) (lf 7305739396888977145876) (lf 5033517067)) (node (lf 15906201741) (lf 123157382692880) (lf 9003074066341757288518) (lf 15906201741)) (node (lf 15034097870) (lf 927841586313281590) (lf 15034097870) (lf 15034097870)) (node (lf 66528440393785) (lf 1062957271447273535) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1243008891927830546) (lf 1116982327987077144) (lf 909828284765110308) (lf 1243008891927830546)) (node (lf 7010591510958326464662) (lf 83567179055128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389353501) (lf 9298276023513268551766) (lf 8389353501) (lf 8389353501)) (node (lf 1056887) (lf 6567707497755597504520) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 12080513091) (lf 9002812842170206535722) (lf 6107144219)) (node (lf 16980091037) (lf 98966516006940) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 936853735249412108) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 9002893888271801679880) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 7453367388276404027404) (lf 1409392645)) (node (lf 1335331) (lf 1135026965952036954) (lf 7453376421863937851452) (lf 1335331)) (node (lf 893009) (lf 1116992775226589238) (lf 893009) (lf 893009)) (node (lf 16443662547) (lf 1098971775352168490) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946296333) (lf 107212584452112) (lf 7453367392674450538516) (lf 1946296333)) (node (lf 11289668611578869858322) (lf 1135009369000722448) (lf 9003074071839315427408) (lf 11289668611578869858322)) (node (lf 2007251) (lf 9298167921729048674362) (lf 2007251) (lf 2007251)) (node (lf 136905641238713) (lf 936859779543466058) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 936856480001851428) (lf 10537312389)) (node (lf 136901614297269) (lf 819738699360550936) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450596896) (lf 860264503768612872) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023663) (lf 882780298319003656) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 963877534855512118) (lf 9003074050948594499626) (lf 15944730714125)) (node (lf 565315) (lf 9150422815860589019164) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 747678908379611156) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 8560235080896750436360) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 7748569336651822268428) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 963853888912556048) (lf 7453376426261984362564) (lf 10847144907794593103878)) (node (lf 131405666967751) (lf 113261777895496) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641320629) (lf 882810542673657912) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44531361898505) (lf 117658683621392) (lf 7748569341049868779540) (lf 44531361898505)) (node (lf 8929061901273685835922) (lf 963883575726948368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1117012562409111616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 1062963874087403600) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 13086752814) (lf 1044949469739221028) (lf 14429642899)) (node (lf 67623924883483) (lf 83570400428056) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925351) (lf 909832137216704520) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 7674611221371986198536) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638229) (lf 102265521045562) (lf 8707755013380910923826) (lf 103914654638229)) (node (lf 98531217821735768226848834) (lf 9298122869240100470812) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 945837291984273428) (lf 16040943787) (lf 16040943787)) (node (lf 3195187) (lf 765688905285795852) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 945837291111481364) (lf 13745036271621)) (node (lf 127555698213000) (lf 12079972368) (lf 8707809066472044118084) (lf 127555698213000)) (node (lf 62127843434569) (lf 1135030263480287328) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 945860937725395004) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 878301993096364056) (lf 828755793682972708) (lf 5570256915)) (node (lf 1499191) (lf 138546787516432) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1135024762163740744) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389566525) (lf 1099008059235991647) (lf 8389566525) (lf 8389566525))) (node (node (lf 84122774184073) (lf 100067639058486) (lf 7231952430489609371686) (lf 84122774184073)) (node (lf 68723839311931) (lf 9298140881439586730008) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 76972189581324) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 8560117987306438590472) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 13087146048) (lf 9002857885863061717048) (lf 188431)) (node (lf 44535120453641) (lf 12080513070) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211051) (lf 111063492804644) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 7674593209172499939340) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 7305676342096147333132) (lf 155653)) (node (lf 1319063) (lf 138551552344128) (lf 8560172056890246201400) (lf 1319063)) (node (lf 57729796874249) (lf 1135007169977434158) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 115455096930340) (lf 7449960495) (lf 7449960495))) (node (node (lf 9740205143286557491204) (lf 3277173) (lf 8707610881700160389140) (lf 9740205143286557491204)) (node (lf 10994736881380318601250) (lf 119852807602192) (lf 7674755370644922777670) (lf 10994736881380318601250)) (node (lf 6510223433) (lf 9150422830154240180278) (lf 6510223433) (lf 6510223433)) (node (lf 16712130803) (lf 891820491177246788) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 83567380529176) (lf 1098971775351734308) (lf 12013707411)) (node (lf 65424767508519) (lf 6862891440528599253016) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407790235) (lf 1117015860944044104) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180221) (lf 6936606350433440595976) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10805780629) (lf 12080930880) (lf 7453367402570055188518) (lf 10805780629)) (node (lf 1423205656064114716) (lf 9298275989428408090648) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15906709733) (lf 860288693293219852) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 7453331357280361742344) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8707691942095406694412) (lf 1204363)) (node (lf 6509830173) (lf 1135020368882270286) (lf 8707809059874974351416) (lf 6509830173)) (node (lf 7315529803) (lf 1117012562409111598) (lf 7315529803) (lf 7315529803)) (node (lf 1990771) (lf 1098983323579875366) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 3408255) (lf 8707691946493453205524) (lf 11476787339)) (node (lf 129754989936780) (lf 100060390408208) (lf 8560235117180634153034) (lf 129754989936780)) (node (lf 63228026216531) (lf 9298276005921082507318) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621024313) (lf 1098986069003329604) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 99516071190675) (lf 98966986522652) (lf 1098979471933243428) (lf 99516071190675)) (node (lf 1515577) (lf 1134990677302951960) (lf 1515577) (lf 1515577)) (node (lf 1567320846489042972) (lf 1117015860944175200) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 974943) (lf 7453151213295266594824) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 136352529547384) (lf 7305793452179133595690) (lf 10537361555)) (node (lf 516151) (lf 98966516400156) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1044940126306500620) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 8707754990291166740488) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 9002893890470824935436) (lf 4630814725)) (node (lf 1368227) (lf 136350381572208) (lf 7748542341442337062972) (lf 1368227)) (node (lf 7315431437) (lf 1008908583192756282) (lf 7315431437) (lf 7315431437)) (node (lf 16846315699) (lf 891817741525762098) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 12080930832) (lf 7453376399873705295892) (lf 1171471)) (node (lf 102816619602099) (lf 123151745286160) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007237) (lf 119852807815232) (lf 2007237) (lf 2007237)) (node (lf 9445854497302812360888) (lf 1044946177043005514) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691192343) (lf 107212853608476) (lf 936857579513495588) (lf 3691192343)) (node (lf 16711622809) (lf 9150404799263056248856) (lf 16711622809) (lf 16711622809)) (node (lf 876645) (lf 105012487553032) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 1044909887320260616) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477269) (lf 107214598438966) (lf 7231970451485188653106) (lf 33537319477269)) (node (lf 1630403) (lf 85769423683612) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 860290892853379092) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 9003074032256896827400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 8707809035685718540300) (lf 11208302727)) (node (lf 127005875298439) (lf 1134990677302771728) (lf 9002902928456405270596) (lf 127005875298439)) (node (lf 131405532717199) (lf 138550545711176) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205941) (lf 1044940129259290680) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10035389073414974177288) (lf 10939662352) (lf 8707809040083765051412) (lf 10035389073414974177288)) (node (lf 134702859460787) (lf 981902372551442448) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101255833) (lf 136347495825472) (lf 15101255833) (lf 15101255833)) (node (lf 16846250171) (lf 1044950575089516626) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 117660831105070) (lf 1098993765584617508) (lf 1253401)) (node (lf 138001394393259) (lf 83570400493592) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 945830694914506760) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 7231925392399170682888) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228692) (lf 10939334720) (lf 8707800049377184710706) (lf 846764701413228692)) (node (lf 127008023109831) (lf 9150593952646429409308) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1098983322371915796) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 891789696731217932) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7231925394598193938444) (lf 548875)) (node (lf 1269911) (lf 123156241842248) (lf 7748524324844804292664) (lf 1269911)) (node (lf 6107553867) (lf 117653516058670) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 129749620613156) (lf 16040911055) (lf 16040911055))) (node (node (lf 83572078723204) (lf 3375481) (lf 8707628896098669903892) (lf 83572078723204)) (node (lf 15772115115) (lf 100067638165520) (lf 8707800060372300988486) (lf 15772115115)) (node (lf 6510223377) (lf 100063074844726) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 936856480001851455) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 963859940656201752) (lf 936846584397053988) (lf 12013756563)) (node (lf 65424633159703) (lf 8264843990133075312664) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331803290) (lf 1135043453861691464) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139104664527037) (lf 7674476113383164837896) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805780617) (lf 113262785364046) (lf 9002893904764476096550) (lf 10805780617)) (node (lf 139100906021045) (lf 963856087935991836) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676933) (lf 882782499154460684) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 9002857859474782650376) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3490127) (lf 7453331359479384997900) (lf 1597587)) (node (lf 4362346513) (lf 117660831318102) (lf 7305793462074738245692) (lf 4362346513)) (node (lf 5033730061) (lf 138546787516462) (lf 5033730061) (lf 5033730061)) (node (lf 7852679219) (lf 891817740988891178) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3539327) (lf 7453331363877431509012) (lf 13624500363)) (node (lf 61026049777679) (lf 1116992771199516688) (lf 9003056054142271029322) (lf 61026049777679)) (node (lf 12470512451469747699730) (lf 102262098100282) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872496543863466164280) (lf 1044943978019749958) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321931657349) (lf 837759151358033948) (lf 936852081955274788) (lf 86321931657349)) (node (lf 66524816023577) (lf 98966247637016) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 105014769737770) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 8707529810309797806088) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 138551552802940) (lf 8707746001783609655338) (lf 12550627475)) (node (lf 70922862567481) (lf 819740898383806492) (lf 70922862567481) (lf 70922862567481)) (node (lf 15503777959) (lf 1062926485121916940) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 8560199052099731406856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3342685) (lf 8707754992490189996044) (lf 10000375941)) (node (lf 160535408844834) (lf 1135043458626453624) (lf 8560226102284798001212) (lf 160535408844834)) (node (lf 44535523139655) (lf 12080185408) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867123) (lf 1044940128856637490) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239499) (lf 107214597963792) (lf 8707754996888236507156) (lf 3154239499)) (node (lf 133603213615283) (lf 113254932742160) (lf 133603213615283) (lf 133603213615283)) (node (lf 134154513055892) (lf 138546787188800) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615707) (lf 1062972121162809418) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659591) (lf 1135014318951071772) (lf 1098987168514752548) (lf 5838659591)) (node (lf 67624059232307) (lf 837753101091291160) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 860285394489851912) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 7748380183268449107976) (lf 8658067521) (lf 8658067521))) (node (node (lf 4093878293) (lf 102265520717882) (lf 7305793456577180106802) (lf 4093878293)) (node (lf 11953940559313576148996) (lf 963856087936204828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255266859) (lf 891817739512496148) (lf 8255266859) (lf 8255266859)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 9003074034455920082956) (lf 11208417415)) (node (lf 1908903) (lf 85766202163216) (lf 8707773037675025088580) (lf 1908903)) (node (lf 8781650092566125265038) (lf 117659824685142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549813) (lf 1098983324787834936) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 138549404860432) (lf 828753594659684388) (lf 1204243)) (node (lf 134702591025301) (lf 1135024762163740688) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950489) (lf 981897974504865864) (lf 16711950489) (lf 16711950489)) (node (lf 68727732084797) (lf 1098993770618060882) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759285257) (lf 123158389325870) (lf 7231889380094826070054) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 927825093638864920) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 1062924286098661384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 8560090965708674318344) (lf 3260675) (lf 3260675))) (node (node (lf 270363) (lf 117660831105088) (lf 9003056040948131495986) (lf 270363)) (node (lf 963883583311200390) (lf 9298275991627431346204) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584194661) (lf 105015306240036) (lf 7584194661) (lf 7584194661)) (node (lf 3277113) (lf 1044912086343516172) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 9002812825677532119052) (lf 1138821)) (node (lf 1237135) (lf 7516782659) (lf 7674755362948341383224) (lf 1237135)) (node (lf 129207314800843) (lf 136347495432238) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 860290894061338662) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033271307) (lf 3506553) (lf 9002812830075578630164) (lf 5033271307)) (node (lf 1400973) (lf 113261777895440) (lf 9002956972751445442630) (lf 1400973)) (node (lf 62127843385361) (lf 100063074910262) (lf 62127843385361) (lf 62127843385361)) (node (lf 9150697582724241866934) (lf 945863680263340100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 846777889042399268) (lf 1220629)) (node (lf 135802102669491) (lf 98966247424024) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510305309) (lf 981902374027870294) (lf 6510305309) (lf 6510305309)) (node (lf 1153060609606910140) (lf 9002641686692668473352) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1946378259) (lf 123157383241824) (lf 7674755353052736733222) (lf 1946378259)) (node (lf 12685058205) (lf 1134992876326207516) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 909832137485139980) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 7748515291257270468616) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 8707709956493916209164) (lf 1409359877)) (node (lf 15100813469) (lf 119857707090010) (lf 8560172059089269456956) (lf 15100813469)) (node (lf 663621) (lf 100067638313014) (lf 663621) (lf 663621)) (node (lf 7718199347) (lf 1062954526829281322) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946263563) (lf 123156241842243) (lf 8707709960891962720276) (lf 1946263563)) (node (lf 1466419) (lf 963872580610506768) (lf 9002956978249003581520) (lf 1466419)) (node (lf 14698569875) (lf 1008908577555415098) (lf 14698569875) (lf 14698569875)) (node (lf 141303956283625) (lf 1098987173548294214) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268876933) (lf 89620667236380) (lf 1098981670956531748) (lf 10268876933)) (node (lf 1405189058732695576) (lf 1116991673835913240) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1827031) (lf 111063492976714) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 801715503818375176) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 107214598045750) (lf 8560181056392919564330) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 7896044218846057807900) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129454243913) (lf 105013292859412) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227941) (lf 8560226073697495678984) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3473761) (lf 8560199054298754662412) (lf 1105927)) (node (lf 1368103) (lf 83567178874896) (lf 8707908141265799938108) (lf 1368103)) (node (lf 114912858300615) (lf 12080513088) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407238955417700) (lf 1098976173398679602) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13892706439) (lf 13086752784) (lf 8560199058696801173524) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 7516782608) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14430134471) (lf 981902372551442496) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 945870277333106768) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282175639) (lf 102265520603182) (lf 1062960569982205988) (lf 12282175639)) (node (lf 32439015923739) (lf 927825091357048856) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 882780300131205128) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 7231889363602151653384) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386186389) (lf 981891933633462330) (lf 8707746006181656166450) (lf 103914386186389)) (node (lf 47834058006599) (lf 1116978477548503068) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 936853735786283028) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 8559955859918876213260) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3375473) (lf 891794094777729044) (lf 1122313)) (node (lf 1515657) (lf 85769423388688) (lf 8707800059272789360708) (lf 1515657)) (node (lf 6510223439) (lf 1135026964945403994) (lf 6510223439) (lf 6510223439)) (node (lf 8121147507) (lf 909830485197799484) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570207763) (lf 107212584632344) (lf 936839987327189028) (lf 5570207763)) (node (lf 1098979476296319124) (lf 1117015860944044048) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8255135827) (lf 981902372551442504) (lf 8255135827) (lf 8255135827)) (node (lf 8658067517) (lf 1099005865245966440) (lf 8658067517) (lf 8658067517))) (node (node (lf 10330428896601853558792) (lf 136352529055790) (lf 8707664934791293583398) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 8265123213309972791320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 860268902083624972) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 7231952413996934955016) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 123158389325888) (lf 7674692312553558081592) (lf 221207)) (node (lf 57729259987013) (lf 12080185390) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484325) (lf 107758515421220) (lf 16980484325) (lf 16980484325)) (node (lf 3178813) (lf 6789149493632830849036) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 7453313345080875483148) (lf 1138823)) (node (lf 1318945) (lf 963883583041880142) (lf 7748569360841078079544) (lf 1318945)) (node (lf 1053962173196812426) (lf 7516782638) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577312605488510992464) (lf 945860936248999974) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9597722763) (lf 3416479) (lf 7453313349478921994260) (lf 9597722763)) (node (lf 1548429) (lf 12080513040) (lf 7748569370736682729546) (lf 1548429)) (node (lf 1712334) (lf 9150512902146787754038) (lf 1712334) (lf 1712334)) (node (lf 66528440295481) (lf 1062957277017636932) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1243006692703223812) (lf 1116999920173121560) (lf 936849882931986468) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 83567715926040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1024097) (lf 1008926170815397978) (lf 1024097) (lf 1024097)) (node (lf 1056879) (lf 6789068426640514777096) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 13087703152) (lf 7231952432688632627242) (lf 3959644179)) (node (lf 1135011022429913244) (lf 98966516072476) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040927463) (lf 936825694683004940) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 7453376393276635529224) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 7674728317161321299980) (lf 2483134469)) (node (lf 303139) (lf 123156241973344) (lf 7674737350748855124028) (lf 303139)) (node (lf 663565) (lf 1135007173736103990) (lf 663565) (lf 663565)) (node (lf 16443662515) (lf 860288695843356722) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 89620666875920) (lf 7674728321559367811092) (lf 9887580933094851559428)) (node (lf 11289920815357227327522) (lf 4832362512) (lf 8707908153360427843666) (lf 11289920815357227327522)) (node (lf 1728661) (lf 1116994970223247418) (lf 1728661) (lf 1728661)) (node (lf 16712114361) (lf 1004417079669555274) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147990677) (lf 981891931620196380) (lf 1044942872669356068) (lf 12147990677)) (node (lf 12416639129) (lf 819738699897421848) (lf 12416639129) (lf 12416639129)) (node (lf 17248821457) (lf 630578720997998600) (lf 17248821457) (lf 17248821457)) (node (lf 2023615) (lf 891787497707962376) (lf 2023615) (lf 2023615))) (node (node (lf 33537051025429) (lf 981891933365026870) (lf 6936804531906789441586) (lf 33537051025429)) (node (lf 581699) (lf 85766739329052) (lf 581699) (lf 581699)) (node (lf 13282196222757368004680) (lf 860280997248581652) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162407) (lf 8707809033486695284744) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 8560226075896518934540) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 981868287690473488) (lf 7674737355146901635140) (lf 10847144912192639614982)) (node (lf 114912858267791) (lf 119858847760456) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549875) (lf 882806688410271800) (lf 16980549875) (lf 16980549875))) (node (node (lf 18143082815497) (lf 117660831105040) (lf 8560226080294565445652) (lf 18143082815497)) (node (lf 103916265447603) (lf 1008919572671741968) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843415) (lf 1135026961187029056) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 1062963868517261392) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 10939334702) (lf 1062963868517138468) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1116976278525181976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 909801897895477256) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 8560054936911655288840) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914654638221) (lf 107214866874426) (lf 9002902918560800620594) (lf 103914654638221)) (node (lf 98530627489893313900199942) (lf 8265123215508996046876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 1044940126843371540) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 801717702841630732) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133852209157) (lf 3506545) (lf 1044916484390027284) (lf 40133852209157)) (node (lf 1400875) (lf 100059182383120) (lf 9002956971651933814852) (lf 1400875)) (node (lf 44535523123217) (lf 136351522422896) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986896983) (lf 1044940129527726140) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570453523) (lf 837759151089598488) (lf 846770192460890148) (lf 5570453523)) (node (lf 31339772796967) (lf 1135043453861691408) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694811) (lf 1008926169741606984) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389500989) (lf 5460866824533992112136) (lf 8389500989) (lf 8389500989))) (node (node (lf 10268893333) (lf 100067638272054) (lf 9002839861568947552294) (lf 10268893333)) (node (lf 68723570860061) (lf 1008889886931681304) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 860278797688422412) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 8707691939896383438856) (lf 3244301) (lf 3244301))) (node (node (lf 778263) (lf 136350381572160) (lf 7305793459875714990136) (lf 778263)) (node (lf 57729259986953) (lf 136351522422830) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 111057050353700) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 7748380185467472363532) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 8707628891700623392780) (lf 90119)) (node (lf 1319055) (lf 113262784528456) (lf 8707746009480191049784) (lf 1319055)) (node (lf 12101532530700077023240) (lf 102262098051118) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927727) (lf 127556167467044) (lf 7449927727) (lf 7449927727))) (node (node (lf 9740205143287027277828) (lf 3309941) (lf 9002758786880050085908) (lf 9740205143287027277828)) (node (lf 10994736874783047434250) (lf 123151745138704) (lf 8560199086184591867974) (lf 10994736874783047434250)) (node (lf 7583965257) (lf 100060390490166) (lf 7583965257) (lf 7583965257)) (node (lf 16712130791) (lf 891820484734795844) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 107212584779800) (lf 846774590507466788) (lf 14161191059)) (node (lf 30239992635415) (lf 702645109048705048) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 1135030259721961544) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719085) (lf 7231754255613330292744) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268876937) (lf 12080144448) (lf 7674728331454972461094) (lf 10268876937)) (node (lf 1423205656265465884) (lf 98966515859484) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16443580645) (lf 860290892316508172) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 7674692286165279014920) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3375437) (lf 9002839847275296391180) (lf 1335435)) (node (lf 2214797329) (lf 981902379597906006) (lf 8707908139066776682552) (lf 2214797329)) (node (lf 5436432397) (lf 123152819290158) (lf 5436432397) (lf 5436432397)) (node (lf 7986913395) (lf 1098969576328912934) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 3441023) (lf 9002839851673342902292) (lf 13624270987)) (node (lf 25841409253391) (lf 927841584031383568) (lf 8707809069770579001418) (lf 25841409253391)) (node (lf 63227757748243) (lf 102259413745722) (lf 63227757748243) (lf 63227757748243)) (node (lf 13872528070710259515496) (lf 909835989198389318) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 99516339626131) (lf 107214464581660) (lf 882808885621522468) (lf 99516339626131)) (node (lf 35737953558553) (lf 819754098428919832) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 1135030259722092640) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 7674512142180183867400) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 138550545711139) (lf 7453367404769078444074) (lf 10537361547)) (node (lf 516143) (lf 1116991674104348700) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1044912086343999500) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 9002902895471056437256) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3178845) (lf 7674737324360576057356) (lf 9463472261)) (node (lf 1400995) (lf 136352529055856) (lf 8707773033276978577468) (lf 1400995)) (node (lf 892941) (lf 102266661896250) (lf 892941) (lf 892941)) (node (lf 16309182643) (lf 909832140035276850) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 12080144400) (lf 7674737328758622568468) (lf 1140973579)) (node (lf 100617462112403) (lf 7516717072) (lf 100617462112403) (lf 100617462112403)) (node (lf 1613973) (lf 123151745351744) (lf 1613973) (lf 1613973)) (node (lf 2056315) (lf 1044946171204460618) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1116982328255512604) (lf 945864778902454308) (lf 5838675991)) (node (lf 1116994424628740248) (lf 9297978751853001097240) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942181) (lf 74773166325768) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 1062924286098178056) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537319477261) (lf 1116999922186387510) (lf 8560136024794692288562) (lf 33537319477261)) (node (lf 1663171) (lf 1116978477548437532) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 882786895388991508) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 666609713080860684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 9002956940865608237068) (lf 13355786375)) (node (lf 1035927981061849222) (lf 85764994203664) (lf 7674755369545411149892) (lf 1035927981061849222)) (node (lf 8781650092566125297862) (lf 113261778174030) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114357) (lf 1044936275599810616) (lf 16712114357) (lf 16712114357))) (node (node (lf 10035389081661512728588) (lf 13087146000) (lf 8707908119275567382548) (lf 10035389081661512728588)) (node (lf 134702322573461) (lf 1008923970718318608) (lf 134702322573461) (lf 134702322573461)) (node (lf 2040033) (lf 138546787516480) (lf 2040033) (lf 2040033)) (node (lf 16846119099) (lf 1044950569250971730) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759301653) (lf 119857706909742) (lf 1062977062656868388) (lf 31337759301653)) (node (lf 102816351084699) (lf 1116976278525247512) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1044940126038065160) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 7305712368694143107080) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228684) (lf 4832387136) (lf 9002947954557074407474) (lf 846764701413228684)) (node (lf 118211393151111) (lf 9298167905236374257692) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 1098959680724262932) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 909804095509135372) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 7305712370893166362636) (lf 548883)) (node (lf 1269903) (lf 123158389325896) (lf 8560181064089500958776) (lf 1269903)) (node (lf 7181295691) (lf 119852807749678) (lf 7181295691) (lf 7181295691)) (node (lf 131407344877774) (lf 134153237332004) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1138699) (lf 3424633) (lf 9002776801278559600660) (lf 1138699)) (node (lf 15771984011) (lf 102266661453840) (lf 9002947965552190685254) (lf 15771984011)) (node (lf 7583965201) (lf 1116992771199598646) (lf 7583965201) (lf 7583965201)) (node (lf 16577781975) (lf 936856487451033668) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 963877532842246168) (lf 1044932977064558628) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 702645112269930520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 8265105228598277226574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 7748263089678137262088) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12416393353) (lf 117659825102934) (lf 7748524314949199642662) (lf 12416393353)) (node (lf 12685107357) (lf 1008892084880785436) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 1004410478438940684) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 7674692288364302270476) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 1117010368419266646) (lf 7453367414664683094076) (lf 6509830161)) (node (lf 893003) (lf 1135043453861691438) (lf 893003) (lf 893003)) (node (lf 7986896947) (lf 909832139498405930) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 13086515216) (lf 7674692292762348781588) (lf 1155085)) (node (lf 11142112669538808283150) (lf 1135007169977434128) (lf 9003074068540780544074) (lf 11142112669538808283150)) (node (lf 12470512453668770955282) (lf 1116994970222854202) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259417144) (lf 1044943972181205062) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339658901) (lf 878304192388087836) (lf 945859281344233508) (lf 99516339658901)) (node (lf 1405158271937331224) (lf 981883685014552600) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778319) (lf 105015306608690) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 9002677715489687502856) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 837769597188259894) (lf 9002893906963499352106) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 819740898920677404) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1062972117002059788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 8707773004689676255240) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 9002902897670079692812) (lf 13221601413)) (node (lf 1315106069256880132) (lf 702645106632753168) (lf 9002947960054632546364) (lf 1315106069256880132)) (node (lf 61028331806791) (lf 117659824472128) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724936103172250681444) (lf 1062954527366152242) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239495) (lf 102265520603152) (lf 9002902902068126203924) (lf 3154239495)) (node (lf 102816619585683) (lf 117653516124176) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 963883575726948416) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 1098989372571549770) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 12080930862) (lf 936859778536783908) (lf 5838921751)) (node (lf 33539064422427) (lf 9150422813661565763608) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 860288693024784392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 8707610875103090622472) (lf 8658034801) (lf 8658034801))) (node (node (lf 4093878285) (lf 107214866546746) (lf 7453367409167124955186) (lf 4093878285)) (node (lf 15369543813) (lf 981870486714122268) (lf 15369543813) (lf 15369543813)) (node (lf 7181262891) (lf 891794096455729172) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 7453151215494289850380) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 828743699055018004) (lf 13355901063)) (node (lf 12416508041) (lf 85766739034128) (lf 9002920942854914785348) (lf 12416508041)) (node (lf 8781650092016033906830) (lf 1135024765922148438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 882810542942093372) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 138551552344080) (lf 846767993437601828) (lf 1543675923)) (node (lf 134702859460757) (lf 1008926169741606928) (lf 134702859460757) (lf 134702859460757)) (node (lf 136354475983000) (lf 1008919572671742024) (lf 136354475983000) (lf 136354475983000)) (node (lf 68727732019261) (lf 1098993765584724050) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31338296188937) (lf 10939662382) (lf 7305676356389798494246) (lf 31338296188937)) (node (lf 9224227824150620029098) (lf 9150512885654113337368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1098953083654234120) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 8707664918298619166728) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 119857706909760) (lf 9003074055346641010738) (lf 270359)) (node (lf 1035941177349128326) (lf 100067638165550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389533805) (lf 105015708942372) (lf 8389533805) (lf 8389533805)) (node (lf 3359035) (lf 1062926485121433612) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 6936804511016068513804) (lf 1204357)) (node (lf 1564823) (lf 13087146056) (lf 7748542339243313807416) (lf 1564823)) (node (lf 1053962173398212802) (lf 138546787123246) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722695761) (lf 846767995786592294) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885804043) (lf 3539321) (lf 6936804515414115024916) (lf 2885804043)) (node (lf 1941675) (lf 117659824472080) (lf 8707908146763358076998) (lf 1941675)) (node (lf 62128917192721) (lf 1116992771199664182) (lf 62128917192721) (lf 62128917192721)) (node (lf 2039929) (lf 1044942878508122180) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 89620399128600) (lf 882806686598234148) (lf 15944596496389)) (node (lf 100617327796375) (lf 819738698689396760) (lf 100617327796375) (lf 100617327796375)) (node (lf 1024091) (lf 9150566962934502342742) (lf 1024091) (lf 1024091)) (node (lf 1139548161054703804) (lf 666607514057605128) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1946378251) (lf 123158390014048) (lf 8707809049979369701414) (lf 1946378251)) (node (lf 16980091061) (lf 819754098697355292) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 909804096918732812) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 8560172030501967134728) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 9002857861673805905932) (lf 2483101701)) (node (lf 15100813465) (lf 119859854573658) (lf 8707746011679214305340) (lf 15100813465)) (node (lf 7315529797) (lf 1008906384169500726) (lf 7315529797) (lf 7315529797)) (node (lf 16577896691) (lf 1062942977796333610) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 10939662403) (lf 9002857866071852417044) (lf 15944059559941)) (node (lf 32439284424723) (lf 102262098051088) (lf 8707908152260916215888) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 102262098165818) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 1098987168514957382) (lf 17249018101) (lf 17249018101))) (node (node (lf 12147957909) (lf 107212853280796) (lf 891820483057057828) (lf 12147957909)) (node (lf 12416639157) (lf 1135006072345427992) (lf 12416639157) (lf 12416639157)) (node (lf 1827023) (lf 114362027860048) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 828737101985251336) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 100066497462326) (lf 9002902914162754109482) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 8264979100320919928860) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642313) (lf 81370236092436) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 8707800026287440527368) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 8707773006888699510796) (lf 2617319431)) (node (lf 30239724199943) (lf 83567715745808) (lf 9003056046445689634876) (lf 30239724199943)) (node (lf 131405666967755) (lf 136351522422848) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675407239156768868) (lf 860290895269298232) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 113259295359110) (lf 13086818320) (lf 8707773011286746021908) (lf 113259295359110)) (node (lf 8929043885775664726162) (lf 136347495497744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650887) (lf 117655261069376) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 1044949475577888848) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429659287) (lf 107214866432046) (lf 1098989367538040868) (lf 14429659287)) (node (lf 67623924949035) (lf 963853888912883736) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 891817738707189768) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 7305676339897124077576) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186381) (lf 1008908582051905594) (lf 9002893911361545863218) (lf 103914386186381)) (node (lf 56630687899719) (lf 1134992876326420508) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726059) (lf 936830092729516052) (lf 15906726059) (lf 15906726059)) (node (lf 3522863) (lf 8707529812508821061644) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 909808493555646484) (lf 13745036271623)) (node (lf 1908921) (lf 1116978477548142608) (lf 9002947964452679057476) (lf 1908921)) (node (lf 7583965263) (lf 123157382824032) (lf 7583965263) (lf 7583965263)) (node (lf 8121147495) (lf 936853738470637628) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422740499) (lf 98966986489880) (lf 1062940778772611108) (lf 3422740499)) (node (lf 1098981675319574676) (lf 1135030259721961488) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8255135819) (lf 1008923970718318664) (lf 8255135819) (lf 8255135819)) (node (lf 8389566573) (lf 1099005860212703327) (lf 8389566573) (lf 8389566573))) (node (node (lf 10330428900450345598984) (lf 138549404860462) (lf 9002812839971183280166) (lf 10330428900450345598984)) (node (lf 1548349) (lf 981868289167409176) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 666609717040283660) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 7305739390291907379208) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 10939662400) (lf 8560136028093227171896) (lf 221199)) (node (lf 40136939708425) (lf 117659824472110) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371817700) (lf 108864469516324) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244349) (lf 6936723446222775697420) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 7674674273965792755724) (lf 1204359)) (node (lf 2214830105) (lf 981897981551394894) (lf 8560226100085774745656) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 136347495497774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 1044926379995160614) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10403029131) (lf 3539325) (lf 7674674278363839266836) (lf 10403029131)) (node (lf 1941693) (lf 136351522422800) (lf 8560226109981379395658) (lf 1941693)) (node (lf 15034097870) (lf 1008906379606097974) (lf 15034097870) (lf 15034097870)) (node (lf 70926621122665) (lf 1062957271447494724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1243008891726479364) (lf 1135014318682636312) (lf 945857082320945188) (lf 1243008891726479364)) (node (lf 9076653869361651925142) (lf 981868287690653720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794653) (lf 9150593986731289870426) (lf 794653) (lf 794653)) (node (lf 1056863) (lf 6936642379230459625480) (lf 1056863) (lf 1056863))) (node (node (lf 3959644171) (lf 136351522422819) (lf 7674674290458467172394) (lf 3959644171)) (node (lf 1564735) (lf 963869286773473308) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1004417075508805644) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 7674737322161552801800) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 7748515293456293724172) (lf 4630618117)) (node (lf 319523) (lf 123158389456992) (lf 8560181066288524214332) (lf 319523)) (node (lf 7315529741) (lf 102266661503034) (lf 7315529741) (lf 7315529741)) (node (lf 16577880275) (lf 860290894866645042) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 107212852920336) (lf 8560172037099036901396) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 113254932676624) (lf 9003074072938827055186) (lf 11289920813158002606098)) (node (lf 16443400389) (lf 1135009369001164858) (lf 16443400389) (lf 16443400389)) (node (lf 17249018089) (lf 945866977925742655) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147925125) (lf 1008895937198424092) (lf 1062957271447273508) (lf 12147925125)) (node (lf 16711622839) (lf 7600878297068635340824) (lf 16711622839) (lf 16711622839)) (node (lf 15101206689) (lf 666607515869544456) (lf 15101206689) (lf 15101206689)) (node (lf 1958111) (lf 909801896485879816) (lf 1958111) (lf 1958111))) (node (node (lf 1946378261) (lf 1008906383028650038) (lf 7231952437086679138354) (lf 1946378261)) (node (lf 614467) (lf 963856087936139292) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 860285395295158292) (lf 16712016103) (lf 16712016103)) (node (lf 3211559) (lf 9002956938666584981512) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 8707800028486463782924) (lf 4765048839)) (node (lf 12282290311) (lf 1008889885857349648) (lf 7748524331441874059332) (lf 12282290311)) (node (lf 131405666967695) (lf 123157382692936) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664576181) (lf 891817741928415288) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44531361882121) (lf 119859854393360) (lf 8707800032884510294036) (lf 44531361882121)) (node (lf 101716973740181) (lf 113257214492688) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040023) (lf 123152819290176) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 1062972121565462608) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 13086818350) (lf 1098992666072973348) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 1134990677303099416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 936853734980976648) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 8707628889501600137224) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386137229) (lf 1116994973108994106) (lf 9002920932959310135346) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 9150566931048665137180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 1044916484390510612) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 828739301008506892) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 1062930883167944724) (lf 40133852274697)) (node (lf 32438747488267) (lf 4295344144) (lf 8707908145663846449220) (lf 32438747488267)) (node (lf 62128917192783) (lf 138550545711216) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896951) (lf 1062952873400983612) (lf 7986896951) (lf 7986896951))) (node (node (lf 82814444134824463330082835) (lf 878304192119652376) (lf 882798990016725028) (lf 82814444134824463330082835)) (node (lf 31339772796951) (lf 702645107840745496) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072629275) (lf 119854284357704) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 630578717038575624) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101715094462601) (lf 102266662314042) (lf 7231970444888118886438) (lf 101715094462601)) (node (lf 68723839311901) (lf 9150593950447406153752) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 860280996711710732) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 9002839845076273135624) (lf 3293453) (lf 3293453))) (node (node (lf 778255) (lf 136352529055808) (lf 7453367412465659838520) (lf 778255)) (node (lf 57729796874309) (lf 138550545711150) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211023) (lf 114362027737124) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 8707610877302113878028) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2196456872890c72294394485f91561ca242ec8a70e511ebe45087288a9f217c2a747ad90ba153a3d5c8650a9d1ea6431854e84031eb410047a58f5608023d0c7af04011e2e3d482008ee31e9410041a38f42068a07fc78b01fd00463b880108edb1db4008476b8ed600423b3c76700211d8e3b1801084a708f42bc825286bb0e8c1ae435f87460d7a268c52d09a1134e29684d288a714bc22944af878212ba9cec53327394e5e1d49396a5f714cc97d5383848e4e0a9bdc3a926f54cd63ac9334a6d3173c9b4534d878e4d329a7c3c7269d4d4e3239352a67b0f1c99e53b78afa4c6a987c249261d4cce1d19332a6870f1c9a143d187860f429dac04f25cd1c661d4871888df14dc23745078a66141a20fc3c7083d10661e38418882f0f1c20b52d984924b62234c53708d1119e29b846688db14dc236431d87560c72190c3ab06410c8e1d5832286eb0ea41ba436f87520dba1b6c3a906d9099e122826685a7092416942d784920b5a25bc3c9096d0fc61e283f089b714d426d431b87560c6a18fc3ab063d0b6e12482da85ab092416a42d984920b62148c24705210fbe1e283ee87d70f141f543ed878a0fb220dc3c7083510761e3841c8a1f14cc287450b8a66142a284c5330a111436299850ca5a30f1c96845438a62150a0f5c24903d54c4e1d59312a767013c40b535d81e60afc9ae811ea76305cc9d7c8530f3322443cc47a78f4e08029d6c04307991f2e02180f5023e1f2c1e653ab81ea4e229d4c55d0ce1210e42c88428fcb22443f253a78ca64e961e693a39022221a9d0c0f327114e7e3c988868b5716ac2d186c4a73b06cc97d539b84921b7436b82da879b0eec1e653998db61c4a9cbc6dd06dd14ee294853aa72b0eac0aa831aa727214c447c891111d4e3e9c79391839a073c77e538f9e3e072c782538d8856111482c538b8e5a1cd438753898776010c08e87cb07994e169c28948a70f069c05f81e0a70b27fc1bc89e0a7070f1c2f0856c86e30ea41b85381840608340c8537fa6fa08cc10681e48b4f16ac2d38742857f090c15f537d846606429bdc6dd06e14bc64368779909e1de23e7d2f10f9d4de606482b2a6ef166431783090a9e09743ba886486e70ea41b9537587521b741b953738352079a9b8c5750b794db6120809305114dae9b5936d0852410a9b7c4030aea0f329b6c42f26d7415c220903a964f2c9c9b58c33065a30ea9b5c3270656315a593cb35164e0ca459553698482026c1444811909e2042430c0f500824c2c41bd30502391e4e427879284a308f441b88730f6e09423e5c8130f2b1fec3ca47c18882110c78947858aa61554374467f892e08bc3aa85290c020e9c064834910a22154451887b0f4a1f3c450878510f24d9c15980e701d2187c310827d0b2e015c04980330b9215c414487cd0f96213c445877110c21f04008854f04ba052433f82010e52064c3638372a6cf18041d380c905614d963a683b2a6c700dc96553618afa1724120809326360a1c9afc7c90f614d763ec878ca6b74d143ad8742a6b3026c14347d991321f629abd3570b0215f49415357a27e15e48a053558ada19642fb5353822212da187c3a5061d4d463bb880ca66b0e8499a42d1805e4b7c168831ea69f028c20c534d8356069c20c534b8ffa4d2645187cea68f4bc441453458db21b5c2b653438146106a99fd34324ea4cfc9335343a68610b4215905ea6874a842229050a6831b6c38a533f886610ac81e533d8146107299dc39b0e2d4ce699c92750886417a99cc441088e40f299bc80510af216442b533584620eda999c6d503420d72998c53307521b9c3a143d180a20f42997c6610e2507ae323811105ad07a60f4820303d54cb6079811ea65715dc1285329a5964c9e04193258f661dde44d8776a647011c061532190160f3298fc76510154c7637b8654849b08f4126531b847a00f4129531982ca0472438c88b10e14c5e37c86548ee720443b993158f724b2a3b7c76f110a1952989c69302c20c7a988c44b0939208e41188990f61093e01f82410b06093a987c6450dce0b62986c0f5023d4c2e2c08252a6130f0431580f5095d4c1e08f93058f6e1e464398790a607051c33c817726031abc97fc79d10b2225297ec3a5028a19ec18886af0fc6228c44652fb8db6142a97cc5c325ef1acc35f8742a5af0f1c2f080ad08351c66372836e820715242dd41018206040410d47178e2e1cac38c47c784920b9c96b433982aa0ce40c8446b8a6e11aa3bac7750f8d4bd63e2881b909e206a979c7290c422284978c8a310e9205644c88228ecb1d9440a47c991321f22977c42f22714bb63b78836a5d716541ef48698b7a1da63b48868902f162497347df8ede1f7a3edc769102d1efe3df889b0fb54ba644d87bea5cf0f0c1e852e58e9e1aaa3dec8990f791f763ee888b0f954b8e42a92e190f61e120adc15b02be00ba96fc15d02b200ba0a8c15302a200ba96ec6db0356142a96dc0c901d10ed61d083b4a5b30b7c08282d6a5af041431e82d6a5ab081410681e6a5a710c422191fea5a3069c0d5841c8e631cc439783c5078e11ba967c207041e079a966c441088640d2965c23d049d4b26681848d15a92b76242848908e62b72963c06900da086a962d2c5258e00cc01b8fc6a58f4b1478b803d1df94b1601a803b00823bfa961c2310765) (ReplayFast.packedGroup 6 0x3492a16c22d26ce1d5c9a487fd076d50ae110874901764ff2a12c7af28491fa60a7868304021fa41874c499892039a995c529028e4cac29d54298b1619c2a13c05704b9507e03f8176a83b14742918be4a8230124046540d86361a3416c5401820a0b4a9e9c4b709994e9e1139410a6df12c439a850aa65b0f241e38508990306a40f24c7d8d060c3a63cc01f028120be3d0882e98e701d40744c69841e11aa62bc0570b2e4c825fec20f0a191f36144805700221f325d3c049265200ba54fc79910020eda105ca9f0416123c63e4b3589961c5a4d2c1ab03cd26863ae85428cff4dbc228420b98fa2ff433f8c8104160a849d38a9f174e315c11680c1015e02fc59a93fb18f21c5c3ac89a513420324300940727a61e043c38c69269221f429b82b30c42095428894010b6231cc396872b0e5e197433481ab25ba143420a856d096a16bc1f4802e8cff31f462b874d041602bc54f822d2819082e63e8ba7166a2a7c33f93fb18f22ff4a0f820b265919fe6408ba70cfe31e411a941ca7e74fcc1e654118bfe032c98553fd8bde502a9fdc75d27a9318e0cc8c62a7bf06940d3802ea65b4e9c288932c98c70df49fe4c3b828a05da59aca9f27f631f4a088bfd18fa2e9c2518a9f18ae30ec59a4c49a5c21e9261dc60101920e9c9d389a5134202bc06080bf05424c2c07385ef0f024b84640934910061d749a08715113a0edc63987350d8e0954192852b0f5e0c149f68c3a966b128c54f8ba7046a31f46318c570c020e9c9d381e925aa4dcc0f38115189206ac639852b0daa13a459a807f105a1e0c3c0879926921ebc0bc889d0ce64f7a9e9d30b01ce17bc3c093d31901509643a861ea84706a49ba5401a74e14742889401190150860d2812903c9507e3008755045e4e9c0f4851118e64b7426187170bca4eea4d1c72d0e6a1c524cfc291054919fe63e8755153e08bc9d389a3133e2ff462b853b10b619fc4038c4906f64f1aa0ed3a70a2e4cb2a0dc68b0e85103620694198c121142320c6410e85505e2de94158ed21ecaa09c80510ae14ea2efc5df052150263728372a65b4cb40f34ba7a8122a7c5d380bb04424e9c63e85230a323204639875d0db61c542f28bfd281650463ab8c56a81f1ec4965540d8bde2ff4a05c0c90c024c2a9ebc37f27ad4dbe9b780e6a8132e9c28f8c78a80f032407354058dba500e3ae8714a8031c5436d8c72a7ff09f49b353fd8d9e0d7a9e9c82908a2102c2068c730db64f4a096c12d024600ba9d3cc7d274e123c54f53a7953e4e9c1cd8c57045a0ddc63e93cb190217bc40188790e92187c3008bfca7f708b462b53f980fe03a29ddd3bb0c3d4fde117807f0a764ebc0bb53df84aa0c941908b26a74f31f454f93a7092a318a9d3cba704424f7c9fb8c790eba0ddc62b93cd100a1e1c05d80eb274e150c11b8c6300fe2cd29fbc51f174d4fd610792faa7e71eec40953f1842a06429f7c3b3277205da9f6d2df06414e9e9e688050f0e088c9d38c6300fe13a459a53df99022e9c62b8a9f17fa31f424783770c021d342f793dea7d71b9c28753e98d06053c26953c38bfe4f0a9f3c0c927c54f9602680c2a7c70ed49e480e6a7c318049efd3cd27bb4ef430f53db82aa0c829ecc14702ed4f5e3a683b4a7ab08d42a153d3835614329e8c5ff08a14f3e2d683f08c4708cc09881e28c3b188c38e861ca79b088c9e5c75707694f263c38804a78f1d641da53c58ec61e3408e53c3819611429e0d2e101d14efe43c862088a717fc1ea8452a77b201c43f53bba6f214ea9dcc79d1009101e1ea8406a74f11c405d80eaa6f3215c43e53778f1203a29b7c8290f014d9630482b2a6b303a43c48620901f4bb44075355a5c603a2997c8110f514cb60d58c72a6571dc4428532980c2018c10d532180221ea298ec20110bd4c2e073861f0f131e2443f52fd8afe4e9a975c0cb01d14b6e088864705b119fe1d4867ea58715fc99042d187560b42456c58b26a922ae11f9376915300dc99448a786564bf2452c5792639228e2c09316914300e49b7489d874e4de244dc3a126c9218611e88609133173c9ac4891877a4baa445c041261522162c092ca90f708f4995485980864cb2427c75b265d0aee12182ba849708f412543b787420eda158c3a705610a16120828485130904144428784820a1a209c3bf082520b611692da87b70ef41ed43e1877a0f82188c3a50621097611f825c84b708fc12d42b3874e0aca157c3a7055d0a0e12082828587090c16142c184860b0215ec243057920261d092c287670e841d943b187420ec21d7c3a1075d12b61e084ac87bb0ef41ee43df877a0f7a1f1c3bd07c512a61e084a889570f0425544518a5e11423d0c8090f41201e40488068faf20243eb479f90121e7a3c4c8090f11080642c82008f4721643d1482190b220b23c3c8590f0d1fee42c88208f3b21643ce47bb8ff61eea3bdc7fb0ef5004642780109097213c425477f909e1dfa41cc84f107121e643d8878905721ec41547d390f61f4a41fc891107d03fe44e80fe8fe322743f847af91461eba3b8c8a30ee120f6451883c9053228c41447ef91461fba3f1c8a30fc521ce43988848ff321cc3fc47ed90e61fb20d1c88b0345212644588488fef222c3fb477d91161df23f5c89b0fd51eb644c87ac8ec722643b14831913220c2394c8a90e51)) (q (ReplayFast.packedGroup 6 0xeac70c8e030c5633bc133855b0aba0b6c0128105052236d46f580430482172499783cc99df0fd41dd83a90756015400e801f00ca0b6c6a2856311420a444058deb048233ba70cc0451c31352e2f487ac8cff52cc1d483ab1a96539ca758d4d2712007c03282db0c7a3a8c75a8d711c1e3be401c867f25954e26a7a8d4d29660ea41d582670aba0b6c08293891d463a146f98dc905c209340208e5b0f721de41358d5300b205b4042538987520eac133855d05b6041407694f71c1e36d417093891bde05b4a6a54f7808a4fcc43d4d4da966390c6a68e44a9eb52cca7694ef29e635366f68e4f008a4b2c33f826b1a9953ce1d483ab05aa0b4c2ae94f1803e099aa77c3a907563a8ca4c8e42a9db0ea41d58e4529323ad2a75d4b329d353a474283fd29c553a6a5983f508065362a73c3a907563a5c7038ef51de23934022863d05aa0b6c173801701da00946ee92cb0f721e4c08f84450372030c6d24d4b9a963a5ca72c4411de1537e0508290a9af156c2c9934308960f7a6a5cd4b29ae537ca71c26b1aa553861358d5aa9bf0114a59826b1aae38661fa8e18a9bb01141dd94db048651bea3787aaa9b752cc1d585930b2a099c0328d56a9b309ac6ab54d79a9653561358d449a9752cc6a58e851bee534e20194d1808a38626a5cd4b1be6533e2208e0a9d1f00e41fe8811079919fe01c8437088a10ac33f4d4b8b2a0ff402c83bd29661d0410c839f006e53346988e9d2596352c3d887b90f6638a43b287790ed2532444880830b7611bc241849d1d1d533601b83bd29971dcc450467f8b2a0ff402c87b10f721ecc3b287790ed2224404280830b76089c06586110cfd53261d48e358bc202b41484d4b8b2a016412185c925961ec43dc87b30eca1eb43bc876911220f8431a86330c5e02142dd85bd0bfe51143a7884310bd33be2ca83bd2999229e6be94b319de15bc2c4858f0b1a0eac2a8826700ca0ea42a9801d0522155400f82db1a9601544538e351d6252dc20e842f1d4d229e7038ef51c9a12e42638ee5114e377271ac3a90522532c6f58e391c6a00dca64887b28f62292a65c595077a0904a678e0f1c1653242e487ad2995533e12083fd0b2a0ef401b94cf1ca63be425c85c91dda4b2c31a9442a99f09042ca83bd299221ec3d894cd8eca1eb444885cf0b92112c20d8ec8a997220445254c98c5a18ac25c8e4a9a9735c46b58d571ace35146a58d4d0b920ef42ca823d0c5a1eb43d8824ca98f50542dd54c58b921eb271ec697068e38f2a61c55b083553060e58dd499df35f467792e6a97f03d431584aca97b4bb440c54178aee505c43d54bb806e21eaa47ca530652295275cc4311d7138be079948e99df52cc1d483ab0026005400b803100a2012c02782670ab615742d182db19de0ea41d582db052252dc20e84311c5d52e62c08ef499df0ea41488da51b2234ec6bc8cef07fa016420d887b08961ec43b288909c8f20e43dc4e2f9ba23a9c7178d5b1bf6391c1de8241012601640798add28c533be6d28d751b22360c6ca8d3b1af235fc1de824301e6016404d887b15bb00443dc447588ea2b74677847915a552de39c8211296b12e428554b3875651fe2d6807104cd4c56020816d291d37a62ea933c9b7316241e84d7d9bd236e46be947e9c4b0234710c01d018535f622084431af9387622a92d69c334fcc96543db8b2a0f6a70ac4d51c27019c1f84de99bd208f470a8e25111638547128e131bd2387402087b90f6e1e4c43994b29c2b37a402084c51c32160c98a8de91c3a01043c9811f0882385471054b3914a388470a811e9afb35f41508e20a9631edc439864e980330041958b1aa94b1e443db94629c2b072c0e68e15054635f2709c62d294a384a70ec0f501e63874a578e12914f18b402092cb0f621f6407982bf0f6e21cc43086550ca61d1c45354af87520eaca56c1110c8e0b6aa55c5d50bed52a602592e6a94f0a7417c54a587520eac312862b05b6044470e54a38ede1edaa50c8710be1527e001800505121f741604c8d99ca0cac646549d90ea1882a4dc11d273e194aa4cc63d05a9525e1bc8c4aa92b17249b6477d8efa1ed2a49cb9b17320dec5d454918396047aa47c11d260a21eaa46c3fd0b2a01641f05479808251e2a45c7330e7a1314362548987ea16549b8543f808a50faa43c4d5290b16841f854838756520661a8b2d064e3132a3fc4c71c3151f6329947b90e61edaa3cc11d28ef1e443db92caa8eb160431694738ca651c6444946f8f764b2aa36c6010c3d51ae1d186cf0f5d51a6626837b1881519e3ab93e3845a4f8aa32c80710c919063228640a8c7010412554618b1e4ed2a2fc6790d4d517630084950c4150660689418a8b700dc2c09459810a515e99292caa8ab06d4373850aa8a708dc4d05451a7920edaa27c1990d9e0d72a26c39126e9512e3488322a8931d64a23c22f092614eaa22c1470cf21342a21c7bb0f55510615a864b05ed50fe2c183cc858f4b7c01782c7063d50f60b084daa87708ac0bb54398cf21aaa085c10f0216086a5f0c51d0a3e14445f0449988de1262a1bc3a90352086aa1ac1a906e530ee03f8c3a98fb053c63e54338b8609ea3ffc7f10ffd508e1c99422a78f08c49e3471d8e3a0ed223ac475091a1214566542f88e24fec57ad42f15ea122c57c543183524deaa17c48d091e) (q (ReplayFast.packedGroup 6 0x100c041825d04b602149b885bb091e539c113874f2815397e72f83cc9a9f35c46a78652a9d336c47548d849cbf0fd415094f929d21a8ca7a8e5ea9d30a6c2cb94e90b7153e675a94f580ce520aa74c6530bd23be2754c6a30ca5104698c84111aea01141dd8ea91a822284a7288129d530ea410482110756011c7548de50c7a0b6c16a802505ca07940614ea9a95e37643158d629bdb0a846f04d63808e011443d87b90f6e204443983cd0ca60fd43518dcd1b86019c0c7808c88234c6402283bb0536165ca5783a9075621ec3d887b90f6e1e4c40888731bda22841e683ff07ea1044a748d631d52011c033808d02ca063c08e8e6101da1a8c16d86250ca553a641880f50c564c3428c84ae882320c414d823f1b4234ec6cd8d9101ea18ac03387ad095a12bc267841107da11546ca4ded808a21ec3dc88110f260eeca5783a9075637b46d08db101ea18f4450811d05b634ec0b28e31802e007c0464ded808a21ec3dc87931bda0a54a5783a9075638c471c80f50c7a047ca7a82da9bdb011443d87b90f2653a46f694f781da047ca7ac1b929d953a63dc87930536165c1d483ab01ea047c0dc94e929e70b6ca76c017004a030aa74c6250c7a0eec14d823f0f6220c43d684af0b92173c2788ef91bd23b3a98cd4af1d260f046c5829b0b2e08fc1d483ab26320b4ca0082d501da00946e486250ac60104148887b1c521ec441887ad095e17242e784f11d3a37a47445319849a52bc74983c11b160a6c2cb823f07520eac3d887b90f2653a46a9804705423a7414a8e290b921eb431294cd05b63724076801f00824c62a75c16501194c6698c808ca9d3362ca7482a11d39537e1d485d729bd53a603a87b710e6362c2d894af1d260a6c12a827b053a0b847378ea30c56228aa73c7b30ed21ee43bc8083010a16ec2de80c9044e051419586170cf6039c18787e50f0553963dd887aa9c710142ca80590b76020c24183dea9c31eec12652f181064bc42dd54dd8696527aa6dcd7f29923652a6cc5950b75535e03294829d0b354c1fe8e849afb0d2c714429b9afa09b414d54d3990e0cac66554d18ac60a42a59c6b90b854d4607a8ded87520eaca5782db0c7a3bb26abc0f301ea37b4a578e02914f024c04a8e2929923a2240cc039079a4d44041476f8ede206244cc3f50806355a14dc8a7053621b643685770aea37ca436ce970b06381a14dc8a71afa21b414d88991d2d3ab63f2878a91330114a598ead25961ee4408826b1ace0fdc1e647a98ab617da2f5c40326e10a6e6be88a710da0a6c2f588990f520eec02292cb0f72204445094d0908320ac42054d18bd621b414d864b0756534402292cb0f722044a598d5707ea0f323d4cd7d114e1ea4a6992ca8f531ecc3b48d7d2966229c74285950c960eac3d485bd07fa354ca68c06504de099c2a8855b0aba17dc1cb82f9299a0bca3d4c7a91af922666be88a7296653a46be88a710da0a6c2f594d1114e3a8c2c5866d1afa52cc4538e850b2a08f42f283ab049a1ec43dc87b30f921d943bc87690b7a16ec3a785f70ab617542eb82671d1238a402a806511320f7c6a98601089a00dc9978082a9ab03f43b154d3806e538aa66c3a90756532e08282daa90701240c3808ca743051ca1c9389a5fe05ca997d46d0f9e2272436c29b0bd637cc4368e069d1f17549a1486da96637dc1fa83ab1d1e3514032826f04ce37bc2a8855b265e219c436876510220f34000803f1af2535c2148dfaa65f52243518e0f0cda17da747c59500b20fd41dd88a110161d941ef844b101a1da4409877b0072020c2dd8483093a37fa70cc6670d890a6e14d8df31c323a3c275829b1be6386474786bd053637cca598df71c0e0fd4a418dee9d1f0eac7478b27068e37ba747d4b31bee37cc70383f529e637b40b293a1099236d270cd4b31bee381c1fa94f31bda0eac707932f04161a8c6f7834702ca06249d08db4853752cc399873d053638647568e851d6a0eec0228e8f0d8a09bca658d569d1f52cca798e450756082c3518e5f04de0d1c0c48d5702ca373420193a09c3353cc7478e191c9a4cbc9c48165008a4b2c3dc879310220f341fb8d67030e3774079811ca7130eac59383471cc94cbe399873d04d21b12677c04519de4b2a758c0590109353e6b886a31a9d3a3e399873d1d2e3a8c7478d5304de396c3628ea78d46082a33fc04102da516214dc64b0bd63ac433f932f05360fdca668ea7052e38ca753cea7053e39f214dc64b0cfe52cc7568403053638b4a598ea7053e39ca753c3a90696310214dc29b299236442168ea6a65f52cc9c4932f29b14e261358d66a65f3864758d4b31d0a3a5ca718e8f8b2a0eac01b83fd00b24b2c3dc87b30ef21da404285bd02ca353634b8b27068e396a33fd4f3296653b470c8e4c8bd719fca5985eb1d0a3a5c6f9859504d6354c1fe803725961ecc3b485bd0f531a8c1348e5a8bd719fca5985eb0c5a53943d48df729a652cc758842b29ba53842e494c91c591ea6a7287a91c160114a668d6b04de39a496586a319df1ecc3b494888f5353943168e1904d635142ca8243077610ac6fd94c91bd6172474787a88bd719fca7283bb296633bc6fb8e451d6208f402294af1d5218ac96587b10f721edc408887311421954a6d85eb0f5933be1fa8d4d19de53447054cefa95e0fd42ca83bb0752) (ReplayFast.packedGroup 6 0x3c643e487ad10e6228c9b0936d0caa194c30386cf0e8e19dc43187f106b90a66025805105321fcc07e80f51e351fce2c080130062012c31585d50bc24b2c11e85c507821ec43d688310ab612b426783f1088e3d7c7d2809307b21d8a14cc04b0baa05362238f46819f012c01880511e5e03d47a480cf1f8a072c98340cf809610c47d88f49047a014479780f51ade35cc1e78031003200541e183c10baa107427895350f9220c425784ab0a9a151c312951d0ada3e3414c8f6101264db41438763019e54bc0a68fc310f61ee43c9811f038606ec10087f32a6554d602580511e5e03d4018878d292154ce318863506b954c62be92caaa5f168c2d08f5100be3e9aa96c5a107dd4c1e98393b6aa5718ac07a81cb09e64c34257952990621e32a91c3f11e451f8641c87e0a97b52f4254552183924c32a8fc6db0a0d54760e4951ba60e4b2aa8bc5d5083553fe2f0841c81230f0407d80910ec553262ca83fd00b20f7aa4fc4af297a2242a1ec597284d1dd63ba87aaa6bf16541fe85bc9d03101430b85ba9caf20ec3ca811c9c971724965935f26d938f6349943c9b7f154c2a8845507de36f600e841a8fef4b2c1c287f70f69359e01e80371e0d358e14581b106d9353e07e82c12a2e4b2a42ccd4f0a8e09343d887c90fb221626a7c2bd293e1f7c3db824a97334ba43d94859857a0aec2a6800b05111dcea6784112a3601142c18d630ee62e646c18d7510b2361a5cccb990b0601146a78dc5259603cc3d887b910621e4c08f84bb2a4639ea6a7c0450b064b2c3dc87930f621f245cc8d4f299236f41a593691ba21ce410884bb0a1637a4a8f4d4f81e6353a5ccc583008a36fc71f92cb0f721e4c0e68e4a8ee7160c022820904220bdca8e87731c7e394c96587b90f6e1e4c4398b9903ca53f25cccb991c7e36fc0e68e3f1b7e082410881211ace07945cd4d6782ca0eac1bd8d66973338fc1d48209042238f40f28b989c7b07346df4d67864e38f432b47738b0601143b98de51d0221660798d6725951dce14d83a9075618b442c8dc5299236f43b9834b1bba30c417e94fe90b318b42c1804505360eac079885925961ec43dc87b70fb21e4c43982bf023a194c17e81650d2e0d1c72b485981e618b42c1804510b24b2aa8ec583008a360c6ba8d871b6203cc965862d10b31ec43dc87b70fb21e4c43982c110b20df432a4d63aa36533c208951d2a420a746c18d751ac636c2a90c583008a0a74a904e4b823e03d425d8e4aaa4f160ca92c0452595548e28c9510aa430a6c6c18d751b0a03cc17e92cb0f621f6415f863509763682a8ed4cf2a36160c0228411053a360c6ba80f31ac636c4a3b951c9ac7160c0228d632595547e2208de0aa3b0bac1d483ab023e04740dc81652a3d546ea6784112a3a546aa8fc39d0cc20d1aa8ec29d1b15546e6e494631cde390c6e480f30082359aa8cc5810c5a4b2c15f95178fb21ec2a8ac42b1b55544e9eb87710ff9358e31687b90f6e1e4c43988590a4619523b9c583008a1dcc2c183bb1142358c6a0551181fa18d4257550f853608fc1d4825904ae1eac3b185c5011e0a42a6fc00b05815326a6494df1ba210ac6f0550d900e225aa85c7530d56225ca84c807076d540e3a983b6a9fb0ea41d58c3118660de45cb54f789e612baa74c7751025104620894cf9be635e415094cea9cf1d8c3c6537188aa12726f6c7bd04b5104615a84110b061604a778ea305ca0b9c7378dc900824d44a318d678f721e4c6a7c1cd023d1046a5783a9075610446a79371008a359c6d08d7501ea37b46d8863d29d20b6c6c28017003e4b2c3dc8793023a05940b6808d1a7537b66a794fc9acf52bc6f694f71dca359c02294e69acf52bc77280f5008a0ea41d58ef50c7a53a416d8e65002e007c96587b90f2604740b2816d011a359aa7bd5030d2e53dc9a8804507520eac96587b90f26047408f8165037253b471282db0c7a35c40b686c31cd953de02283a907564b2c3dc87b70f2621cc329862529ee0b6aa82c7bb1115540e02294af075609dca81864b25961ee43c9950503724c340908e6102ca2c9ca83c39505f1541632583a9075653b4a5382d2aa0701141d483ab26a24b2c3dc8793023e06e4a7682db2a0315742aa85c29c4b011c71254ff84ee370a6f6d4af1bb2011414e8dc525961edc43994ff1bca18ac4518deca9ff0ea41d5863d05b6009400b80c3041208440f2535181da4d42a7ec64b295e1332a7dc52d0959539ea7392caa9f316142e154e987520eac31e82e105a94dc66a78d8b26e23722a73c62b01ea1ec43dc87b710621e4c43984af261a146c32a543380ae05b40405371a6e20a747375371808252bc74992cb0f721e4c0e6930ca62f18ac98b4d4f88220ea41d587c7299a500431282e31a9e362c12687b710e639bc75182a111463a7298cc37b0c9d397e2e485f09a9f0114a3883ab0752500417194cd0c4a1f1c6a78db11b0e1bec32a4d4f87560ea4a0082e3299a1f1c6a78e5f263209e473e4b1786520cb458b53198c4a228c15082791de1397e13c8ef49a9f0eaca6686250f8e353c32982a108823be26a7c3ab0752500416f94cd0aaa157434b829b04aa50ca208c2b5053608fc1d483ab0b2e4c641dd804508221f1ca6694010c4a0b7c43d87b10f721edc3d987bd0f5a1de440888730ed253a472f8d4f00ae)))) (q (q (ReplayFast.packedGroup 6 0x57d68348f1307fa4132af9c47d18cd57c61fb91b4abdf3f0493f83f7252d5286a5087b48533166c14c4361a4023de41fb920a83df43341fe90e682f30d8417a417582f207bc0ba55ed8fca567aaf5c16d065d57a66648c95064e2d92af3c07f0b7557969138f7d0806481a9f7c22927dd578e025808cab7356e489f84391fdd4e4e3a8939286eb06d41ba52efa5de4554214913eabc311047f153018cf64c0461d55df84520ecca8686aeabbb3154adb8c768ed73e9c7e183f51f35068e0d1876aabb701bc26c83f0abb319ec0a2931cabaf1d44ae8c22b0a753cde88b95d11e6d57568b3914b07ea44faae9d4e92a4157162198450ab6f08c4ae2481f802a56da203c3d5080e134c41e881eaba30fdc88c55cf806a3ceaae6c23127254ec69d8853aab97041416b55c982020502ae3c3fd0806498aae2c75928262022ae1c10b096d570609b82f8a7274e4c29d55bf8cf61aba977c44125dd56f607a8762ab77223c43b55b9886e10fc7f155938fc6564aa73d4e7023d56de00e808cab6b4a0c957842d20d956ce03383eeab6318b407982c0ab5f19343d655ad81e655c2ac9c88d0d55562e0d28112a5870eec9615457806e515a27cc24309f1353e31a8d4e8fd314b43f4532b84564caa168c56905a13aa62b98ea8ab0f08b4ac54fb59f6a561a740c5711d0138be0208e2ea65f18049974cef8aea33ba61dc227187550ae247942aa7c31d5c9f053e7845a4f9a9fbc49327ed55be2ce95929f4710047d155218aea55ba742c03b2a41226644c8e84881b034420655ab845a501a229c47b08a556360ae958c819f05540674d67808a359aa27c37d289d4f5e11193d6934b08d44d248a187762282445c23d111520263ac8808a5bb14cc96e55a987f20ffc89b55a7812656962e48286ab4716742cf8742ab431624a54559f8cf60c3aacec1ab0a15566e2af85570b855666acc840507f23e82accd29107f63eeaacbc06f07d95656106820503c5564e2e885850ad956462d283eeab1f01ac10d4af3890a12242438af2ab1b097c190558b875e4d2c44e4f9fab163e7c7da83fd2b0d3e7eac58f9f1f260fe47cb558bab1a3ed4ac59586ab1b3e7c7c7558b9f6a101492e5589a2b60fec8a455879f4649ca7dac4011f6956161fa83ff22894986079951a9f6b100c1fb928a9f4710141fd92609f3f3e8c7da83f51f3d3e8e1ff83f31f45399614d8e651c6639341a582fd10b1515ea2b8080ab07190416c490f845205ca486c90d121e15b2ac0c223045a08a4527557f888210bc917557d86f22e8aabdc379173d55e6305856caaef1cbc39b870e96ff0ca41938b7eaaeb1d44a1c5573808254caab8c62d057d55be1fa93aca9ef03d4a7b556d85c20b5aab5c0f528f155a631e8670aa370104a8d5567907a2232a72c81b0f714c562bb9315001219fa437c03729ca21baa8ec0412a39559602092caaac7073437d9532aac31ddc3c7555f80820472aadc0372ab54e9632a8045274955763bd881caab7015ca2c55598b1a4ed2a62c2410ae25312aabc5111a4555563158652aaa700940a0555180ae22a2a63d4c72595553e0828140aa9b03f4160444d889a54d2aa5c7d9057955262cb805704b5551e2a58652aa8b00f443d482f905e1142aa1c40301095506434888289f30efca8880fd0ed913de27c84f7263954fe08282d8aa2313cca88553d86964da2a9dc63d020a0b9c16c5539808e0232a9bc6a7111e2172a9ac05f0b360f7aa99c62b273e4c323b6d2ed0ed954be08a84cca7274e4c357552b8d2e13baa91c5930f5954162b184b6a8ef18f416c53cf808216049dfd47702314e7e9cf8654a6f30c7c19082c904c215b29a9c12905b14c1e2988537093d3ebe43184cc9f1b0e6c38a4f619e320eda799d3790c413c6e3ab83b09e334efc4014087a8ae021a6b7c3ed07d6004c69fc55125cd218e1e493528fe714cc29b87f18baa105a3d5c06707d919de33c81470ea60cb41db88010f3220fc44781770c0f134c1fe86ae8baf1b9c0da837287b30dfc1be8b48871b01c49e7414d871a4dea067c33d064102d606780b5029a012c0288f1700620f6402585d71e8e18ac44388a48baf012c0288f1701ea18ac018801508623cfc20e84f1095e20ec3ca9521053e3ce20a6c031019e053411e888b0f720f663c983cf83964c3214cc05f04b5053600a8051009602d40a680cf0b0218ac01892cb0f6220c425784f1083a13cc792414d816a033c07a804b00a218ac2c0803125961edc43986550dd60f3c37b85f71e5902d6067804b00a2053405a80f508623c9205ac0cf029a18ac02580510062004c05a8f171e4a08f42c08095281e156c2e283c110621eb43b184ad099e0f64a9140b5819e012c05a85d70532541414c8581009602d42eb814d0b8a18ac01883c1107622243d584ad0ca61a5c303859507b2222c2ad87b10ec602547d794f91f59181e009855b099e0fc40a6804b08623e7214cc04b029a0a622ebc23d04823d1c2eb8f32816b053402580b5047a0a6205ac5790b8a18ac1e08607016a1eb2303c14d00961ec4445829988623cfa05ac031029a156c315804b00260f0441884ad099e0fc405a876307b254ac7ce40b5812a3cfc05a9306829b012c2ea814d05320ad40188051009617842ea85c50c560f0411e85810fe64b2c07a80fb0f621edc6a18d3f1e5a) (ReplayFast.packedGroup 6 0x599e113968aa8631d3cb33477786561dda6f6c6931bd90e4e1c9943089ef14ac27b482f8a5e20ba9fec48f27f95bae33682f8ab23116cac8533f8b4a15b282bd33f20ae10dc21f842520755ba6b7496eb086e10fc80c56eba03e111490056e9a442481c21c9024a5ff08ac97f56e7888610d480f5057a0ae109c21c926ca0af410c2109056adcb19b417b56e387e60ffc91f56e1849a5b7ea3d8656adbb05dc9dc83aeadb3169423095b2a0a310a48284bd997b25b62accc1b12d0d4a26acc92b125120ff47d956db8e9e4e82b6ccbcb08ee2f4ab6bc66d2dab0e5cae053bda77a59c2a84d6b50eae08a4a84887e8c1f169422d860e9e234ef49e54f099e120fd478856d388060fdc94c4677845219da9ded3bd2d695b467c08f8319de3e22b67d127085a44aa9ced39d2a2d4c8602f9320ad9b0724a995325a64a092a9f9d5270b0601149f956cb8afe45a2b64c577258115ee2bd857522cd5b1e2bb857d0b0649fab62c597282d5b0e01c92fcad8318b432a56b18c561952242c485090e28f2b0ed0bf08023caa7add61d1eaa3d741ff8f5aac3b587420296b0ad7f5afc7c48f8107fe3e1ab5fd6bf080a100c91856bfa46a100492656bd86522cfab5dc0570afa22a2b5cc0411e415ade93195352315594e2bd93568cd719ac2c84b0d961a594ab55d6ab0916121c6634f198eae3c649e64bd9890e11cc5ec4c8986563222659c19b033232ca9c4d62307fe0fe48fe4bb186564e22581cb0317615986114832d2ce1594eb309652ad231d4cb4883b696070cb45815631ac1616dc7994ca18b6e18825bfc2310452244a5a0cb7f19420cb45a049c7ac62271ab38c757076d58c6b38832d2c615ad63ab861ead6708a40b84c9f993e0c9c5be5413a8264cd2825c3f720955ac620091aaad5f04f417c56ad8eaa4eeab55ccc9090a337ab54c2312d4f1d6429d96a5a66e4f1ab51c72f0e765a8633186c48c371d5c30d969fa77a4f2a9bcc3372c4e4de265dc5b70c352c36b30822904462c325dbccbb06f60dfc5db4cbb99760de45f34bb197620c9c588569d85b60bda650cb7f19415a6e5a783271909271e4e3891c97775a6c1bd837f17755a6e5f683791981586eb0d82f8994b2e141938ca4ad3310b490a569787364d02b4aca6b15955a4e0fa835c8c4706ac311536ba6d610c4223844324d95a46a8686acad1f017c12e4ab1827a07a2203c07f092a16dc33c8147080d29ae5358a6d06fa2ac2b46c65f05ed29ae1bd837f14d55a2e114821f14d95a262e885f6ad0f0e241b95685846214eab41c5f50ad95a061058a91065a2942b3fca9104160ca4546561b8712586ab1ec7370e760e24affc2c52c7a0dc2a47c377022a0be2556c05f2bfd298e531948f065a0cac5514a639592298c1938aacab9b1d4cae6567d95420dfc534567b8406150ab3cc7530e9e2b1a1f3c3e700e559de00c8027018538860098e20aceb0814190554d8c5a5532b39c3f529b12c0e583832916052ce65a48329167159c6b18832911f5271e4ff8327138d59be214844320a9555e1c482c51ac53e3639b872f1f19489e9139023088a4812137c31f04de0c8a694d5571a5150760a289c299c71d4c1d94cab978632ac1be8ce29a5350746945557a83a555a5d9c37b176559b621690c0acd71ef4a1e5669ac823152b33c7510ea6337ab32c0591151328e5a1832916b532366518c8cabbf1d4caef5327806e4c9c1255663999234241968b64acc308c4112822b160d5636ac682c6acbf319462f851318b959765d08ba30a262ea2b17c52d2c5d176e2ed8290acb716941f5565980420074009825f25be01cab2bcce7178a0df465642d1ab1a0b42b2ac98904160cb447c565396b2087c5e15651865a2cb2b27c141099959363a987571a11592e2c29624ac9331fc1bf8ba4ac8f2e1c1bf8bfeac832e941bc8c468e7f1d0439b873f0e5e5902b22c09f013a086ab21c06b07dd59062d38266a7df05449f7802eac7f08cc097834126fe07940458089034a069c017824905e10536162814d2c7b083418f4375848e09244f783751395181e1968606ac77050c19156398792515451d5637ab761ab2b1ac843100958ce192831cac63241c19589b4a7df04940c84481845e120429d489b8aba158c3074607828e19e4114875306fe226c9f78801107e223c3035389828a19ec9c455edabda1e2ab17c67928d558b60268140ac57064c285562983520e2c1628370ac4f0914124831cac4b16742e155bf806e4c9ca5d55798c1a55e227fc4ff08a14ebe1668370a5ff4ebc0b85287a5fe243a92dc64b28711c6e2db83292b7d1ac68a483f722791ab6358871b0d593e767ce92870806496ab11d21f24160fd4900562181ea546a9c4d3890d55587e3a8853aac3b46e420191a882c30584191414f829e1342aaed55d0105586e16d82f4ac3341743519060ac2f3c3482e8403207958561f9913c99470cb41938ca2ac2756148ad5611866e0be28d8d1b107ea46a2ac2d5852275583e10683228eef0514acf47678eee1d9ab06c67909a5582e3aa853aac13100c1fe9136ac0f3d0489d840322b558162ca9416ac0704040b156018cde1642043c037010d57fe2cd83e2abfb00dca5d83fd00b24c9aafdc17725fe1aaa6f6c16106411fee6f687b0881310243fd887cabf300dc01e8f12abef3edc95b83fd2519)) (q (ReplayFast.packedGroup 6 0x184e26e8d1488c70944325872503e61c7c30b84628a4f0864293852b0a5a14a4689875f1a2d149e26e821904a214ac29486b71a3d12c6233977708d51216bad846c88cb0a542eb42198c260864295852915de122467e421995ce11c410c84b118d108665738613090a083c232936f0431121620a8ae70c26094429484712ef2149c31c8485078e09442b697710b1e5d5a293c52704a22b9c31d84712ef210541e38b710ada163c5754b71803215649738aea8c7718ec285820d04225d943184aeb95ce094429384b10a16083410897650c622bac2c5975695d72b9c2389779082a0f1c3098529090a15b2573c6130a5a14a45734ae58b1617da52dc39503c920dea31804101e620da309c4dd08e2150c11b82510c961c9429581f303fa1c7c296861315ca33545b88cf509ce01fc52d8d168c2711c42a1823704065dec3094a5b865a57ea309c2510c961c940f981fd0e3e14b45608a5b09ce12ec5678aeb25f6515419686132bbd5dee2388543040608d4bbd848904a214b425d92fb0a4633eabbdc52d14e612245e6550d8a5614b466a832d16e1337e0da86e706e1283620083fb1d0d1aa6bbd8a0d1d31118e1db950d0d511096569848f1a05086610c82150a4e11c43a18cdf078a0f942318529090a109436f4cdf89b614042334c9f993e337abbdc3ff080a3552aefd5fb080a577abbcc60d07ca11b2bb8c3c70b165dc2212c2510b16163c2128ecb08423a7a212c425086e3a2a0d7c1af005d5dde10784630a1d5d7e39d846ca6030cac9804d158a5a14ac68a848f15c9009e013856caebb119c234873b2eb7085426d5747841e143a5fec46708d21cdc5fe4c698a0e142439b8c68a7d706d49f546df8dbe1b8c2b64251aeb60944ba384351d315d1e128975b2ebe10f49da8da684a35d7cba38435087610f412893b32eb933de2c086fb2d6109466c692e7006212e46bd8da30b020942573ccf709122b9abbad6250b86168423657658e76118426d4a0d880235a2242c48514191a2e2cf868b0ad95d6e21d975a9c6f3b2c2098e36aeb75d94bad57738ba6175428357718baa15b2bb2d75f25ce5d1c02797652eaa10f4bb7c4b91b455d96027975f2eca20ec3dd94bb087a35eabadc4352eb55db61508d7aaed71b6cbb4c75d0e2520e641c8886aecf00f444244138a5e14ac04d85cf082509461289754aecb4b9c9da94a91a7a02d46b2c4b91ac95d86020887aaebf5d7cba3843b2ec15d8e02780c2aec31634706856f098e378cab287b110625d5425c8eeaac87118cb21575f886a10ecbadce9f087a5d6abaec2a11d3d5d6e1508d8ca5870f6c3b292c299eb14ac2968cf49c6f0a5471b5529aa524c32bacc0472e855d5e21a843b1d3d5d56315852b0a5a12a2ba9d74d2ea320ec3dd888aae9f028c01743db8a5e14b41ed4e83853a3a0a407c80f2e9b14ac29680f509555d2e1508db2820f041c01757498eca5232ba3c43d1b660a8421d8efaae8b09e477b57438146030aba0c2a11df55cfe01b92cb0f721de402b8085092a515ab9ec7c901320a240ce8762ae775c141da822901015ce631a82beac132074af8c7bb297517c637c85790be118260688608aa970bf412588590f621534aa555ed81e203bc07995eca9ff02b4a7f547380e251caa4fc3990e2d4b1e9638266a773100caf851a5a34a46ac1fe8f548d634ee4b0486b0a8e716b41f753b99e8a3cec1fa8f3ca6cb190416a4ab58b0251ca321c6430c7e1d0a31bc58d25cd18c631c86370e85184e576837b156913d6068936488ff1d6411883b71002223c33c86af100a215c29d8147277216dc19686790eb208c429483a108fe184c1db88010ffa1e6441f87af121e5834a22863109ea03d402c949ea7730cb49dc57378b6e328439186ae8d0b1a1c342856cae6b12543ab882d0f125172b99c3b703f62004b98c799283d5cbe1168327153e30eab41c5f32d055cb62ff84830c3d50ee116943aa6b308b406587570bfe120c9ac54518cf21abaa1dd45101d14ee6a1d93b9266958360a3960ca83f089ca0f572ba77259c2b93c7552e4d5ca63918620ae4f08bc24b853aae4b0cb499a4027804e1072b91d6530be15c861c59434acb70facb2d971f8b521d0ab8ed5a30b855c6e24a848318b55c661168f10ac6f16dcb1b8ca0ae2f18046505705845a0ed2b79c5b70c025c14a2f47cf8c020acc3e78ca0a833180430f87cf056532863a78ca08c131824a0c96f305651e0e4478782ae2b514407356238b6e588ab89c1550321431e86390dca77f01049df5711845a5a42b87c27904ee0642035c06b08cd5c362d085c2ae1716dc357570982620792b83c63d05b5588eb118620ae0b56ec310406b87e201ac23556938bba105a187c8010ffa1f943f79693061d5c0e3308716ac631d3c2489630ae0319b438b56fd8db65bf41cb8a98adff09a419156fd8db61c5c3368a98adf702bc15256f98cc65bde1cb8716adeb1d4ca09c23128255bce41087d4a7bb1d5c9ee83b08243160cab5411b8242001408d56f1847a015c56ecadd04955bbe2ce94b2addb16342fb50c7a17a0fd4863533f878a4cfa655c37b17d52ede5db8caa9a4f3474693851b17c55a2e6838cc706fe2f42b11d5bb0d4d4e26b119389240a0fcc90755738b0255caa19c03528654c5e2bc9316ab330a2cacc457b8b0615eab29c5e52ca5) (q (ReplayFast.packedGroup 6 0x53844444bef8b0a17da29ac53528352eae32082da96eb15542fb4b7189063c42577c62b01ea526a083cc8d170103ae024810681cb03940f880ea953f1d3c4008803111e21e4b9486ae86e308341b84a8f8dc24eba206d347081928360d5934113370a840f349878c021d54b9384971e65216642c906d208a10dc830417582ea26061148a9e92fb10f421d9042918f03f4b9c48a78aee093242cc8590872111495d4859a50610fc93b477d8efa10e422292b68efb49fc21f92728da3175420e46bba46a48c41fc922c8c5f16fc2e0856c8b9b1cd41b845cbac06086a1d6c3ad2032407c210901c875b0eb4900842723fd0eb621c9698869b160c2bb9204857f15d4b6542b9887211148ae4287807a4b2c3be80bc8507159c2ac85f684b3156c2a985c2838f1a2418f41c38ea6051c943945080b74f7c0f0400f801e39bc14e829f057e362a007c3a9038637cc14d83a90756016c1a58e43295a104474988a7007a0f040078ea32a7618f46e482db039203d400b801f04965bc43dc8d530f2653ac08c400f86ee09f402d834b1c86104405782a51be600f41d583a9295a3a4c0078581110a18ac3dc87b70f2621cc3f68e851b920b7ca668e5b0aba071c12c86970d4653e474b4259a6320cc20e3cdf300b60d2c721841107560ea4a568e93007a22143dc87931d0a372414d87b10f7a1f2431585810782229c11f81c70f5a096414341c785361524140825b00aa015ca418d5280b7003c6f983a90756016c72194ad08223a4c01e81c705be0d346e487b90f263a120e3c3ab0752016c72194ad1d260f046f98411007a229c14d823f1a620e7c72d824b0f621ee43db87c90efe1fe4141828905520a9c2a485cd0572095c18283030022024407682db0c7a3a8c2e581c70402217c1d686f30705172e1c280bd07021bcc116931c857337cc208803d001e0a6c72d824b0f621ef41d4873307561cf4a138d5304f23a5c15c82e716e10ae605783770752082410883ab1b9207840e48baa80b737cc14d82b900b6396c17e824d0a8a216202dc2b91be60d3401b805a869b092c6f942b99be60a6c3d887d9069a0ae472d434d85fa552c00282ba85731ec41a6854505710d363ec87c9001e4db4144877300160bb450682c085731ec43ec87c9001e0a6c2a4854d0b9617342e482c1057a002c0a480f301f20c241418dc9054e0bb47518e9d0542362c3d987690f6e1fe40078df31a620a6c1d4839f04ee0d041a182751d2e354c1a682b907020e0c6578b49038e1bccaec434d956e579c5a642b98eae1ca442f88790402187c114973e801f37cc14d823f1a620ea41cf83ab16ea003c5f88c31187e260417e8309060e095c72d827704ea21b46a98a8f188e093401b822d019259c4300942d0eae1ec440287fd04021ebc2e6973c801f2dd46f982b91b1600f400742bf888e3a7215cc295053a2bba007cb750752003c1a581c39c5238d414b82951d123a742198d8a801f003c1d5839f053634c46f98b750386396c11f8e6f05260a7414f8e291b163a741ab88a7276e4d843d887b905521de415c830904ae1d8c4c3827704ea3a5c6a9899b0c2a5194b9d42b99be60a746c588a705360eac4be96f100b709d46a9400f87560e7c14d8d311be62dd40e18e5b00b608fc00782b705722fbc15f8e6f05260a7414f8e291b163a74140857d276e1ec43d6859704ee3a5a15fcb7501fa3a4c1d582b718661ce4399837706960dec7148c3d052e130c38841c385fa092c5f78c330f621ef43ec8a8d187208b406486010eae070c15f8009033a03dc12e82010f4216644028865069a5c120e1c0c9045a152c368862f04ba1ca43d7886500ba231a02dcb751be60a6c11f8d31073e0eac6e4877301e6229c0e18ea30d76396c17e946317de30cc4be87b10ec61f6402e805b151a30e415f822d0c021d5c368862f0f5e1ca443288c78ffa1f4c3d09705069e0ac235dcb751b9237cc4638c690d7638bc74b4c6996ea37240798df3042e08241d583472e1e21b4a3c41c396ea372407987731be634c414d83a9073e192c2c0862d11161ec43dc87b70f6a1f243ec879310e621c415f82fd06120c1c72d88c7023206e40e481c3037639bc149829f073a38a474e86eb06ae1724ad397230c9e0aa4153874f2639231e3b988a716ea37240798df305360eac0b2834704ee09d434b8e971aa6165cb78941700fe231a5bacdf307520eac72194ef295a1044a0082d51d2600f46e4862510c205946a68ab496e33a8c36286a319092bbe6be8e6e95d708fc02b816d27892b9e2cb85ba941b18b475147fb879610d499c4725845208b452f46a98482024c3b1463b847e4c8231cc58128e25ac2309c62b095d149e2c694aa884b15dca5d941526bd09463fd92ca84335c9c99b967083fb06ac11a81e483e7032462441b3884a0864128864b0e4a14bc0f981fd0e3e14b426e84e9098a139c6758d11199e2dac19695fb00ea283435485a107d506be0d981ae8963011cba74463ae9a3a52212c52915e6109210cc2510432118c397872b08e2131425d84b12eae10543838ae488c7149c231861309ba13a4a8646138a5214ac29384630a5a344c2708b75065a3362231c52b0a52184c67e86130a4e14ac294863919b2118c68e46398a4e18e444988790c261c9c295871f0a5232ec68e463984a2192c392871f0d55) (ReplayFast.packedGroup 6 0x286c2708a31026e0f0c1e486a711de511c429888f28be192c26646a7943616dc52543d586525bd21d9c3b31282290c4da8a410766283c1ea894111c613dc51f8ead092a3c621eac5b7147d0ece5218a410e8e038c09b83c307924c84519852b0d9a13343258a0f147e0ecca278ead0b6e54da1d9c3c5079219e433d946481c70ecc0718907128204f451f8ead148629043a3944f07860f141e48a0f0b6e4c8426684ef1466192c71e852b0d9a54dc33d89c081c7241c01183c300360f1cacd808d107a038c4788937117e25142db807f1f2e10a47d640e389ba1a9c1ea83c307924c8409e84cd01c6247c11484f6923f145c488483d89ba1a9c48383d507860f2448e894911d604f411380e309990f563a48747148d038e99083d5078a0f1c4ea820f01c617e42378a230c022582071d321107a24f4497864b01c613ec48f953713ba239c2db88d693bb03244b885b712bd13ee47580c912e9038e990883d13aa064c49e892f09f60e540f480af123e247450c8a2f11d6291c0a3807f092a1dc43c080e2923f008c00d808d2b3615a42ab85650abe0f1c33c890d11ba28b4504893b123d275611a8a5a929b0e2c640493d874213da497c52d0a56289a41ec6c70d9e1b344ea9629107a282c46f8a37147226f442fc5b7260113ee99083d5046a0f141e387af0ffa21d427d8193041e06a498e885f08d211c427b83b506f6273c4f08ca113b9217e4858147143913ee0f284f706ee0ed21eac02300360234acd852f07aa242450c8a171412235c50581470e8e19e42ff84830196089c366840710be4c744218821288a13ec2284407874e257a1eac3c5079224bc49d83d5080e24f44f1807f11ce253447549e3878a0f2448e8919129b16dc2799290927b0f141e484f31f41101e46f8a371222101c51c493b8ad2155c2b2855f0792243451788dd145a289c03f85b726c124be2b485570aca157c1e3889307aa243451788dd145a247e03f85b71f59224e1e183c5078e3e72353c90707860f24526894d027a133432584dd143628c452586790e9e16dc353889310f225e4a2e88ee920f148c48f821f149a247c52588ef120e13dc196967110025cc450d48ff819225b241ec3c7079223fa1d9ca3b0a420eca227c3c5079250e21d9c3b307860f2422793af11e1113e1d983c30792113c9d78948889f28ec3a583b30a7214a41e183c5078e0f244f187970f3220f442995d708e2133409e93cd127a4fac996850717fa24bc1068735127251ac26d844f2c1a24ea4f1c3b307860f141e494971c7a278c9d7822b07860f2449d81472a5e05caa4bc9c704560f0c1e484cd022a04f40b98145125551c64dc807f119928ee1d983c30792133409e8a3a920f0f141e48147028a241a51dc51f12990ece28e83b32642144451d49e3865a13da1d9c51d149a247c325894d09ee1d4411583c507920cb41d986ab2aea19ec48343b3912e201c28a83b32c720de44f14965878a0f244a98e3d12c94f361e283c90cf219ec9e64b718bfe2dc2a37c7590e9a290a3eec6350fb9275636786cd13a9513e1d3896ca8371d5c3104ead8c0225b2751c03d0b025b7c4424ccf891e333a04ac0950b9e0a223ffc7ff289d084e1098742940b139c4cb49ff8d120c724fdc7bd12b51f7607e834b05821f749b449f583520db24f8c3a507420cba4f6c23d0afa171ca3749e99d5a3a8a4e4c023003602324dac37f09ed0dc6162831d06361cd41b849898c0225d24adc59b2d1d24ce39a8710920f272471e8a3091ab1484289941a89ef525c502898913ea4f144f8893312b627ec30088d501920e9c01183c709ce13a426e89ff2b3627a4483953913da26d43a785b700fe089c0a384f71f592626a4b8a05278a14444f84933a8e2525c50293c513e2146414f893315622622a66c0c9297b08bc073549b815e039aa4bd49712664c8428b89f0a92f27ec4ad942b11a951c61e183c726d523fe48893eb11fd51964e08e3d145150e64668e3d11b94a2e47388d70b6e236423d80230786006c1e284a125163e7c1ea808d09c22372a0dc8bf2642237a9e8c74f28714f364958e3d12754f161e383c92a3d24f649e851b0a4228ca49ec9410a2624f24dac3c5079219ec33c89b51c7a27b29d7c13d09994dbe16282f2a68f120c065842d088a4f449a3972ca6c313cc7dd5337841a08140f2532183564cb298cc2db05e54c4e119812f03c94a1e16281c69e6751dc96d810d25f5049e0d2812703c905e60bc82f89d5b0dfca494ea3a92e524a35bc6b70ec13a7622a95169d2f1a4c1904e9389aa1332349c5a90d26384a744c445085a3b22280c501099939be2e885d30e8532fe1ca81e8995719942c84bb9acae32ac5dc837f197d32ae1bc8caa9cb730e4599832718a9390e95e8437256115eeb63857b227e15c489e4e2f98ee123454e4e298ed22b9a3bec77d20d21df482e877d086e41026f9d21f0872408a6e4c1bd01e2047a6dfc34b29be0a226c5c0bb173535f6117961e908319e40a384830bfe032c228884109a1354e247946c82c31a4c0b04d4da97a5232698c5ad04d24c4c1334d1d814e116420c4d159b7e11549738013002a530c1f74d138c562ad2688c0bb023533d622594c899d74f240724cd98cf25c2a66ac1451d5a1dda667c2210176502a65dc379279931a619393bc988f1ce4399871297e3))))) (q (q (q (ReplayFast.packedGroup 6 0x16c435c88e700221f4414080ff07ee0f5c8c490f1231a092c3158581288503fe0718697078a0f248c790f31a26464a008c52d077220ac13f82a7119a0044a13868109a6211440387a1069e4f2a008c52d01c61a5c1dc83c3078a1f143e187bd002221cc3d8819d04961e9c07f9137229a129c2bf8652919b18044ad83fb0f8a506c008887d033a0802415c3c31056256c1fb87bd21fe46bc3d888849057038c34b83c5079246cc8808d13236d1f461e183c522da0fdc8b744f589ee05344a48327136251c446689b912a6237427a882d092a271227ac22901c61e0497088552892270427189bb0a5a051c3b881a1033226f4990892a829b13dc193814d119a254c47889c10eb251c44dc879d288e1206971882c829b120446480e3064a120427383c9078e4fac46f80e30d120534477851311c512063e888d509ee0c9441580e3058a27fc12a8689029a08a41e483c727d623c4a3788eb090221449a484f512d2145447d892291d7038c344814d250e050c1e483c727d60f1471e892f1466290c475894111f704f441e48f189ce038a415c90707920f1471e899101c620ac42a88f0905720ac4c58453133923c62408a0490af095415947d191aa13dc19283c9078e4fac1e28e3d125e08a41d087d112a226444c6814710ae064c107877108d21e044784857878a0f2471e8991028e0f1c9f5892f01c623ec10a889304aa215a483c7571339215e1e483c727d6264c11483a1078a241c3ea88570f0e08040cd892711e2119c397899d2e4e4f544cb48f188e223c2483c907056523ee1e283c708de26742fc87370eae23ec3ea880505625c1413e837706e523ee1e383c508d211c43c388f1905a01fc4c547d181c60f141e39287042a23c407182c513fe0954943820d02861a240a683c9078e4fac1e28e3d125e08a44b08a1f144a23ac49c838b06da09f415787d1107a1e6408a817100fe281a475c3a10336544a46ac4f7064e0c9407188dd0d1223ac46a814d119123ae06283c5078e0324065895111e2258246ac8d511dd236646180d111b1235646e80c5064a0f141e388d51186232447588f1ac7a11ba475c0e301a2139c51048dd92a6032446648938d120c823cec4930f391b2636586c90a9d1d9e33d83290d551ab639a87128d4f4104218926a89ff56d49c6926f0866411227dc2271761101eabf9247085248da1eac76701090e4e114967082830ca499a40e389ee05040718a41072623aa071c0e309f6101c36e814106ee0f5448e88eb044e1d7438a8713143217943368489148e59544c493bc89f705041ea891d11d6089c4ba8a4714324f2c24a807f100a1e1c41644078282038c9c289e104150f5627b814111d613a45208393943224f43ac968510aa21e49708231148e566c4c496b50c4213ec07480e7086601d41fe88928283101c27086a7072605040718a09128a0f5446e8d7d10b6201c27b833d278e0ddc4c8866d2b810f560a086a70726101c2708a09137625141ea84f6880f0f141e488f11c7a1a9c1c980e3278a0f1cacd86ad2eba1d4429480230786006c1e2808d08ea23ec9458f9f10a208bc4848a171416101c4dc8a071052051433d85ff01961dc427f87ae8d5b1ab427b48ff842a11ba47dd5d71afa22ea356c471078a0f244788e3d0d4e0e4c4e383c5079238f43a883c32d0a214c44786ad0c96133408a88ff11f6246438d890891ff08c41e283c91c7a1d449d88143028a136c48f86732b991ab635586ad0cf6247a478c1410d4e0e4c07193c50a22289a353c5650abe050427485570ad213744868a09145a16dc4e480e309d21374504959b278a0f1c46e893b00fe3eb21c9c14101c628a42708915078a0f2471e89c1065605149e28a3311c6089c1c987971876283a1c9c8e311fe14aca2787e30ee21a9cacf81a1056a0e4c4ec414181c6050427488f11222265a478c8f101c64f1428888de91e31d44478944710a6223c0718141122223c43a884e907860f141e4959b09463e7c0c384cd0c96517c2db899c92230f0c1e4866d026e1332478c0e30f3a235c6be885525c2257c27b95ab017624dc4f0898a8f3b235c24b8a16828305043ce88f101c64f1428c89108d4f2504a2788e3033623fc3b841418f3a05043cc88010d4e13dc3a9832d076d05060718141028e13dc33683c307920cb4a97890e92930e8c1d389568edf15cc3b788908283051c3ce8679005a006c0a08927043e25241e183c9099a192c4c58951117e26724a4c0e308e2278c4cb89490c9613dcb2a88c913161d4c03f95fa8f3b038c4f088f92caa1e7423893fb132e278e464849713391e760a380e313c2262c3ce941f11911e764c5879b0f3a21e444a899d0e9e5cda4f0c3c3079219b49d749dd8542275626481e8936b180447a49ad87360a840f44949805a0f0c00d83c927f6593a45fc74f2de51a9e10f8227117d038e35380e31359251624988dc927b124c475491f937216dc4e246a78ad2155c07186710d4e13a44cb891f0a42249a48fc3c3079204c426649078c022672353c0e311f213dc07186a7120e265a353c0e304160cb43a385690aae19c426e898b13221a9c3ce889519b22672353c3c30792133426e81150d4e2642483c5130a42264c99089268d4f051c48743b3845e4d52071c0e309d20ecc28e86a6907b0e2416282f08d4f0ecc526875101c6) (ReplayFast.packedGroup 6 0x232601b96f08c7718ec1c7837f1249230e1a082f08e6309241228730918306cc73c48bb96fe27cc1158902915f08ccb8448ab8c6a53746a7489f84920914123836f06da1cd4b0748778bca0a9242bc5e52df520ae14088aa903715642b382470bee1faeb3b82a48fbf050c18d435386a61eba3e2c67328d51f0e2d8827a8f4f19b4a4f479d86ae0c1c184931c8eeb215403a93c08e3b24fc1bc89d68dff234c467837911791a1e11696708c7726144d4837b12fd070e1168b7080571bfc31d871d12420e6c0158249064a1a1a015c6ff0c761c74490839b12de15ac015855900321dd44b5875d038613749cc811525ce4f4a3bac96f12b208c410c88c08387256427384e909ba25cc479895d12c616dc0e1471d8c76253c1cb863b0dfe147c28c896b2ed6259a31dc9770c76148c490463b929e1bfc12483950c751bfe4ac871d12ee1bfc1bf837b12420e3c4aa46ff92de1c744a789770c9625643ab877512420e3c1ca89550bde1b3c37f889f100e3c6c1248325027a0bc23bac71d0a4625da398c33f13fd0e3e1248247071e27d238ec66d129d1a1e179894e8c7704f417b45bd8ea650ea2dac23503c5120624094488a9f19ec0a287990fca223c0b987770d560454a20440f84ba152c15e416f8c5a0fdc2cd857f00720eec02b823f05fa256c3e287c325d2206c3bc87df0a9e54d475880832ae20af4301840f08f2032c0b78169033a20ba2b4c4d507191596a2895672c19157e05193e48aaf341c5e8851b19f9143e34993da89ef165c2bb85bc89eb1a1c2d7440d8b3618ea1e3c37d18b10f1681781cb215d0f0e112822304422b1207fc2230442234a071c7571ec100b60168f8107fa48d2016c3f707ea3e22011c2292e56243a00dc57f0799004607f80e309ea0f0c0088495003613b445d401b81fe12441e34011881a13d4008802d01c6008c00d84eb01190f0e27a840d078a03fc07184e707860f1e24a88e287870594011801b07850f160b284f5081a03fc011801b09220f0e008808d0059004600880e307860f1403a8f9f0d860f1c1fb920089eb03fc00880e309ce283c46b822f043213da271c3fd23f9114e13a8f9e81ff114c50b80ff002227144738c3b0f32214c4788a3f289213da229c4f7142e038c48c88e709da28fc2498452894f408c1fa901a805b004407183c3078a3e7c3618f75005a3dda229c01107931d64a0943c780220f0c1e291fd0802482a07fc8e701fe24641e283c91c7a28b40a384f7002223c451f875927ee285a1dccf7707ea3dea0a6c3f70806483a016c3f31ef1004607184eb0046006c04684f7002224643ab814d078e16c447a88bb092a261ca2e802d122a21f41dc890a878f05341e183c5081a3e7a016c01111ea24644da84f70eae053419280e30ad200b41e183c5078e188443a887f2692201c45d9735113a4d9cb82825504fa0ddc2068fb508ce11a435c8737041e08541b98893263223e2206c0e307af139c25143b98196038c271814d002215a42ab85650abe208422984ed1219071e300840d2d690536008890901ff13ac071407d8c02215a014c75b2d4100460a683c50792252427a8e3d002200a44e788d712be282407f8227019214b40a387710f0223c4507879d01d100a600883c5079213d417d8029029a159414880230036059404680e307720f0c1e3807d0d7209b40e38f4b1f2a3e3c7c88f551e763e6c11f805f0b36097431585cf0b021dd20e3c3c5038e3e9c7a48f5107ae256a0e3c0e30d2e0f141e4857f038e194c2a5862b1e9a3e847a1805f04ba0f5e5cc9526838f220444487bd0f765494798895b1e7901f60b280e309ea1a240a683250ad200b403e81c705b2199c1e283c30046006c0468f9f01c61b143af84a280fb0f141e18023003605940468f9f01c613d43448325042a01f41eb86c480fb008c00d8165011a01f400880e309ea05344a4866702860f141e18f9f08e20f2471e814d064a038c2b4802d05b227fc12a84f7045223244c18991019220b4296878125c24d243b88803055e0acc1a7871c889f1fac3d9407d802213d40a6832512ae254446180e30d120f14011801b02ca02341e1897109ee125403e8f9f0d62113c0e384a70d8a1d6c3af897912da0decb529448894f038c34b83c3078a198c172897906f65b42227c0e3042a38641ebc0e30ebe1cc4250407d8eae0bec4b2814701c60f141e383c90b6209b435c9359112627fc4b0820d042a0ad423785f90e6e1884287887710ea25a43cc87ef2d66523c99940118022230c03f895e8023004427a80230036059404683d700fe00a40a685650522239c30082fb089e14b445788d100f201f40b4816f12920c941dc83c3078a0f243d3828104fe09b47d186b109ee1d5c464824b0f625cf43b1882b0c425ad41fe84030b6a5314253925e9057038c1e283c710fa21fc1008807018a23649e5846f06f65a8c47747d18e6e1c4a3d3c26d07860f149dc91a48d03100c8da43d7802209540b4816f078a0f2427a8e3d029a25244e788d7141214b450b80c90c020acc3ea820101ff06840cc8a0b264224da008c0e30046006c0b2808d064a004403f895f04f616c450b898709ce283a008c14d01c60c9427a89ff056a05a40b7816d05f600a42b282911292008c00d8165011a0ee41e183c911a2113c45788d7118601f403c827b09ee)) (q (ReplayFast.packedGroup 6 0xe9c122871d0a52052c3ac823b125a24a44a183510c020aacb05885110b61ebc40386732c664cd2155c4970dfd095e015860104ad08ee1248247033a4e5c070871d0eb2052c015837913b6180411d82578bca122c9dd423b8492091c0ce939701c20de4b80897e81c31c84070823b0a3e24a211dc0e10492091c0ce93970476147c496423b81c2052c29482c300560e9c1248245047645c41aa82570c020aac4fb93c7100a08040a282ff061745e44cc8341122d095e1248245047645c4161835706aa00ac070814b0a520e9c12b82b302921f543e9820106161ca212bc0e10f8a00aa11dc2c3005603840a582a704761efc31d93c7100a0924883802b04ae052c29483a70402051418191bd0786179413b8275238e3d8c2bb881b28ad0f0e12387ea847700ac15382a90a520e9c1aa81490f39052e1188225126105263ac875513ed038639089bf058600ac1248247033a4e5c4eb827f127e1f7c0cc88b500560e9c11d89f311c20f0c51e8cbb0192519c40281b3092a1e8c3c3820103a203840a2814b029200d41ea47df81762382390c72111c21c844f9893f0492091c0ce939713ae0b0c0158245017659dc7fb82a9147a07d465d4599833a00ac1d38249048a08040a185988e431c8431dc249048e06749cb882b0eb207dc3ef848d27c602ec223863a9057272c0cc8930903712343ac93e3017618ea3efc7df033222f23efc249048e06749cb88ce8e4300ac39087c58192147c45e463b846218ec01547218e42179401587bf0462147c31dc63b12851efe28f89308e431cc42948249048a05840ce802b074e268c38b8323063a033c3258143064a22ec3b887fd111a4f1c4f5957513f918ee300848b1e2116664d1832286eb067412481ec861b00ac06483a7049209147fb900b060e3122161c2c3061a27cc49f802b11c228f49b3934b19750c360158247061a234c49889f7019208843aa9367092e1f549a4878710ea039c42b946c861b00ac12382310a3e22f44a180c90c024d9c24b87d526921e1c43a80e710ae5ad2161c249048e06749cb802b125a275c4e58225119e03244ed860126ce125c3ea838f0f0e4f1c0e780e683db19b4179419d833a07b452488ed140200ac3008757064a08b40fa83b6833b07b41ba819d045a08a445c8341118906761ba874d03da0c941248247076e067436387210d9e0dbc4ed88cf03eb123c1c7419d86ea1d340f68325076e09dc13a819d067a0d044bd82c303ea2312161c02b0c0226620fac9990ffa1d3401583a7071e06cc3d787df061906761ba874d03da0c941db87fd005606740fa859905861804192863b076d0b0e16189c28c7700ac06487fd100a0e9c1248245071e06cc24a87af040219cc0a18323136d16660158249048a2394465860102c2227c39888db119e58bc47441f586ea1d340f68325076e0674400880503ea0c4445c88c50686153c4744311876e1ff401583a706220e3c0d9830d0f5d0c4601580c9076e20141d38917028a08040d9943b03f301fc50941f580560e9c393860111ca245c06481450401067640087e506ea07b413a83250056092412381f503260db40fc87230c02276c45b837b033a067c16189c306220aa487e88c91ea50b0e19b899883f30924123819306da07e40fb87fd26920dd43a681ed04ee09d401583a705660ac43d7859910361f1434186790cfa18ec16187bf06aa3d8ca138b9910551efe4d7873113bd0b0e1248f39220e509c3df82c28c770dec31d8337135d0b0e1aa80f9058520ae01b824a8f8b1ff49a481f700560ac4124824703260db446d89d114561f141c7481b8ffa4d240fb802b056202641598249048e064c1b6881b1162233c1bd819d06aa441c4648f629037092412281610ffa4d240fb802b05660e9c3a681f90f5e1664123819306da1f7c4e189db122e19ec184837b220e3d8c8e3803700fe505a3efc7fd269207dc01582b10492091c0c9836d071e12544e687c586f60d547b191c701be185c80582a123910e3e4018879100a1e1c01582472d6a215cad5437583da00ac124824711a627dc3008749071e0dd40c9836d139606640d0893113de20ac15289a50bca27cc24b93ba86eb07b41c789f70e9200ac30088d301920dd41d38249048a1f144d981610e620cf44f589fd120614b433c814726391f160f689f70e92234c4c283410686240c4fe885f13c91b3648184e913e50e3e469822712060d044c241ed903607b44c243758d8e1b34367837483db0e3c0f6881b0056092412282470e9a18ec462898f133208b4b82852d0c0220143fe93490fbe064c46c836d063a1f144bf47df8056231406483a70492091446a87df04010e3e40d89a883db206c4d48249103609140b088d111ae0e3c0f6874d0c760ed43fe88d9a6920924123819306da00ac1d388c512f626644bf93670c021b3c1aa87af113a0c148de48d7849209144d4863b1c82385c72c82fd12f50e3e40d89a911a209241228161103618ec1c7822327ae20143fe934911ab00ac1d38249118a25ec4cc80c90c0208041598307060646f21c7c81b11a218ec3a68249048a058401588c512f6266449297050c020e3c3fe830d28d625fa468c81b13090c363fe9349100a0e9c064822d113a0c3410048cd864e0ca448d482b8e9200ac05793fc90370924178813d10350d7e1ae882b06bd) (q (ReplayFast.packedGroup 6 0xbfc4c240f7891e00ac30080c9074e092412293490ee2227418380f713665464398831b13ca27f4192963685570384294852b13e626944f7405d891e00ac064819d015e0a8407387810fde0aac2f6830b00ba14a429589f3061a27ba185c23b01fe03840ce8249266627bc99d92dd088212fc8e2405d805618049a4889d26ce1fbc45980c9047603fc1d3835506ae1dc402e830706be26cc3d7814b0eaa27ca155c02b0c02123c06480e70f024d2444e9367047603fc1d382491cfe472418583550e9e1dc44fe830705550c2e247930a8477091c124819d272e08ec057802b119e032407f89db091e519c4e5423b8492091c0ce9397119e03fc01582a50bca276c300848f2e32272a0f6d1d5088e40320e8c1e903ce4b4459a936a829700ac06480e1033a0e9c124824527f611c44d1963b189103fe070819d03a24fec238814b01fe00ac1248245118a26641168601071e59c419281ed12f61cc49ca820b2cc223da0f6c327065223dc276820a83a303fc4ca88c5029226620a5c0ff13090526117802b0c02032412384972e4e5ab442a85e525c2526c15240ff81c20924123819d272e00ac1d38021048a00640a581d11396234c4fb80c90c0203fc17f8149120627f411a875d044e1d3c50689ef0a56068436a95d913660cdc18741d181c209240ce802b03a203fc17f891b285e23a452282270c020e3cb38832503d907460a587530492091407f81d1047622e4114832d2ce22004447854f1196058419b88db24b60bca11dc1d10476123c185423b81fe0c441168697065a233411d8912862303840ce8021048a00649fd847106160c94187c08d04f50c2e116802b0c020e3cb3841d181fe1d4c070819d005609144728917019208b419681d1076e4fec40084710a9e16f44e18075066e09ea11dc249048a08ec45c88cb065a058423f88da847700ac30082450192125c1c79335064a09ec3ba972682930bfc07f88bb0492091c0ce939713e6272c469890313fa052424b82c3047626ca17fc19d0492198c1a182f28587575c195854f10a508ee4f98497005603242948601074e092412281610e6227acb9389fd265619e41a9885083a328f40ce824903da03fc48b82310eb20c9499a880106860cdc522854f138503fe0708249025e230a070c0e101fe052c49240ff81c222f407f802b12861804498822d27960e3c24a893481ff03844928249048e06749cb80e1125a22f44988943047624a407f827506e903fe3ab802b0c0208b4122827b064a0d04a168351069e0c42070c02b01c223941248247033a4e5c46781990dfe234c07f8cbb100a1e8c16182ff022a074405782a50bca10f49f042ff84925b940ce42c381c223120a5c27706e9050611b854281c300ac1618141044203240ce80e10492091c9cb83a7048a052c0b0830b05fe276c51581990a5a0ebc3b887fd061d0ebe124824502c228ac0a384e9122d0bfe124802b044203240ce875d048e4e5c1d386010eae4f2c40087fd05fe223c9a49367113a0ebc3b881930332274c36d92fb09761c4a1d7c02b0c020924122816105f6091c0ce9397074e050c18d8323064a19cc34487af07860ebc4ef43c384920d5c883827704ea471c7b1943d173252ea1d7c249048e06749cb83ae86170924122814b02c200ac1618141044203240ce8247272e0e9c295819b061618043ab93cb100220143fe888f0402050c18d8323064a19cc34487af0daa277c1d7c9d119b22732185c02b01920924122830b061f5c141d78753064a27fc522430b849209140b08a2b0a5600ac1d388050402050c0a3831b067a245a0a5c02b0586050411080c901c20924123819d272e0e9c12283c3029614ac0cd83d513b6270c52286d50ea60ca433d9705100a0c3c1008145060e0c2a1eac19b0a5600ac11080c90492091c0ce9397074e4f2c402820107aa26bc0a284e911f90f56015860127961ff49a4889d26ce1fbc3ab852b01920e9c999879d071e12544db414b87860b0c0a080e107aa1d5c0a543d5833a1d744e18a45146a1d4c194867b0db65c1438988010c96223c35543c389ce0382186c75d26810bfe015860103660e3a161c141044200ac064819d01c21d741248247272e20ac4fb82c305421c5c38a89a30c961b1c36d89ef0a560bfc4d9830d0cc227f2186c9ef0a5600ac30083a70e9e5764274890285ff092412281610b321cc418e89eb112a27f419293d0858708840158247054a179466780bb091e1c7c3a7830d13fa0aae39889b2829700ac1238ccf2cee21da0a0c14b06f20924123819d272e050401589f706ea0d0c4fe874f04af19b438b85e5199d08ee0ce82490475052e1248247033a4e5c0a0814b135e08ee19b81ec82970924123819d272e272c0a588fd064e276c01582210c0207d4b38414b89d203820a0c97f06f22612070c0e10f7e27ca070c0e10492091c0ce93970e3a052c3ac8141054a147c12b894282830924123819d272e038438e823b00560aac1bc89db12fe180437f82a1092e0e3c0a096f913bd0aae0708249048e06749cb89250056250c300871d055608ec37f82a1071e0504b7c894684770b0c11d89f2858708ec4fb823b01c20924123819d272e26cc4c286ff049209140b089eb048e06749cb882b0eaa00ac1d380c9092e4cac19b9395120508ee07082c30492091c0ce93970056) (ReplayFast.packedGroup 6 0x48fc2018f8292cf100c78249658b1a52a22f6c6850bd9258e01a956292c313641f6418ba262100c79c417f831605fc10d495f80ae165c978495d8926314a4acc181031a086a4abcc0b163a0cb460f49558e4a086a4a9c105005d2546a3b82d502b224fa4a7c3a9059623f4017494b954a2b5c1948abc92930ca41054947839a1bf45d4494585f627ea4a1c2fb12b5041e6468ca3020d25066698327193924fe44983210b3e170a49ec6fd0df64aea49dc6f70c7124e6a2a8e34926f331c1948c92926b18aca3e49319986120c66446418c820b5a497d15d0dfa44b21cec7430e1e0ea41ce492d9fbe072c837492b8a42144c5e74925836206b40174183809a05ec0c188fd124a030c0e988f2925302ac20e4927840e4fc2446c88d2bad1b8e20a86e32e8e11ba492c02b11fa013409680c292471d0c0379590924301b4034821a923f083c9a692d10c1611b248ec05907fa24721e7c03b079d24760b680350109246e2bf93ac9233012448849178152086a38dc3370e35106620d84190bba142a48ac21b0e4a244224fc57d049901be24f806e8b4b127c2d2468b893e1a2a489c49f26c9244624f95c8921b127c73745cb893e172a485c49f25ed242624f8baa920f127cac14903893e5c7247ec49f2c89190e24f86428c63127c31848fb893e596a47cc49f258d23de24f95a28c83127c32048f5893e50da085c49f021518ee24f863a91e7127c99445a7893e169a2f6c49f0bd923c624f92f88203127c0804743893e1d0a10dc49f043523be7c884431e1523b624f86432b8523ae24f81d32b9123a624f806f07dd239e2b995410ca506ee07881bb023d18fe31f826e8cfb168470a44a5894a19f4268428783920a1a45cc62b117123963d9876929b1238e01b941691c318aca6248dfaba6256a46ec617298d236e01b80570109236601f83cc91af004c63c48d598a2314c2898c5891a7100c9f948d186563ac2467d4a52abd233617e88c691970bf44ad48ab869622aa20fd505083d23162c096c0918700dc31c47f3804a12da29bc8c317ad14ce02094168a631bdca99449f893e14c4467843108464c1c466449f893e14c629985370fe6231420b449f8a6214dc24f88ca919f14c429b849f11963af421e82a11b3123361508d9e9197232c21d842f1d79232e76684231dbd23162a985330a6e4d3c20c88c5002a4b9a462c8c51d42111c6c748c58882110c6d748c397662ef21ecc3d9160a0dec583414f8d06053a45ec62d0af21be42e4865511021f243ec8dbe917705b457748b98b064e92459c2db05ae0b742eb48af8a3a145c638402b804e00ac45788ed072e2312457c02b004e22e41ca8397115e252c4598a48917300ac01389a90736261449288b3133122be0138397140100ae013802b118a0e5429188bc8057009c015848f13320e5429189428057009c1bb802b115e26641ca894313ee02ec3a693e6915f1bac457802b0c02009c1bb942b0bde5c6449848af804e0e5445748b7900621e445ac7490bde354a459c757004e0ddc015848f01764f9a458c44728d922be0158601004e0ddc4d489850bde5c62456c60101c501be037958e913f37a420e85dd0e292256119938103c1223642d88072e4921de06a802e90bf07ec0bb4857873206ac989482b872e5c0240dc1ab115d1a2e2ea858d0b424b9c009801507de0fc420e84610d161b7c3a185c30eb6149a3f5c58117e23aa23f4c001001204723efc5610b461684039802e8f8b1cec39786c48f7f08f456e47a3844e01fc3bad37719411cc61cd81e88b4b1694b8f401180225a0a075c01101d518be008862e8963004425846df80221b7a345c0110d1506be00881ae80b7004402d472580224f7a342c0110d091c8600893ec8e3f00449bc471d8022596238dc0112b191bfe00893ee8dab0044b1f46cd802255e2355c0112add0b1e00882c6825b0044096463b80222e9a2f6c01126b5166600888ac8adb00449a2456b80224b7a0a8c01102a1056e008815a805f00440174567802215b215bc2b70ec512feac48f4486770924122833b13fd11fe11496dc8427084410943d58e924ff21e1c22d076d0ebe300941a871f11c43fd437580e234c21afc6db0e1d0866118821886af161cb7740ff8ad603fa1a9c7592d090afe2c182be862308c4392430b81465d8a17fc1b31bad0b460d98e90855706cc6b0424783663b6211dc1b31c0107e60d98d9c83eb06cc76e41d183663aea0cec1b31da905d60d98ee2829706cc69b4149874a576207fc68d05a103de3a9871a81c356a4ac240b9874a1fa202ec2750635009e07f805d11ca234c01388e109165aa2013c01100560174472860111a603fc070819d0ad615642b38561046a1d749fd8a0d08e2009c27488b904523c442f2957f276a074202ec23b01c2067402e80b901ee08d43ae8a0d146a14ac0d084e901c2067405c80f727f611c4116802b01920e9c48b814903d202bc150814b283a31220a4c917022a05242738a4482931d4c19681f902e903de11680ff147a1234b5340b9845a03fc015860103ea4f2a02ec9f700ba08bc11386cc80bb017405c814913e502e600882ab048e0a942f2848f0056032411d80ff01c215ac2ac85670ac208d44d292d503d2079c4f78027098e064c17f887d10ea1e1c3f780e701725b3c07b933285ff00ac6a9874f13fa)))) (q (q (ReplayFast.packedGroup 6 0x2efa70cd46918c9071e62e8c4d17ea31840e38c5a92fb4ce41c7c38f12f935862bb8597298d108e2118e191ac13ab65db8bb9092e29aa750c58125813a4e30b913c884310e421042b9ab720ae2748c617225939e60e781cd1f9939be5dd8bc69cb30b24b4649d78e0e1c044eb4e418ec2243270cc44320a131a61068c689c2f010449d4e018dbe142a6f9c1dd03ae086a4f1c73b13c52d862a893a891370b6444d8906821304245b04dd7a46e1bdc91c4d378e02169c2cc46c58e7a1ccc36249c3a5a634dc214901c938327044e18433088a42ea6d7cc5f079231326cfc5d90839367697587892e590ae689d82b91fd136663e2846c9373198457245d98bb226e26c7d4b5083935f6951842d20c1358681e843124cd319e633848f08ee2a52633ca9d08f2319a1f9c3f3219533569398cd5253d354e196820a8f5315443d44d519b0a11147344d37a5a6406265cc045197134c67f9844722e9349e28f8bd699fb46142188ff88d0b1d6c3424ce19a122d9ca848cca99bf1154a6195b299b31d6c38949d78756275a66ac42d20b9334ea938cb90495330e3a78cce86cf0d9c65dd4d105b528a601f8a28997300f40208fcc995353fc66f8e3489f3024c27c4ca386fe329a64ec6cd08d9325e8f991f707ea47c2649c68d0e412dd62b18b749923324421484311fc532467f38443227131a610281e0838f11dc0e34b3d845231a202dc02700b51d9e24a9716837700ec0dd463f8c8e18fa371c7530ecd1b863708b3c8c17182c3714c8d8c7a55b2645c483278528ce3228a3298f300ac01745a784aa169a575c03515d531c61d28cd498d318046344c4584825cf261fc3a52bd90b1eb1382c68a67165c2994c3b9be64812601c5d710c51206249848097fb31ec629837f17452fc618f96270ad52ece21e843520512eae5e885231a0d2dc65b884350876481a5d3c31b064209243464721ac4e1c825ccc62b0fd52dfe6868b69065a33325b8d221088248025a3d6e7087a40625a0c32d06522d1a4d9cb4113652d8e6298b31064e30da259cc9316c60c9c663415b8b3e1684277815b09b612cc3ef4b61821a086a59ec2cd06dd2cd622084431b552c8e26482f2963b314cabe8c4486db0b2c1b648ef886223ba4f0c9e105ed0f1e1e38c3e95df38d4547938295bb0de465c4a8d973a31341bf8c6494b72ebc1bf8c86949b003c22187728a6b14d43a14a4b84561d441bb82c294930734a8d4a478df23ee2522c223076d290e39b871494830fe47d34a3f8ea60ec2092c133024a00ba51ec447204d28eea5092ca8b4f0a6c2d349ed8b4a276a2eec3bf13d914063a186430a02177251cc57312bd24ae1fe8f408aaf155c4958bd70a2a340251bc4cf2a5506be0d78508946b3ff44638ff294670dac08682da94630dcc0d6864106dd28be2648772917340a481b903111723f82516cfe1087a44b2515c1af12511086210905488ff051423f4423887a108c21a903a9453010c7e3468f8d1e16ba513c2e52ad12896946927507ea4ada511c4051e7928861fc83fb1e89287eafb8a1f252e10147d24a1f87f20fec7e048bb806a22ea2eec5dd0dd1287602c8057230110361de840c9437163c973496180de258410d4a19a46e3e2c2019254942f131c17c4a1387b22c4a507c4d5096d2836039872494170bec34a4a07940e2d9c59e832916a5282632282f2940f534c193832d192d28165b48b090a362d82488c01512211abe3a786ae940315fc2c1965322d527fe2c38703120527f60cd8ca893f705b409049f78dc21b94317412b825600ba4f1c73513c51f8690e91c1242a488caa687e12a2127ce9038f7d07ee48424f7d2010d4649da4f5c4291d8927964ac881e8b5716ac362868904cd278e2f1868c93c352b426640e181c2584cb0a914882c700740b149df97c2349a4edc06f07e1106620c936a93b353c416b49d78d1a1d0a4e8c9d11e12100c82549d39fd24fcc81e49d1a07241041fe8f06939f040431d45358a6a1a3c2b349cd952229441938a8c92f725ec67449b3991626cc67048e78d46239a4e5c22b14a9042e29f84dd021527263728566938f413c82283f71e29271687390c108063cb24e1d66d21ad27067e68fd708563f3a1f7c5a507dd26fe4df90bf1e560fdc86549bf937e100c1fa8f22937f3c841fe90b8937b1a8c94783fd1f7126ee7bc921f07fa482a346c6910d1a159a4dcc5dd0e8526de97f95d0936b1d3c3a88d028e17445c89083f52231172e823903d07ea41720b1c02502c5042e10d85cb02c6042c26647058e0a1c2c3a14967a066259c81449b386562d624d8cf7323e20fdc8f949af9e0640641fb901a9353300c1938b2293232644817499d8d4648e24ccc00f1aa2100c73e4997846a3a4c27746bb8d765b8c92683f5247926569cf811e932746c48dc498fabde571c7cc83f51f491a068d2898f0d023d5a4c7c3f507ee3d724b4c98f1f1225a47c3498f931e48fc1fd924c931f25a44c749918862490a4b4c3f9080a3e0a342c6850d8900b601689692459263e1fe923c931b586480f498b8e261cd44c4c5af0ad9261696b905693072aac1938ac692ff1a24362497b99220cac5af49798eb61c424bbc4df071925d67a3915d080a459a4b9c20f12e3081c0f2496f8e6a1cac362496dac0e25b479d8405227925b61ff84011e8925ae2cb918092d3) (ReplayFast.packedGroup 6 0x4dd457a833713c212f416f89d3086a10f494b904504ca40324e9c9d312da06c46b382650c7247824e9d1b113a6307c0e78bbd17a646bc5c54af5868e0c8c96d8f9d0999025613b826904ea0a7c1508325012a0cdc1a08fa92d560c4457a9431076e20045798435087a4a5c7fc8f07236e556caa8854f091e32527d4c095068209dc00886eb04ea0a7c1508f5b89de2ac47ad8f9f12da06c426a8d6704ca18e426682df23c13d6e7b991b1039e274a04ac27704d2004413a8297053e0a841928e2f0d5a1bac2f28daf2d7e25b4b0b8d67236e4b2c3d887b70f9221cc04a81b104ca19543128f5b05aa110c8e84f5b819e13bc945816126a61cc20d8d2b924ee100c7dc40959eb60d242eb944d036202543688fa924cd4a5e21e84351fc54a4696593f30f6248d48bf966b1f014a2e586849892231fc421140118be617d414f8027002219b432e84a309d20d1c4eb86cd09391f4639787d084cb359c2c092cb28f62312008c275053e0a8413b8011094614fc29e84dd0e261cdc39c86dd0db61b5c945849d096e13347ce84a305420a7c13a8277002214fc29e84dd0e261cdc39c86db0dae13a4945849d096e13341a391f30dd60a5c1328e5908b2244436844b7897a23b425b845d01da1ac401689d1137e46dca8e528b853e128c29e87130db61cdc8f986ad09ba004413b86eb04ea0a5c1508faf097a0b7c13485af093a115472cce59234a1edc3fc887319224a1c0e7843108860e148e7834b234d4a1e81f842920a633dc82c4e59a30a259a48ac1091211099601381e925aa4b3c09d944b04ca2452008c01108e217941928c3499fb314c2888c5091df0f2463b917917f122e6b35880a8c933f849f99028893359a458e83c92d5a18045f9401180220a7c14b85d7272e513436e959905be083c36887131f5e1334397853d09aa1262008c29f00221b5c35686491cb22782324c4bd05be1922008c27708e21bac13a829f004e0a842f283250022164c251853d09d2137455886ad0e261b6c7d784bd04d20cdc60f8989093a115445c91a519221ec43db87b3236e4fcc3de88730ed233f4353903f039e23bcaa485bb177a46be30091ae9f5f3ebc17b48b9a30a22e2356c72d0d5949f60e4907ca4df19eca85468fa73a1fc21f2c3e50d1d49a62d38010986b2fd46308a93186a3132932c60127b92cb6596925f98c2123c549525b844e5b6a91fc0fd19c3024c4644c1f983e34243008ce0a43f2d745c2837f162146beac08753076e4ef44008c950a9e2d927d4cfa907fe10047d64fa9a53e100c7d447dda4fa49bc8eb87dd235d48668e78d4f24d1482e06f8d44a3ff49ac213904087770eec1e09270a3ef165c1284c35845a45e2596cb2d17ea31846268b3d186947ce01385f5239315b438951c7a8024b6432294349313009c2fa898886d7086c1b58eba93131c4c39b8988a37b2a7c1c951b98e5659ea81fd029208a33dc81f51b7857e16042bb928089072b64685848319e546d656c848f1a1546ce6668c211a16326459e8b68a36344b49f99230a34b32446b39527259615dc353501da03a2ecc2219230a31f58d4b064add95ba33328c4d30f2b3946162188443245d46065948b3706f62caa8bcc601277945c64578c7aa2df06ac284514983d24dcca9f41f3874e07ca89cc0bb01c9236615f88d8a26f4bd44ad51078cba1c042d28010a2030bdc2668c0313c143f601f8fe88a6b1cd439d873d0a6924a62ea89289cdf41c40e58fe09c5f39bc71750f3aa2e108a85dc0ad06d20a42828c13126f9412e55c837914ed348e1968d22825b04b49be47c18f8240be7cc84471e0d3e8e0988fa311291dae3b596d324ca0ff49404937926e3412811cd5f08063b5a80ed029086a40ba805cbaf06522f527f9c4c90e2d3f0620a868c9f6b082c6298329186d23a622e88e89f4f3ed41ca8fa69f6b04bc7d14fa7825e22527d1c0c1017e05449be4917814a245a7d0c20b186a0ca46264f9d820a241a7cbc6a30ae622ea641c32b1905138e4c783eb888e27421dcc3eb07da156c6de414d89c605341dc4a0d83ce4b3c506495d92ba2a427cac01f01ae04227c7c46b1a4a03541f84f8980fe08bc9aa95d092d716544b543e78dfa1bec915415f82be0f9a504ca0916a13e0e626965104150f9e06a83e69ef359f45484bad95ae0cb452b4b0396062eb4583832b178d138e90284e31ee93dce5848bbd17a222345ea4f6387864f24ad54f618d1a59d2785cf0b088611048124f5da59a40a422392369eaf082c629832d16613d461e080f515d53c6e7a884411e353d4e09481d300de00ba7a8d207085248627a6c4bd09760be40f54f4bab320dbc1658373005e083410780729e7b53b4b164f318cba19a42b34f23818202fc3904f1b885e47fa78cc8fd01853c2e903844720312eee146968696a30bcca6582f895df0a4c5774a13a442111c80f43d987b2284c5af837916a12ed65dd8bb4889f0cd422792ca8b5351cc2d44f09a7e647c2771c5a108dd3b7e34683208b5337b41f595970b520c8276ec7430b4a1a5276cc68d06393b560e4811a8caf042416d46518cae151c3284ecdaac2046a095c13f02553af630096ac9d77042416c4b47968e5b9c9004e6f891e122c54d4d258d9a119a5edcfef039241fa5dfd4311a492ed67378caf06fa33a22b2ca131cde15945da8bdb06f6)) (q (ReplayFast.packedGroup 6 0x28c41508791052e179419283c5096e13ac4278b0d0dba126225bc3250d7a12da1e2cd8b249e492c857912d078a1604a9946bd8bae2e8435e479189160d0c518829f00221e443b084b905ee16342f283250bee2dd4973977317ee005c16d83a91c8219cc69489df0d5e155a3c8c29f1462004425182a104ee12e479c829f002216349738017002a17cc37584a3052e0a8420e88d91b160bdc19b8e590f2222cc07a862520b6456495a97670b02528a79cc6eb1322362c72c81cd0f2203d482d843125393c1e2c683d0988714745d44a31898e004238cc5d307521c645188bf787560c544864b9f989e2fdc6368c4327c22e7a5d0c5110a3e2e82766c973018528ae1078a2b08d1070e0e18a95952a5c6caf94a95952a11ec54e4cdd8a32148c66e4e419c8217da751c1cb2c41362e6c5803b00823fa26c5d079007a3f423c8ce59023e1e443db824b1b16457c2b9915a9cb3438483c863921b5362e6c5824d1fd200ec83c4d8b849644b47f4907922b25b348af4d638eba4722690c5231611122e579848a91b323641e24c43988655ec6274ce1a0962b220edcba50a4631fa0eac1db03aa23ca651c53d0ec10fce1ff83f2857f46dc15f91410ae644f256fc48708e6122456f4c91839636d2620c0d308d930d65398a6d149e19dc53b42d387520b4a54bca9717492e5e3168b1da96209322dec0c90b792b763839106952f2e1c5cd8b01167a2e5a4ebc3f51ecd06c60d88c3507fe10047e149898be617d434689d71311293685e90dd08063c9a519c4dd27a52746103854292e307647a949678a32348246cc1cd039e3f4244cc7010e0e240a43bc46d123e25c23eececd01090b0e11582c289174b24247848b15a5187e3a7861e8d7b082c5fc8ba318ee330c54d46958072010c78b465f9d7a3152307cb750f52162cbb8968908dd159605f8537818200ba27cc7010e0e197c93444b7963a0f2424c822517350c8e6208c4d06f22e72008c2a1053e1af419184dd09ce004401387a916ea0cdc34a84b709922b94bb88423149a14f448644b785420a7c14b827500221af413b8537064609a419b84b716ea137427387a90d2a2ac42748325220212f416f84f90baa21dc5da8bb90c1e16dc3a78f9f07a615940e7848720b9183e2ea887708e214f424e845508ae27443b5860f0fb921de2eb8d6308391f765dc83d9153e073c37d83931791183e2ea8b75113216dc3a18bb90bae21da27ccc91234a39643db86fb10e61f742219286896f2dd426e84e70f521a54b5f802d133214f429f849d13b62434307845515ca28cc27c84bd22010c8e25b86bd05420a7c27484e7068e137400882770a6e0c9413492d5046a17945ba9149064619cc396854308e2082c3578c55166619dc63646af8b6e1874add86ae89f3259c22184f91f0112de35e84e709d20d1c14b8275002209dc29b829f054212da324cb9b15ba2e7a25bc4e716ea50a43d484e90756137410588d9078e3de42eb84890c92585c4e8853d0a7e127422d83f1096e2a5a324c0bb0c922e6c56ec67716012366b5f802d12ce236424e4a9791ae1332324cb9f01762a5a29bc6490d7a004414f82a10a6e2ac411a8adc992b46d48d94adda59e4b5447a8e188a6f1924008829f052e0df4546853705c21c645724537853e192435e8011151a0a5c1be85d709ba09d41508faf097a0b7c1be871906de2a3437085d7069217dc43b856f192246946b393f30f6e48644398431207d0df629b8add06fa328a5d9c48f17572af41bf8a6e92232cf45d7437d86920df429b48d59992342c1bf8bd28c93192414f82a12039192613b829f04ea1af400882970542139c46a84bb04d22dd4a1482e10c91235614f82750d7a13a426e84e7052e0a8413488d505f60d1c88084bd05be192227cc03322fe468c8e2922f2466015c27c46498c92127448888d988aa46120e1cc5b152631340e18c6091ab192446a913121de449c79c943d29d2236246acd67236e4a4235ec01104ea0a8446a869704ee0d0c19f84a3175625b46b386bd09be2eca61acf9b080a4a025d9cf9f0f522dd457983f10362007ca3a82d71ed6474446991e29757235419f834300220a5c14f82a117562a3470c89f5238e07a25d5c4a3053e0a845d991b093d349347c3912d084a48f21e3c9e9078e524a46ac0110f522dd4251829f004e0a8461a8c9511aa004413b84a304ea0a7c1508ab117562bccb5f81b10df63d6a5d5cce1236a14745d54ce1a3623dcc28f968a992b0d0446ac01116ea0a7c15085e5064a09a464a81e9025204c41a384ef097a05848a49189043a38bc47788d4992b004413b84a304ea0a7c15083251c5e36bcb5f961717fa3de41e48d8a986b5dc42114b2d81ea0f046704af58df618e2488c6490886449c8bf922d238a48cc8d18f81077a48fa43bc6e91ac61b42069c0d310ed183e486860f0e85004600884e704ee128c00886610d2e1bac13a82a10bca13ac1a1833f165a2bccb0b896d1d4606c204ad47b0ca100462fa829f004e0a8400880950cba1c043838af51342080c10382090976441c2858c9d12212bd604a85e5186a19b457a4c35853e009c04a8707002209d413b8f9f220e003c579902295eb0c944e9d25f186909960988730812b00443758275052e0a7c15085e5064a09a413b809527f62684274875d0d5a1f4410182050412) (q (ReplayFast.packedGroup 6 0x12f426492dd22920e6c9fd853f0e2e24a40f351499bd22fc60ef8716834f069c150839b1fe5069e132813b27f6131c1cd853f03ce084496792d5027a139c5f884c92ed21ab436b836b034d2fc61cd84c700223fca0d3c1a713862fc4593510792de1c3a816c5ff2059343e7098d0e8d27034c390873b0d2611ba09cc13900a523861e088e0a197491c37b9248a177125481f493192622af24caca9f0d0d1e8e31680f3132913f60a3941e86b708a433c832d2a15068e06486010f4503ee3a786790c02032411383a7028e14b4b30942d100220143fe8799107e08043d78177288a026427e80fb06b601dc03d81a2a0970cb48de503f844e01fc3a9832d2e6650ea816c0cb044e11dc196966110434ef440287871042571407350238b920a2280ed0450df240a2514ccb914511ffe3ff93d6a02f5a7c1d74e899d1254546ca4b1d8b022c72806c5810b06482264dc32719354006336835e9f87110c6c24cdb8a32336a7e0d275085e499a521c72f14853ee6a428d0e8bdb16142f694f892271d0c18a89129f5f00dca2c40d780c2035a7d4c96500212f5e5e78bd69f3b10c485647dd806a1f72089c20f02253e3e1d283a1190d11fe03f847e85871d441614f738db633627b5c1df1e7908ae1158b310452314a5e7c5230a2e2f3a7b3cb0906fe2d4a391c72327253d6e3008f109e733ce489349d98aa215544ec4f53aab2004279cd17f2aa23e02520cf39080a290279cd29907f63f0a784cfb925720ff4947495f8c2e257a115c22b04622caa6b7c4dd1add27be2738346932326444f74f018b2e0972750cf01088e3dba737cfc113c50a3e14782a49cb331942f78c609caf1b74388c75d0e2139062d283f08d4f59bc3534d8b88ae30d26b1c46f186b02ac61a82129a430f1c0164c999a1a33341948c98940328049ab4d1f9cae4c22038c24500e200ba20dc0ab083530e612a829b2e264e0447c4c358a0a10725d4c0270ada336229acbd12d522ef226dc53509b5252661a8ba88a07252461c441f883e41042209068883f111c221927e821f043c0558503083d343e1c6827a99ab32548b3857922d132562bb85730ae245aa5d4cba90a3e31ea455c5c911552a7e2db8a9e99134b2ca988ea098fb086c08480a8978314e428f8bc08fe70c443f94b5986222d641138ac4829f2d0c0a78b728227085408980d296b30c443f98b5898eb089c0f9478f8fb61e3a45ec8bd24692f9e09e93e4917b4a048e991ab117a49fa586c0ed023d087610e81e31619272e2a788008fe708bc4e546418fe61072169c2d30c812f86ac08b068843108466a4b55ad7a2d52457c8af22e12f76294852d0a5e343a457c8af0a2231d250eca1d18a50f161e28be117ce145c5ee4c358a3a148c5d14c1f896e082a5fbc5f30bd9108621091fe97cb029c64e4bc1978614445e04bdf8022131405c40858ef200240424bd98cba1c043839268977726ccb5681069307260c5304941816601dc3df489f97b2250227cc211113d0f1628f83c486cf091427c40a981520d9a1f2c60d07c927fe2f090ba92a71b945dd479d8492254a0adc56102b50e8e1d1879c932f08cc4cb49518c7a25422a7c32b0a9d1dd624a8774929f1c244ff48eb8492253a44fc20311d51e8e24a87a28bfb028c44f447f864e11fa2fdc5fb0bfa1eb25ecc32d191126a64d48c1497432e840e781cd1f912ece39281e697570054aa94129827604a40174ba1a12e072c80b499d933a48d25cfc07516d7095413d4b3fa0324fcc7ef48ef9366123453147198e32082a32fc8ef17e6197c62945358e5a14d255dcf57091a5a02518c2a1098e1cc20d3c1a703cd28761178a9093df2f9428c8d1e93a73c2488a49918a3e14445ef498993de49ca4b3d4ab084522ce4d9851f16051a36346871e8f3f298c05d8b028f2309b46f6471997e60cb458a44b797360cb4580449998aa0cb459943d3a8fe09ea1e2c52312cd02e605c829f054212620edc37d177212540e1d69514d62aec1bc8a7881730f1414b829f054200ac008858d0bca0f44a5492e7002609dc26e84b909ce13a41e985272d1217dc3d48b750ba60fc405c834703b611c45188f8f0385076e1d585e5064a12dc4c88ca3121a19cc10589d30d5e076a25bc3c7151a1c64651820b11b2192205cc791066e127417b82b504d24b1419284b7069250240c980b917b24e3c3cf8e6f12d2287412593270f62037c3e4900126d240b23cfc79f080a0fec0e690ca8f3f32545d988d4817312744c888b30f3e02e403f88459e1a02d47d9479f91b230d21e9c3c50022163427484e709ba09dc9738017053e00ac2f283250eba1c4c6b187d10e721b5c36e8b3f068e241c134944b13a626240a1820504160f4c4d08471173e19e426986af108a2a74599879f283d2cfe14f8011066e12da518cf7909122a324e8d6ff068d24465c18b0f06fe2d6a459cc1f236623543a38bab1a4222cc1bf8ccf181522ce5de891117151e462378337041e2eec25b46bda8562fca233c46708d21cbc4e844b7802e0144b4e40b9817256041108b0681731af425b8b5516ae02e459d46bd96862db405c8b72896f59c49de88010bfe1f9459f8c7d16d502e606580b8878b0a841e2829f093328c40f443c589161e44518801109460a5c14f82a1078a149c4c883c70bae2364b2e43c5802212e414f86eb0946) (ReplayFast.packedGroup 6 0x1c44a9387b91022157c79e82f309ce09dc13a943f13322ee45da85b713d5273e39982090a8526de2208e68935b1324263800f015e533c150829d2a4e1edc43984a3001e533c20884351dc2392476d8e770df223124cdc0a319bd0f9e1f391fb0dee47e24bcc7490eae0e0a44cc58b1131257e79786f5219d24a64ce91f0923b47d492686a3249d23762bf865491b70d2cad84843807a5b122fbc99b0bed210624a85b701925cd45cf87ce8d1718bc4b7459b815e09f415244d1869238d2258c5a1089b161ca59435982da20da160c1cd0235048e2c0936281af00d431c409186b20b02010d35f29b25324a4688411d610006889809122ee00848f3812323da00047b8840500ae035c80a842781be56fa06bd1130042479c09191ed012245dc2cb80011ee20a84a5d91ef0f661da474040018056444c09191ed0aee00848f38e5300020ffc1fc91d723ba012c03384b502ca061c0c68181212a035c80a88fd005e03b49df81cd09a1035e01091e701ae10fc8f7440181da047206bc12323da00848f3800107fe1002000d113084e00f480a8001054247ba000d113084e00f480a8041212a01148eb8001006200ac0489177024647b42cb85770042479c72986170b76219c3b284b1096a477422683df23be112c051830b01ae247c0ec89ce896b019c04644b1884e444c01e9015008242547298182884f02448bb812323da165c88985770042479c21388dd23dd109e2cd9113024647b404891770b2e15dca63802123ce048c8f6861723de00848f38439080325948eb41238246100426391d68803008421a91e6824700848f3840123be09e47b8812323ae16249da8427202910062588e5304f23dc409191d70b124ed4973901500321a2c25a4123812245dc02b9113212a00848f38583080219fc09144b1a3ba444c84a80410042479c048917704ee09e48e18f7102da0fec240d32511b5048e13b91c2804312048f780210882475a010c02123ba34548ef8481085e47ba010c021098e4252010c09122ee12c43d887bd12b6210c80a93b323da1ee43bc9113022a00847b884250dea239448e874f0cf6564c3bb40219086405424091ef004210bc8ef4021a952154c015804f1ca60c2c09192d111e60a7411982f70041210e24084b5888e47ba240c4b10f6212d44b28f71052e466c15090151e0e425424091dd1a2a10c48ef4481812245dc02b9113006e0ef435480f5090112d625a859b8542405225ac44323ad12c688984b1202a00f412544b1896247b488993b32a4e475a258c8a72225048e05184b1267a54e4bac84b502a2048a268c29d23950246048826b1ee10246494826d23da444c72a8e5112be166ca5d87b10eca00dc11e80592bfa109437a94c9291a037406c874f0cf2051c048887d088e5cb2048c84304020244268495f84d224a413691ed202a0a848f78617052a466c2e4911329761ec43b280371caa39448e1837523ba0ef402c95fd0dea53246228227019605a4624492984da47b4889826b1ee2166c472c57729760ff447246f58aee0ff402c8fae8b3747741bac3750719120625c91e8866b037c4af42998396046a0ead52700bb4c1408d402180c6019402e8021212a075413a91c283ab0c948898041239601948bb806723ba166c02a9481164e273434b827923da25bc2bb83f510f6475c3d887b312ca1ef43b491ef12f209742dc86fd0c2a3164b978b368043444c729808911ae07548e5806500c609d418d91c309f2405408a917700ce47742cd801f0042007402a8075007a092c3d887b70f7a1fb43fc829904ba10c418191df066a18ec0d58447125247ba19ac1b9046a520459389cd16c61a5c2498481066a0e1c37a89b689f3235c030801309f2076447948e9815627920eec1dd11d237ca3d3d60929911cc60e381a51266069c2518b70845733ac34341a584560694593839b038e5c0a0d2c22b038e0e6c01381a70e2e19a44d186611eae197c130856d0e2a1d140d280af0fe62aec29d885525c25a04a038718834b0e6c0e381a50e2d197e79192d5064116b63448f2325aa224a115c7a7038f069c25182a10e6208ac0e3826b0542207c499815b002217cc2fa839b004e01246498b47164e1984342422b85420e6c55841c785420e6c013815b0bea17cc499801104f6266c12a81a70916128c2f28731259e2f640e38745027a082c115865f2d021c649978498838f0e6c3e8815b1266004414b942304f617949cc91f30aba09842d68b511f3e11b40e3499b8eb634dc34249339462131499d4659852a508a0adc39b0cb2056c38b4877805e097c16d41238246562a188c311076d056e330815b034b1324398415b834e02fc06085870b860e6c13c815b09924cdc0d281e482b7081c119815a8cb30e6c01385f50be621dc38387010cb253e4b2589030b3e084c104899a8cb31964317487790ee030409d873090ef21dc1cd85f50b7e2ea243bc39b102e0044b5782a10736205c00894f90b42168c0d384a30be617d401392d51dbe09e45068233164e2d1a3efc87726851c963968932834b083c0d287de87d315f451d41a7834e1cc49fd9171005626b40d3853f0eba4614b4b839b1f1a03040f287150bfa083c39286d908de0fa479849ed89ae27b28c2c9ad267545c624e93faa2931c741a351078e1e441c36c86d70c5d26b64d681a7834e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34dc13c8277053635442228d6b1bc205b468894329bcb482c6ff4d37815e1c443b94a458eae2912693c6a326bd347e86681cb2099324e64990b5039e3f5a682c3c101ea539a42cc447208913fe42c8e1d09fd315e1df809b18ad33c622a934299d70edc1c34cdf81be29ba649c1cd039640d2625c0f51a3d311e1e48386986b40f40e4923097cb088ca814bb3a5464aec2199060941b10145064a4d8aea18b437d8bb291cb2934b0e8a4d080a23925ecc7c90fb218b46df4bb38caa4e8c4504ba98e0a41e401a8f40973f154c20e4b978c020aca5b8c39705492436150858504da056c2f283d1102e005c2628c4704ee5bac48685c32c4a167c5b8875d09d25da436e8907063a2c9c5d08b9d174a121c54b4b718916128c46c8ba517362e8c5c38a69045a3af2486c4c50eb616fc520456d8ace15b4486871496b321cc4514abb888e295652a8fec915715f44554a5594aa131c7ea4ab7800a4b2a52ac4c520d6222c52a84b920c529563db88730c562292042c041111651e404287b889f310bc52a4183830613e2004d4790012515a52aca55088e415252aca55088249aa52aca5521aa132c26092ad254a1bdc8a98ab70306230c7d64ab789824a9426592ad156e3eb427cd4111c4a04f427c4ab78dee230a52ad15328c24ab425c8e1725492886ba8930886770cec51042438782090a27cc71109f128a62ba9672848b09145ec436b8e720daa0c1c71103051fce3ae835e896b012c25a41a5864a06921b6c3cb145106b60d6836c821b2d6429c87f28153043405443a3804e3d2a1aac3550745265e3758eac92e307644cb49518b0e2542307c04d12e10a0e141860e8c8b16045cb436b8c8a0daa520d1f30e2d28ee89b9534836b06d437396869447123c23c8cf094431a2438d4a0b866e20f21d2c3a50e8e19ec39449d9804e08cc5d94417883a2f9420b49b58e9e1d24686495f89ba218a10fc21f0442088c52a492b94823c2225fc4bf12562884511492b925645121fdc95f241e0fec7bd495f87f210147bb48e59e560ffc79048d1864a2a6c1e48a908e0b00dc0208f268bd726d468287591995109e663849719910b3e167915b0aea44ea167c5770b0649ca043c2f9024a5042041c0012186020c22090ea8107257c1678f2f2102020c00090c30b06011421392cb0f621d9400090c3093a09b42258087210e433c1fb9534884f0b3c79790810002430c46990e8859f09e487480830002430c84085831f520a8414f90a71fb20be498d87b10f661d943b4826b210e0b3c86783f519de59cca9a8a930d4a4d1a167c0870f56137425040878002430c22a842d21b1020e870800121860a8421c8fd88003020c251800115e64382000c00104f23cbc2c492e70026021c02c90cf0b420fc426f85c2810f000413c8f2f27663f6404393272101021e06f84a321c1020e04190eb00024ecc2238fd8810700042c492e7002a4ecc7ec8de509ce170cb12859f0f521c14bb586d1010d00066f280011e5e020c7ec82cf094612749da855300565564875804b084e38c4a9c8e2501a6018c11a821b25a210bc86c442780023cbc0418fd9276a154caac90eb00962392167d0e101063f64aac843b21d5020e041843d21c1020e0008f2f2102012c4b290eb276e1ec43de808311a2436486794a90aa2154c2aa849d08ae128c6f284dd09ce14f4274853f011a09ac4799087186a282c4ad408380023cbc4b2843321d5000687480011fb2020c20283fd21c2433c68a808788624362041d0e92102020c12280011fb20b3c8758427064a16344ec90d90baa149c14f868505f217ac2bb80df010e05947c149d9800210c47ec45eb8bd64382213cab7214d0d3e1fe8426859f43a40008fd9210252ec3d88765087e438446890cf025b01641fe9311112100068748a3b276a0a848758617210252ec3db87f90f621f240418ab70aaa0a7485b8295211e0a84875804f015e379c85394a71576030c99d81b9048a01d400089d904be15ac017812d059e46040b485ef17fe2a841c2834f18e9000600089f5069617bc6254abb811e0094811834906960b640004ab784d2020c8404a3baab243ac14a829d211e420485b85c9006e1bf41f4495f85423f62472c02b1bca10bc21d90d921c2028c1859343267a11640a88df31035109e02c80371f5e4b2c454842511ca089c3d8874f27425d221f0ca75156e0de45634083a10e109c1f080831fb2234c8618d152ab2436421790ea8107421c1f08427010643ac46884452185234668a843321b10f862cb8057006e21ec3d887bd04ba1ee43bc876500ea433c4af83fd084a23941f095fd11a2496a041d087084e020c86185eb8c6e00542c6829f0862436427dd4ab0da25dac25140838b2e015c01b887b0f621ef412e87b30ed21ee43bc8577080617ac0418ae72ab61d3c27d486f880a15dc01b80572b7e28ec43d4427a1c21014843805710de109c7ec486fa1c2421c2cb82a121d621bc7404a3b8f66123c7144a3988aa3a3a518ca310a4614745e84a319a4e341a506c0df147127ae80f81cb213d237631686fb11b9090e12194d4936f100c7d947e1a33e1f841a591c0935b589477185c29333057418d4711815e131ca67871109d226b2388c9ad098e1c44150800f075604f42738347164e26da388c29d135a02bc2638411001e132439c83a90542) (ReplayFast.packedGroup 6 0x4b2c3d887d92b6203cc3db8873118a318ca8d40cd853608fc3d687632a1e181414086d3033e0334696814883ff05ac14d803725961ec43de943d028a55243db88730d321a7c02b8597047e0e7c3bb87e70fc61f943e987fd076e27e415b81ff04fe1c9c1568c3f0f161d8c0cb951a83ff0a6c11f839f0f5a181415881ff10ba1b2c32a42b7853608fc1d482a904fe1eb41408cac84ff0e7c314862b10ba34e4a578d2e82e7048401b829b00ae165c10e8325047e0ea41d592cb11525b14aad87b10f661a5c34f8165044e1ef43b48347287a552457380b902e609fc3bb87e70fc61f4c3fe9367072609f465389e716e20a04ad78ccc84ff045414d87bd2a921804064943d0fb2015c11f82b50c5a03ccad882f705260e540a5942d1afe279c5de80b10ec5052e007829b047e09fc140835518ae10340a58d331a2a34d20b9c145044e0a6c11f83a9004605cc65389e70f2e4d243f193672b3e09fc15b40d7824214c4007955901ae35ac2178d5a81af14c400795590e22132c06b8ee91bc23b2431594bb1c8e53da298c00f0e72084405193b50aa6363a06bc6f70e22132c2178ec101ae3742265c4b9001d0486265800f2ab2382ca5b842f1bf6028c09044cb9af200446f3830f8c6e003a169c217053635d46ee8d41010628346ea421d842e15dca5c401197be0b4c421829305ba08744e7849d0896003c02889cf0062085c25c80111a2a1dcc187824b1b6a32447018e0b1c1e3354298430f801e1dcc028804f0f721e4c22384ca8023003c028804f0062085c2e7830f192a21b412587b90f26132c208800f0b9e013c0e5951b01e60042436c4311bf5210e0078051009e005c00a83a907560bdc65d82a48ee7003c025804f042e0a6c69d8db11b4a360c6d58d9100ae18b437b83fd0edd0b4e10e83ab09d227ba10ec48b043a128c16945cf801e0144025804f0062085c14d823f1a7636c46d28d751b2a35fc6d085730ee6173c3158c5685a7003c028804f2982366a10ec843043a0d0c24584a307561d04399801705a6003c028804b064a085c6af8dff1b5e37547248ed70aee03cc468807f277d210e00b87410e660eac0b2834105a6003c028848b094637fc7708dd51c9203cc9e7421d801e01440278325041208441d58347296e078c10e848b13220eac4218baf0a6a2c245258bd09087210cb7a8bc090872e3c5f18bc3090e16dc45646c58b02021210bc21708e21ccc10485430915132e7748dab079e378210bc277042d10462198dd0842f1b14223821704f21b142be8411001e34ec6c2803725961edc43988431aea132c2608db11b421bdcb58484384f2104469d857d02da51e43b9c0f301ea360ca578da08d8b104400786c51b363b6c14f890d0a4e3ae2362c2770d8a085c00784c504f2003c7348d6b082236ac77c81230f721e4c14c8db91bc10a660b682988d8b003c2eec29f09462434b7684e704b1085e208800f042e082410883ab0bba1b146bc8dff1c163c1c14f84a31b6a16d4b8782771be207246f784e716051b1623885dd04f2104400783a9041208446bc8e0b1bca0a7c6f8890d1a2117762ee82790822003c2c4829b0752273c13b8def1af235141e88db51aae10cc6fd8e351a2a37ac6fb8093077a2baa2eec5dd094637fa2eec411087e35e2208d3b3001d0ffe44f8b5516dd0f862cb88e0861f3bc46d284331d890af610f966717c104865cf93b4810f0224045802e8023360c2238e4e801f004414f8011053a2cd400740118bba0a5c007808700220a847e14087918e21b400780871cfa381c02292cb0f621f6409084430821048671983250536393473282fd0696153415e4087864a003c0908a53010e110c0c38772810f0c9446385dd0bca003c10482110756021c18786c5145e02bc1f082f103c252041ff80bb152d0f8626486c4861f021c1928a53001e0a6c1d483ab164e0bc45039411020e0fd403385b71ce6391471682fd06963212043c32514a6009c463800f07520eac1878b27140e38c440f83f505b6189431e82f9010e30c403387eb1d690c3e1d483ab0d8a18f471882da8243231c192829b04aa0ea41d5884302420f84362863d05b6005c00f830e87c30eac5314121a95e231c46680af064a003c1d4820904220eac0b28a53030e078453e894b024233842db83e094fb52bc1d483ab0d8a526433181c3024337c46e281211cf5210e2ee88c7119a003c19283ab1086294c0c382f109d659fa529c8c716d60a6a421c5e505360eac53186971a6e37c471f884305fa0ffc5298aab154629f41148f5a9a6f0c941d58a630d8a02bc1d48209042227343318d1183ce070a466c325075628bc362841105e659fa2eec00f0bba23345174c3187ea53d46fb45dd918e003c14d8c310822533c3b980450e2236946c18dab1b620a942cb862d04fa1774a6d4c31801e23361d480af2df638d474448c7918e34dc14d83a9075623345178d870822360c13b8d8505e60bf4a7e8c3318620dec0ad8c3c919b110c00748c7801e38742c180451a2209dc96587b10fb2231c69b84451aa20a6c6c18d85119a12f46d048c7801e344470e8583008a4b2c3d887d91aa20a7c14d8e4f1cd20bf446384bd1dd1387669b8d79053e379e2238e0a9aa30ea41d582e3280134466888773001e0a7c2228e0a9a230a7c00785830ee64c6c3dc87790f26)) (q (ReplayFast.packedGroup 6 0x20ba3f2c0011b6600f42be81752b423bdc3f28ed11a2a3adc47c826b1c4d23e62ca852f0a5a017c96594e507c51f9600084331b6500062208ea50306000474180410afa14ac29492cb0f72212c37e81cd0a491d0e18594a90306154c99e840f83fa128a1b5c2fd081d0c7e39a836b063d198e47a87428053198c356802880db01b412f87e48bdb16142ea94ab093a128c22c84570eba20bc2f686d10db6151247bcfab1f7a10cc78748f3845a5c52478c395270d23b6015808b01120ce20fdc02b08ba019c19c417780fe089c42988550f324b840bb81fb078d23a65cb934b14892346a6480592ab91ce629f87388b5f1b64381899e801f268c2d7800e919b21ec64448c783963fc2456c1cb20f5227e56a8af914c22ba433b8ac6913706641ae4899a1c60ff4864456d9fda49f4898400f801e15b20bfc00f02fd195e007865690db003c4f24843801e22620eec00f03b920be00788e89043003c48b47f7801e27b22f6c00f0bd91fd600789128fcf003c72047e5801e31f23f1c00f17ed1e5e0078f188c1f003c307478b801e2b723bbc00f12291dce0078edc8e87003c75d4741801e367a084c00f02111cf60078df28bb3003c2ec4739801e2582280c00f0a011cce007894e8e4f003c4ed410b801e042a391c00f12b10fbe00783ee8e23003c49046d3801e248a365c00f12311a6600788ec80df003c03745a5801e1692332c00f1215196e00789088c87003c483463b801e240a318c00f11f9181600786428bff003c31845cf801e23ea2e3c00f11f1151600788f68a6f003c31d4531801e23ca080c00f0201139600787428437003c10d44cb892e5aa21fdc3fb13750d5e26583570fe5132e007853d0db61fcc47b858711e11046007889b004a3e52206c00f122e0a421e3c22727f10efe11685ff0196208434343b982da08421d5d13327e648da1d4d6310b6e1244391439f865a338a1cec235270e508429b81e88673003c1198954861f08dc19c41259416555c09242d388aa0ee215bd64717e50ab63fa87f90f921edc126824b0a8a000c144429b869615f437e85c9070a1fd43fc87c90f6e0a2400192ca850301043fb427f9f82110421492a0842309fc859821121524ecc7e58209088e42d213fd071042242a410490b505023c7c13f90af05363f2c9db84330f6242b43b28d15025a42aa14dc27f215e41c41408f1f006e082485a8211215221ec3d88765276a154c21790ad1a2a4d0c67a90aa850341c410890a92952163c04184b9216218ac13a87eb212d09fe104843b21690876a64949c842f0fdcb3242118412110485a4209841242cc83882111e3e52ec3dc881105423f2c10b821d087a42ba10ed0b320e23c7ca5d87b10eca127422594c9215634547ce4217914242a2108c965042108261048211a1520a842218fca841355647e58431215a243429341ff8cce5aba0f1c0270d120dc49b795ff04c2199432d89c8833f0144aa74173811206420a7c3911cad052e27c916682430224045892481af100c95b40cdaec21edc43986a301031bdc32840118d46020a007c011001e1314263812105ea0be406b84e9296e12e40b28081042e529c1cb8395019a052c69486a31c0e37744308ee48297383c0419351119d048600784c7098a1ce43a087330412084439e81210102082c06b84e9001e52dc26384c5042e1ce41d48733041208440f28713078e277cb2f85b71cf9048614f829d03c60e7206bc0810022003c26284c70972035caac81211bde370c7368e611c2e39a2090c0110756529c59340d7801e12e426384c50102082410883ab03c6033458180d7042e35e46d28d751b4236c4bb0862b28f63aa206bc2171922072c10e803d1bba020c6ec92cb0d4624d2066c0111bde36146e18e61043a3a8a040c011042e522c00740118022131400740118022048404080cd04ea35c2066c3a9061e3be406685c90b8e38e471a8ece819b085c77a94bb0f661da43d880370536165c1d48e81019a36c42198ecf01ae38d471c40d78536087410b8ef5006e015c8fb82a9054e3b84a5d87b10f7a50f43b2800f073e3b3c68a8eb5077a1bd4afe94c9188a0514113882e819b0a6c02b800f047e1c4404182951c7214c425c8ecf1dda0efc04d95bc8103004410b8081061e3bc410b84471b4a14c427c408184ea004406b80811a760c3c2238d6a8103035c0908173019a101401b829b00ae165c10e94bb0f621ee43db87b30f7a1de44398769287a55242dc814b010206240a78b3c83132b241a18a90829f17bc328414b8c020c9403f814b029e1a1c11693bd100a1e1c22395aa829f2d741a18b2a82970d141a0820a819b035c0b983fd080a048414d8057043a16dc34f80cd029652eca2b87b10f7a50f41928861029e0d0462a96f5078631dc40084e5107e4fa4636414f87562d6cb7a83c316fa200441f84dd029d052e066869f01ae05cc2db83fd080a048401b829b00ae087419283ab03125bd40a58b4316fa515c1e18801107e4fa426e8b728297052c00741898b6e003c5ad814b831235d46e682d3017234542088de0819b1a7c06b81730b6e048401b829b043a0c9403f92cb0f621ef4a1e8145019a2b1c0a4c981121d033614d803725961ec43de9549287a1f643dd869f00ae165c0b581ff0c5a03ccad880cd13f20edc3fe87ef02920a9c154814a8293) (q (ReplayFast.packedGroup 6 0x5d3441987db0bda386c055827303f209c46aa8e9f1cba05b46fa857d28f102ae2f68e1b0a5e3a64a64826b1aa9029ea1e8dba800b0014405876510625d3405340058a5614b4055974d095612a40028547079a0fd40e88ddf03f206ca055c8330fb602ac053c0a70bda00041ed83dd04e613246dd43dd9bbe535c70f43db87ba07446a140ab90661f6c2f683dd000202ac1ed8d691a92161c35c876c87b702ac41987db10761eec1ed95271c110f6e2f6827303f2110471141f9800207d635c94f910861ea20bac4dd0f55043e087844302e9043e075817507b63a640fc810f03ea0a7c74f41f583ea09b470d85a11d0e17b41f1881c83eb1134000410f8002009c08781f487c71eec39c410f8b0e175408794ab0d6a1664380854487b705d41ed87b72a8a37d21edd2ed0002132425d84631b9506ae0d585b483f310c474541f5888e3a7a0e8c4c9000103f631a80fd29f505d60008175099235da0bac00102ea4bb4ba684bb1b4505d60758d8d088236b43db976d0b065592087c5d510862fba075c4c5000102ae1fa81752a41000622280ab01d65dbc22280ab021e35dc00097531af502ae0e880eb276602ac29684b903ea07e41ed8ee71dd6381421794bb1d8613543d843db80025d5441d87bb07b602ac70694bb1de50f6e000862b01d60744295852d2ea610bc7048dfd1a9a34546fc41f983ea03ac0e884b9021e4ecc05580010a5614b46f18ddf1bb618ac2178d4d1ba634546e741f581d612e408780ab000214ac29481f51bc6376cbaa86f7085e20d41f18dd283eb03ac25c93b3000207d41f683db03f23b9a1f6c0eb097202ac000852b0a52381470697550dee10bc41a8dfd07c7212418581b90a4907e607584b9015600041ed81f91dd50f6e020852b07da312c0dc81651c4907e607584b900020334ba982751cc507d607580010a5635945108d46821f131c075c0ab021e07e407588230882130405580010a5614a42af81b903be39fc37d8525085a549a075c10f01d600040fa83e30826205441883db2eaa07e40e880ab08823bac1278e3687c7043c0758039000215fc40583cd07ee0f6c08781d10156110421493711d950f6e05584411d6507d605581b38882378a087c4450156000429585291b1a3a7c37b842f1d16043c3d888470a4a06e42af81f51b95043e2228d8d000202ac74f842f1d161bdc295852907b614940dc855f1b96043c0d9888887b7212c443810f800220c4baa8e950eca07440558e9f085e3a2c075810f049e3a1a087c52f0a5a01641f1854b114903ae0158445015600042958529021e363474f8d550dee10bc7459759037203ac2928dcb109a06ce3dd81f481d714ac29481b903a607642928531108e205441880a12eaa03ac74a410f83f202ac40684411ada02ac0008441021e3bcc1398e23022a15fc0d98eb30bda20743dd95651c1906ce33e84cc821f011c00080430882074405581b31d66019c046818f1cd60f6c775810f0981203640688691182011441148c18156000422081b31bc635b4a7a8eb290d302ac2208ef2901b2034411c0ab08823832406c0ab0882378c6b6948304e6019c7118eb32a4e53942f644c188523b2a209c3f707ba4c7c48d41f9888a02ac2208dac814711046b640a18146028420941f5911637d20e8c0ab03ea074422082d083a300040e882ff0a5608ec51084b90339074622281f9015607d400086f70a5614a4260819d2eaa10bc41a81d11092028c29287e583724f923b6c5a30b85111622384448e734edc6fa45ed8a5e14b455644d58eca3454a468eaa888b02ac2218e9f098e378c01d81cb0156131c6f1800109723bac1f6d5292ea9043e26a845507da2f74087853f00dd104e71584131d15006e2bf801b25fa20342a5886887b75d54315883111023aa2127c4d505a506ce1fa92c282eb4c7c1ed40ab853e0a5c1508001036605d42c692e70062093c6c0976d0156365a127c24f086237f2127c0010a5614a42188e75110a1bec0e787b9109614920bac297049e37d46c6803d02e9093e14f84450e72073c2148d9683670a7c15080010366093c24e8455053e00ac2228739039e3634bb68d9327e60fd41fb8da70bda34f2222c4450e7339c42218d88888b14ac29486fb0a4a21343dd84451af6110c6fa4445aece549c6c6424f83f2110c16841b3854200040d9852b0a52163497383d10062093c46088d90df6149411d8885085b1eec426424f8b1a4b9c00a86d109465dac29341759c563a2c055c4451109029e1fa83da8003000477d974b1c22029c71d8001052e3bea053c093047a10c476880a71ae602ac75281751d6e0f7440e87bb049d05d60538d7300023bec0ba8e9d08aa0074a9688d31ded02ae2188ed1014e35cc01980011df605d47838d1501063adc1de80590fca5d3407a876c814f208c6d980011df6029c7688965085a3a92053c8f900023bec0ba8e9d08aa029c0558739093523e670897451d6e000477d89651d4a0fd41ed8765101650fa411c0012e81111641184128003384400084411d490f76297852d00b20fdc1ee4001800200dc2be84451b66503c0ba93b31dee14bc3b294c91d6e34542178ed0888b111477b8db901064edc3d888312e9a1f9625c8eee888b00040ba852f29761ec43b294c908663adc68a8ed0800335cc0008db30fca1114752482f814e) (ReplayFast.packedGroup 6 0x1fe443888a50102153433a86290d3e1db420981cd0be20e1c08d861109820e4a3b6c76d085e4a72382d3b50ade1c1404180f52a360734927876d0ee310bc951476da76a15443b647058e0a24ea3b6d6430e7a0c2a3a2c4b908761d14217844720a6345482d4745898a131c21d842f088e1d143b681a51fce34547f4476da0c2345482c47459fa234547e744ad956a05942564743896a138439cd4a90aa2384a397cfd5034a41aa235c72f08d51ca614e87168e1316242d088170b86004c26f94848e0712e426385e3080a4af496081a521cd1ad626292bb0972131c95981a521bd178e7de8f2d034a3f122a3c5e30a8d1a465318107092a281a33ed133034a494232cc6fb042118d64fb86648b1f0a7417b422b8c6a08ac7ef84b912ca08ac891829521f609e4890826b21da165ca3085ff223e23844409317053a4452115c63512ca11c403a858f28c20a74a53871707ce316463f822b1541163e25c806d0c6a40840d285ff0b1e52a2324c29d0e8518d625c806d2952163c2ff8965088e4894318c1a5224512b651b84ac8bff17fc7bf8965245628f42ff8f7f0c6218d43a1921a8c6317fc7bf896524560a7451e45ffa24a01b42ff82f923f6073431a921b1a2a484c324902703d22e7422383fd245618c49144649a7665564914871707ce0ff463246358c6a5564217922a8bff192491493b3204e17fc9d98631147a48aa324c649242604b6a5d87b10eca04b2324cd1524360a7431ac431204d17fe218921a8bdb1f5c0ee406d80da3f242f68443213117b62ff806d0bda3f222ffc06d1f9217fc85186350c631634a55829f121917fe31b80150bfe3c740368fc920de52ec3d887650c6218d6218909c8c6317fc78e8631213e3454a8b8cf5213501b6150806d21321104852406d8c62427c9d990a328c2556404184b900d918c621e8fc9054210ec852406d8c9642943188f1d2952154c0ce9323085e42749a1845925a21c8caf1806d0e8518c685080830c62426c68a86348c630ff42ca80590c621d9447088912112112c96b8635885e4272318c7b1297641ba2ffc96521320a842218fc88bdb111c852403f807e00e40228efe8bc72ce41968c828a8f5a6c6574545838e268a297c25f133114b64d48b17180114ae0a281c9029114a63248b9c810b15cc04244d594ea2bec5638ad514c2181c57444af8b0218ac67b84f31102222441887bb156e12ba260c80703b901b6710806300d912ae6238524859b0e2416682f689531764678449b87162ac2231c06108dd117e7e3907f086641da222c0372d7110b606080528827493c925912d034b01040d244119fde3f5c83692c5034a41921f6d15521ae069644587b90f261ec441886392612146c986406d80c21cf2034c06900d9042686084471f99028e38684c5053a25f4149870d0c7a0b941c882d91e6603ac0d287090e0609241f683c902123474718841103a21fd42f183190d22028c13d441188be10421f6c4e909450f2629f82388733135c3b941a585ca0e44a4c40eb873603ac4ea412fa5c65c9a075c6592a7625cc0578a43034e18f4124812f05b20b547998017003e03ac49981a5073217f43a2848b034e33f41e48a9b1ec62fe21ccc4a308d611d413f412f8c7a0b840978730838f0a8413281c6825f04bc119839913464cdc4b9894d26fe18c432b8047058e019419043e3a6fe4cdc1d2c97311d9000600083a487bb000463a41f3800207ca1aac00106a90f6e000931c879b0004a124339800231c217fc00125e50b460008c3e85570004624427180022172123c0010f4908060008200847700043b841fb80021e820fcc0010e510776000886483af00043d741d18e121c0c27241b387321b52087c75b220d03f6031941081d7055419c40ab9c3227d454640a38b0e17fc2b340a183ae0772002c4d705a50006050800509620002002c005014207e4759810f2766110474340a1800a043c00080a30142518474340a1800a028c75780a108064fcc6fc40a381d602ac05180a1000203f40d98e671dce27ec2648dde836703f405588d3014103f607580ab014200047048e0503f613246db40eb814201d4051856904f502ae00080eb015612ec74a40ab81d63a640508df50aee028c72e80a7000203ac0d940a782da55aa051c0a10002028c0758e991bea13246e582711d2a5d34af8883a8147028400080a3048e074417f81fb0155028e051810f088210a47798a391d8d028e00084c9014209c405181fb014d028e050840327e63812050c0a101fa0aac0028d59021e028c2148a391ab903f6168800101fa08ec0e882ff2ec21ec4418974d015503f6002800101fa0f342648dce879b0b4400280fd1bf20004bb087b110625d3425d8eaa81fb03f408742d1814200140878eaf1ad2382403380470b06520c046802b033a377c0b2802f01da51e2050c00500020b442628e871bea019c0509483104a372c3dd97611d310b4600084c51aa903f60ce80fc83f7203c45040fd805603f402381fa84e706e408d40a185a2043c01580fd008e02840fdc151264613a40fd849a81fb019ca9c40a7800214ac29688a110161ef441884ab01fa03b46e08c8d05f60c4c0534005800a03ac1388e95021e0a842208eea84e312ec000419d813a027c43640ab89760672002c0eb000a000405581b38992372a055c00501ea)))) (q (q (ReplayFast.packedGroup 6 0x121c44f420989ce07be27484dd15be288c5668477113d05ae00e84c7006a16d448f81e9072a00742338c6681f714248dc8506819b1cac2a140ab89aa2be203cc74522d5013e1099224806b013c13a8034809f0a74055804f098a009c03c84c7006a067413582f9045619241f18e31094612742738693164d01e601a8a17098e033405593b3009e00744b293b50e2e12e403c9337052a154c2aa816b115e13a407d416bab3a45bc39b87de81f74cf445784e7046a150c10586630e5a24741378b270fc1033614e80ab009e13142638079266e0be49da85531c5e497c1f68a948157013c061819d0069028627283630c8501e604e8ecc806b007426393b50972154c01a807922de567439b80a1053a1f7a050c4c7053a103a03cd3b50aa64cf400e84c5098e12e401a8933014255649d9829d00f24cdc4b981b90ab2128c26e84e909ce0e7403982690e3a0be4593820b07ce2ffc4d38b3718b22a8463f89ab01f631ba03cc973037215bc23480790156033437e842f21950336241877081571bdc241842f1752490c8689563253901e64b49289097e24ac37e80792ae602aa01ad559098a1ca418593b50ab212e402780351c4206ba01ac09b01424ed42b784b92ab2131c26293b3009e007401a829d019a22640b5916107fa451a0b5d3b50ade12e426384c527661db417c89470c221e9492940cd9f763ca47a18fbf019a184201ac035015605ac2178f3e82d7385c2178fb0815710bc7924035853a0f04061808f015603d401a814b085e0ff48a1407992d212fc49580372ac602aa01ac23d006a4b2c3d887b90ec61e4c03c87e88157020c10880ab07fa10bc86a40aba18a12bc83a40a1a76a15bc25c9559098e13149d9801d01420834104872906160fc414e816b082202ac18a81cd03dd104694992bd07fa3ef21f8c5090135084e85286312455082605084c7053a4cda050d3b50ade12e4aac84c7098a4ecc00e80a103720a740559293257a3ef41fe871702d602ac94992bf22c6439495e8fbd0b2a016437d9315008252ec45487b10f721ecc3b287790ed233341ef94e3077e16ea0b5c41124b102869da85590972556426293b3009e0074710830b0f2e06bc14e8717078a14fc50f809b813614645eb409b979e340200ec4c50cea12e42638709041255649da856f02d6007414e87430142020c92c81cd0135028620880a1062a084c0e6907e862b073479642138c5600dc46686390f62196441880f5095a51e2055c09b08220286050907f1e5a196446140a1ac42258c7a3409ba2d65884041401d82d608249da85512bb615542a995590e12131c25c8675098a13746b784e909ce1ce41f8805501aa007468a845b0a7a14fc710872711ea06e405081a722de1ba41098773052a02ac7e2916b01064abc8dd8037047a026c68240ab834e0e3420880ab034e0e34339847104f60cdc192918104161abc44f903f18a902ae13d8337052a0c5405544118cfa084200ecd6f04124ed42a884dd07e2035400e95db0aa6013c26380c307db1cf411a81fd0a864cf4235416b84124ed42b785512ab2013c38484c7097219d426292bf22c6439495e804107da13741c6873907e2465c7de8055003a222c3d887bd287a104495987030cfe1b1445496c5018605ac06d81b905a2546a208c2092ab212e433a83ed09ba0e348cb8709257a1ce47de9163098a4afc26390e511161ec43de943d05f635bc9da855107e2035427395db0aaa345422d853d0a7e1dcc71080a10e2e45bc47a878487db12e433a82092ab2122c25192b284130fb414f841107da131c4b292c50e121314209820915ea020c0e680f5294a047a104c4c5098e1c241f689650822104c10480f5034a40dc92b81cb0aee546a209c4ab08263f842188a2d1a2a44aa255cff1087a10c48af8d1522ad104e962841320fa3f1c2b9843d08621e8468a90768827558c2b98fed087a10c48ad8d1522a5104620884b9098a0fb44b28709053e419c7f58f0f20c652ec3db887320621bec32886a317be4082208c3ed0b1a4b9c00a84c712ca1c2425c84c5087a10c420884131a2a3eac8a890d329761ee43c9829917be485a209d159256a3ecc86d929d039652ec2ea841d0f721edc278879310961fe414c829f08261bec2554411a562345495243ed897219d41f69065087a4acc68a8431254d0fb626384b90cea13143a18411098a19d42638743258a1ad421883ed255d1ad633a87051a2a10f435a47059fde10c48aa8d15087a457233ac7430876131433a870522be34543a2c42f22ad1c1625c87450cea1c149da856f098e10ec3d58d15053a1e823d5c745053a12e43a286750e0a4ed42b784c7085e3cfc83b896322551e865d490792ac644b2382c43b22b2345421791508ceb1d1414e84c5087612e426387090e8a4ed42a895db0e0a34542b787a10c2219d43d2c42f09f2033486947a19a2a4ed42b787a10c561bdc32a8889085e13e43dd94bb1e4a3e1402095628f4334549da856f010603d42178a4924911db619286118c2219d621792a88c2318442178faa8c23184421792a48c2352ec3db87b50ff221c401b86f725961edc43986550ca2153433a86290c2210bc92246118d3e1bdc2f8842f0c2216dc75f90d303ae1b140e687fd02d633aa382c70521b64ad47698fb325621bdca5d80cd0f721edc3da879310e6) (ReplayFast.packedGroup 6 0x23ca0ecc389058a282caab852f009a24942e682c683a724e4a7f40d581aa128c26f81310d2613ba06ac1d903be508401381d3017e14dc27380d5093a0a541b944df897a02fc0ef80270262137c09e860f1c7a0d1a1b9cf5304ee07642a1872b03a6077c1b984c917e202fc3498035030600ac25e813d0c1e142c06a8f9f269e3864203469383b21b042a1848b0d861a5c01a81830992077c0158325017e3d4c5f8860f1f3e27a449e8d0702532b6466682191a150356098813d0252183c06a91488d130a4c17c467f8c7a195a33ed40d27b519d66668ad91a0e132c685467181da38c40b294788ccb131426382f68cc701643ee46598d46457a1dfc497299905ce23b83be82a7054c0b946498ae6349a2eec48914450db639a85dc80770db401d417b8dca05ea1b1c75706c5053e330814e8c87028c51340eb838e03aa222c04508890e7e114839e8c6b1f444c5410b89d2042a1d1c3890745092612488768c63083c6b14611892a26522eec72d0fed16ee2ec8d8a8b6b17d43f14213842646d22adc635141219922acc2c50635146e3ab822d1b39108635184208a1322d41ea8875015e4d249ff82a48a0f071c38b4503898a0be225bc05928b5045e2388116895f16042be92ba895b354c59b417faeb200d4991809d013e3894150817f1e3512ae8c3895b24b91266064807d930e5c9c2d8807d10a1124e064822d0eae5c1480b87fd0b6201f69a4807d04f5124630087810f0e4d2443e8b970c4209543e1448398aa354c5994479874e123c30083af045a089c5a48b5f16ba2d5c36787470bde19e41e643af8c02123c06483d501ce1e1c43e83af0c421d3c67444738a063152235d4f9054911a629e96be87af0ed49e58362863f2fa41968b0e82770ed49e58bbe80a31d049b5401380a2013400a813f0276004c26483d709ce25f4211829f0da23dcc4a4413592ce25f2009c015009a01440248135027e04ecb40871908d6128c7c184890992004c18f84690f810c7e14b829f08e5004e0098049064a01340288135027e04ecb40871908d6128c26e8fb90a7a0f24264849d1f062c9c9b5829f09061cdc47f8735064a0c7c190845d04da11e2241d7690fce1ea4a7c84798ed63a9c35344738baa3a7436885d72ed62fbc690446b92fa179410584b719861262234c2bd2d021c6403f80c9160202ec073878710fa082c3b38b3286df1d7c4bf42178b06085a0bdc28d06dd00fe01f8045007a40f201fd0fd227500ce01f8d671e7600cc7f140fd82f603f201dccb91fc600ec83944638d121c820bbc49302ee511a209cf4727e63e62208c4472065103e49a888a87e3019c23143ed8b42576a1eec6a300350f4645c88a0866b0cd464f849313050cd624a849115522b141938a5e856f00cc2b8840506690a4602286948087010c02095ce83570a440d58f79056e2ff44c3964883575aa40d58ba304422a6a148ca9118aa2fcc4c38c5283575aa45fc901718ed05e6aca937c80330f5c00c414f8eb60d7a00cc4a3029e006413b858904b24b9c00a83d1052213140bc414f89ba09dc2c485c3093a00642ee93b3054a2dc4973801509d20f440d5859f2a02096423885b1029e1b1c1ee414f87120ddc973801707a213140a743e7985e148c5c9414f857a0bd4b0d82b50e3e050c0a783e707da4f2c3fe88030fde21e430e83f10bde2e521f8c89b0a4630221f6cc2d17221ffc60343e7857a405c44f80c906c65c149f388050f0e02ec5e983c7161d0d8e3a9874d1a55053e15e8251029e227c5e28cad017606640f9414f874e0af4300836315922b04b3c814e86c70d8c5e38bbd03462c1a1b1c0bb285607cc0cc8cb084a3305c2918b88829f19e417f40a19702342403f8af88033131413b85890b86168c2cf962504b217749738019002e0f449d9814f094613a412887170eba12e40508ed914c60c2e036816b088e013a128c58925ce00549d983d1094613a40a78471093a5a040d58f7906162a820a7c5892a0209642ee92e7002a4ecc251836306ee267c0a794050ce1053e2c485dd27660964973801506c60ddc4cf83d1094612740d584e908e2053c546820b04a22c0481f8b9a84a316249d983d125ce0054251836304ee52a42e185a30bba09641bb899f054a006427485a10b2600c405d825106d20f7629e863a86c7128c2c4950104b21774973801527660d8c3388733280a267a1b1c2770b1252a42e185a327660f449738015094612740d5801909d216842cf85932c4a540412c85dd0062005c23885b106c602ec12882d705b20c8410a89ad083a14f4998425188e23b645938fc91e063f7c2ff90251fea406c80480f3106e01642be8251077a54644648145032e0f721b1cb9b170e2e94116901686172a745488a7b0bde49920d5c5c30ab606ac2da841d041e26b208cc5d30cc902c601d94a5023202c43df426f808e23aa109c489090e2bea106c20d04262b4456c851b14dd084e23c8bcb19da146c679420d891211cc5708abf15b62964571860714e1045e08b848a837f3bfc7878f15034a3bf20b5d021204e06947ef411782d6139c27484dd057a0824225820d037e227c5378ad714ae2b3c55e874f028e0cb41db80231002045c3cc883f111e4f64b0688d128a106fe2478cc9183a34245b28cf917a60e84b26832d076e03240a38805029206fc100420d8912)) (q (ReplayFast.packedGroup 6 0x23cc07287fc815700dc2404043808641ca052c0a50b9a0e5435c8259014a173417580ab094614f4226859d0962167c24e86310b0e074426e84e90a7e09e40fa84bb0b46190c18e82ef0ac213142d8829d0226086c23781630e824cc47858a63020e1e7c23c852c815702940fa84c5053a25f2052c0a5089a1ae405580cd02b62d82066c587089a158425886b904b2157426493370976136c2d186d509de08d413b893f129a195c17840ab899225ca052c6b9014a161c25d8259098a07d4055849d026a4d0c27a827f09d2137407d820c81571ae413b8279089a13242c384bb0b3a158412c855d0b3e12c405584851a4a327420b820f040e249c28580cd09dd02ae35c844d014a13245b0827705e20ad40fa82790b0e12ec12c84b1098a192c2d88471094614f427484dd0c761b1c0f780ab13fe0a92055c2bd015e4cf4a2a80ab03c2085412883af177226c46644215858e5c4406483e681570af40e1821507ae200c43c80ab202e18742f78a8a842b2af41288ac7159207de45f8ac083c30af410a81f70192255c12881e107ae1ff43f783e706ba1abc58c4215857a039c9708803042a2ee41eb8bc50a46339a10ac47912ae09440f0946683df1ae413b84a3089a02942ce856104b213a42588b6103ea161c26285b108de08543468f1b14c62c0c08380f90a590296226859d0ac21ae412c855d0b46167c25884c50b0e210c25d866d04ee07bc23a84a30a7a0d5c2749403280a254418e80a5164e17f478d44759a4a32749fa841683df096424e81ef04fe106c97d841683df07bc23a40a58b5e029415244f588ea4d0c13f44919f2605b485e43918722501223ec799107e223c230c0d327b20164230447b872e00a2230c74d07425144b06835b0cf215cca6c85950c9a219c3b487650f5a1b24448860303b90fbe39b84611b7a0fba233d15b257206949584463ac42460a229cb530ffe2d2a1c5c38b0d6910060d2905a87ff019c3f340b98b125c32056c0ad0cc202e4330802b02a60e6c66c41538db21b5c345405b826208cc0a988950116016a056c6612675029605280ad08dd0fe61fc89d71ed90fe61fb840323b10fce0f592db1bda300a167d011088e47920e3c66d038e527a069c229231e540a046ce31103e00ac046871b01a6019cbaf4273892256aa123c491077d0766064822127ae0dfc0cec80509261e1c63940f9844202ec1d740e5a692166c15840e199960dfc5ea403b81d24b84123401384e63e7c07081d901ca00ac07c801302ca061c045808907e600ec6698a2b0f721c8c3c9840101a5004e01581d901f20a7c35d82971f3e09d413580e5103e004c23386d10bae26940ce84e703c217d47b089a083c30f645dc81c3176a068c3578250833b00ac0ec80f900260a7c0728f9f103e09d49c484670da22694273879f0d22067207cc5530ac6175469240139f3e09ac13a81d9002637b42778893137208546cc4013891604342f28f9f04ea4e240ec802b002617e430680f91775004e245819d1f3e38c414f86bb0bca09d49c481d901ca00ac2368c41041e081c00981e107e622cc0e484f5152e2b9417c41db92fa108c41790f283b303940ec8adf03b60a7c139c0e512f9076e07082cf01ca3e7c15281db103e43ca0edc6bb049a1ee43c9819d1f3e05940c38ed507e5076614b8984833b172c072cf9f04ea4e241fc829d0d7603940ce8047005609ac1398e3108a6529c1ff84631bda1c840ec84ef0cda1cb49ea81da87ff3e7c13a83f9008e0674072938904d609cc7188453294e0a74178863d011a0184150802b0d2232ac64e83ff130611f46688c9b16d90ffe24a847b07fd114e0158a9518821cec3908e5b092a2732072c0e504e705941fc83f301c23e7ca3187b90f26067402382730185039622983f90bee529c33380e487ff2afc52c8327154d039622983f90bee3e7ca53829d05e218f41f980e128c61ec43e482951326011c04680611c624e24057802b00ea1cac531810705b603941a4878126d220a464583ff0cde3272395cf9f07f20fcc07094630f621ef41508a25008e023403282fb088212aa2fbcf9f008e0234032845327120fe41f9819d00ea0384a3187b70fda17dc2418b2704165a0438c82fb0346210419745f7815e118c72d89cd01ca4b8442a972709ce2d8a1fcc1831f3d0fce86383f307f116d6a41818711ad0fe686390b907f242fa2ccc8a72a4e518c85f44f58bea17cc2da85f709e903e62cc87c4812303e40484729891e5a02393c1990d9e0f6a38fc5970b2a464a338d16b04f21c7c394871d0e4e012c01594830ce11ca638e871f09724afc83684c71d46020a38fc7290e3e4a0a394c7272a721c9c0238a01030e00ac338c19d010619c4017472784f24b0439487270106019c94d97610f72204401a952125051ca6836872701061c7c94181cb09724afcb1082790e391c9e263928303061c7e221906c8e3b15f4b64431f863e2f1216acb5105a91c2601391c88b431684a7c4705804e1e2a381c59f29f11ba6684832d19911b9652a906889fb01fc27e84890f364b8489c46c384ee1e42360c66d2ed11ad69b980d51299044e02981128d5f122481f46a7827a0e540fe4695822a0ddc0fe46938cda0e5cbb5460f913a1f3415845cd8d7211345b0859f0b3a0742297c4e918a6137e1ca86d486e704c40f442c786c6) (q (ReplayFast.packedGroup 6 0x1fe43f2838480e31ec424f400b81fe44ec2be800a801b03fc89d857d053a002e81e803f1c95001e088903d050e44ec07f80370afa071490092cb0f621f249b480e30b920a143008289012e023c00680070f6e1fe43ec87bd0eca00bc088903d009a3a344bc800b23a204140f7820d0a9609748c38609056601c49a4821d24b9083689d80370afa4b2c3db88730f621ef4026823d0f5a083493980a5114649da106cf010b2a461c038925c83df0bec3e381ee80170a2404b800b000e0a146df82bb06d60c0431985ed056507be89d8377006e15f496587b710e60cf20e2c02f227600dc07f857d038a49dc052927329761ec43de8269230e50f417d87c723a2353c2619270838b00bc088903d01aa44ec01b80ff0b9222143d887c90512023c9f24111a27600dc07f857d1c95038e89d803701fe17242be92cb07d21ec43e49495207a0a7437e9230805f03fc2e4913b0afa42f4020802f01c6480424892cb0f621f24144800b28f1038e0178f93217a03fc89d80e324e652ec3d887c9292a40f414390bd227615f407f86fd039a0a02071c32501fe172489d857d0b62029493b888b0f621edc3da87c90ff221c4a4a8285207a0a7491886f90be20a041c18601038a038a017c275227642f402080ff0b9215f490092cb0f621f24a4a8289207a001c005808f005e02949398287217a073489d90bd00824b2c3db87f90f621ef49df838105fe0c9c7809186805f00ac023913b217a010496587b10fb21ef493b820d2b6249c48e88647022200bc033806509560bec0f5d61b03d503fe89d857d0692094481e82c7075e07bc07f820d24e2529c96d420da27649dc85e888b0f6e21cc106920081ff0ebc93b913b03de480416383490b9215f411e8e8d020a03fca0094ad05b60b8c1dd862524620d4437c849f163a1ec43da8871042a17c207fc2c7020a094481e804d075e49dc89d81ef24020d241e1953f0c4a03fc05f954f02aa19f43f5826d24e50f0e89d849f0f6e21cc171833da46249dc89d84bd19ee49c20f7c2c704a240f41a483c3020a0b7c0f7833d28010f0e85e83af24ee0b1c1288349078649c496d94ad05ba58421e1d13b11161edc439903d262e0a1a1d7c2c7069254ec85e8251207a0a1c0e682c7069254ec85e913b0afa588425d927085ff09ac24842c784a240f48e8834b050f0a7491842158bf60852128c5e5015e25f210ac69b0d421a8c17f420d90c255542488279131107d634b844e837f497493980132c09067e3948482830f148c28c8d2316f504067858b47138604040cf849d08aa061a0cfcf0b017a110c59f4187935e110c05e4101968e12744e18b471e16115413c80bd0202110c25341019e160a7c4e18f0b168e1754251882f083a269429e853f08b200ac03a8471052e175c2738187020214dc28284c90e260df44e9418783d22e845378bbd17aa16f45c540bd8542406488b803d052e4674049829f030e3dd40fa87b10f721d943bf819f240a083405e80df037d08360e791f0833f029490482a120320a7c8f8911703ea067c3db887319ee12f490141f5aece551490480a52409067e03681871eea0a8480c8297233a024c14f91f1222e067c0529205069a52ec14387b101be1d940dfd201093a270c2258455299247f20cfc29f23e20a8480c806d0392445c14b919d0126482480682f911160a1c3db887303d21bec5d28b9d173618443284187853e47c41509019222e0a5c8ce827904d64814aa2917b0f621ee43de87d90f26061c036819f24120be4742920307e6236c8df419f853e47c41509019052e09e4902826b22f6445caa287b10f7a1ee40c3806d0392212c2c58b471386128c2ea882f295614e420e86eb09e214920c3c18729062d1c4e1881f00aa018424e84a30baa107478084570a7e14f42eb89a505f61b2c3bb8b2280630b8c0cf4021804225942638035022e00c425c8637002a163410681bf086202d47d540318042259401a858d25ce12e44224021806200844b284c7003a00d42c68bdf022e12e41288637002a08540fa9120842b4b141d782c722d208547f843af9f8e41f410ac431041a0852163c16d058e3fac8b09147115a0ff433142c782da3e5c62584f109e61b448a94251a2b6457c8ac911d1f2e41e2018c021098e00d45ef84b9102e006408b80150062457c8ac911d1fd241e40b684311896453c27886d0804312e401084c7006a163408b82c704a24b9c00a820d06af119c86e42c7822e00dc263803517be006412587b90f260b1c1ab806d06bb069490e435786ae3f4486d843111864344375852686af069414c905a858f020c8308299244509ce0b694788043131c00e803517be12e4010416b8aee551c47140218aee09cc01081230d461ee43db87b30f2621cc3b495550c92432414c9048804315dc01b806d111606940b587b10f721ecc906840b0eca1de43b483fd004257f2139c273204e17fc21e922284e7020c2bb80a702da1bd494a416b80da05ac0d28431242d094612884310e5e418a128d2ad21aa06949524215a2ae45447cb9076841b0a7c27d41f5803a00d47ef9119088e10c41fe912322361634263829f295624b40f496eb1739021e16586dd2b32021a0f7c0d52c590786a76936a82c7157c977415b8eae0324139411388a62da207dd047251a10cc94240e5891e295a066c0c90786) (ReplayFast.packedGroup 6 0xc0c5b2825719910c0e27481e2860334243a38b65044e284450a8cc92cc65c1417fc801100e11f20f1ccc915aa340c246875905fe0ddc0f18d0b11aa0dec40d8cb718c21b9c24d9629183a02bcaf48f6283c70bfc1bb8ad51a06123436d884f1a1222345b2881b03c50bfe56a8d03091a5aa212bcbd304ae148468142578dd608a43a688d5076a2004447883f0f32201c5088a1509ba33e42738d090dd211820f8c4dd19f1078e12b8bd2805300a45ef85e50c024cbca0c8abd14ae07c47ad8b3d277a2a945d681e308f62acc1bd8ad880532f7c3ab87490e9e33340148cca85fb040c00942c797be09ea089c1131611035e37c80d6858729bc24b8bd2855b0ab401a8fe0855b040c223913284a303542af41eb83d60944220923483d707ac92a4253845a0712128c25102064952128c0350821076e12881db03d7040c0f5923484a30a8492a8441098e48d20f5c44108864954150903283b740cc22392548247100c13a8fb6808b094c12887b70a9a2d6201fc03f05fe407a01fc1eb05aa3fa42c183cb007e076c96587b30ed21edc3f68325024641744c694890666411c17d804507a507ae0f582791e1907ae16a8fe90b060f2c01f81db20c24b2c3db87ed10e60c940918301208e0ab4199833d05f6521c2b4801f1ff60bf48088647097a07aa156c2d51fd2160c1e5803f03b64b2c15687b710e61ec43de869706520b1a156c2d51fd2160c1e5803f03b60c94091844f131a09e47868fe903b6418416a8583079600fc0918301208e113c192898d0d2e168416140459fd241744c6804483b70b541e5897d05aa0f2c2c5813505aa3fa42c183cb007e0c0c13c92cb0f621d9438387010be6108c0ed826b1ff5076e82e82d50796076c22582ad208e004c02f8890855b0fbc156430385aa0f2c052961727e63fa2180c3f7096d048e0918301014a417416a8fe904d6234c786412386020b547f48583079600fc09182ff203e4b2c3d887bd06563fec4ad904712fa108c2c594ab053e1c12180c12305fe263413c812305fe407c4c682d51fd2160c1e5803f25961edc43987b10f7a0cac34b8f0d058f0c0c83094270b26152ca7c88a520bd048e16380a520ba3fa416a83cb007e15d409192cb0f661da4a44904712fa108c2c594ab2db21c1c38082ac858f048c13c905d02463fa4022c2d520c215fc1e5804510f633bc3db904710e60cf470a85510ca21bac09a412385aa0f2c78682c7203e05b47e8812320ba585c16a803900360c02091cfe905aa160c052906102461edc43984bd067b4184aaa905a860709b47fd42c784ee0b5478680390796585c82e8fe92d8a0b1a180c4c920c10bfe5ef87fb05ab40f42628fe920c240f42638fd1207a12e420042c784d23fea161c44120bd04ee10595dd07522a7c09d8c5284af13a428f8d02833b08b4064819d0769039624584e904ae0cb45b284e904ae0cb4072425795ae13a45b3848f0dd104961b8825f005604920d9c2c704ae3e8450382c30366402a161ca070a3e0b0a163cc99140e13a428e8936858713a449b4257981633247d08a0704ae14bc16181b3198a144c64c42c3940e3e8442b851d1931095e503894b1f422ef41618ca70712095ca158c9885873e3c503894b190e332c33d874f0c020b0c5de819903ba1b3c6668fa1064a5b5a0eec0c903ba0f6c3eb83031139095e665802b1f4233243a7894b064a021c7d18bbd04ae302a043c02b0242021c9bd4179826205e2161c221045a2ef215dc0bb183d01760e5805d11150ace2ae82612b9500f6a93824b114e00f482042ad89ca135c1ff428985423f74221810322110a1e2c0840e850b160438e425d998e321c66582c316a5094637c83e8843b3fa4223915c80a33dac5d58050842b16ec20d420d8b6e5b820f7c5f50cd50716b4f861c837f17bc6744185aaaa20e4309417d966256dc595411180320402081c4c5004103fe7f78443227d038e166961a812f05f40c2882100d21bfa04ac57102060fa2047c5890b8501c62638002805f17245ec40079f6e291c7c34003800646a414a800712f9009e51f8801111e1b8a005c36906ca0bca003c003052e46a2001c00324ea001c14f9230800f000c93a8bdf2276001c93b800b0dd6009c9398989012a229a013c00b000e009c3759277227609e47c980950245009e89d800724ee1604001927517be480434b826d049a1edc3fc87b10f7a002c37582a10b4240f425581cf06520e1a005c00324ea002c150903c801744ec00392770b02000c93a8bdf2ece1ec43db87c910e6002c9b6854d004e262437d864e804f44ec00392772ece1ec43e4800b26da17140018bef24e9002e89d800724ee000c93a8bdf24020d2c8e8800b0d2e2624006c7a929f1002e1a497670f6e1fb4439837717be2dd416a82fb06620dec3284007800649d489d8007207a002c00680a524e6229c3d887c926da1714572400da276029493988a70f6e1fe437581cf0709002e003803f2276000c93a8bdf2402029493988a70f6e1fe43d887bd0b160ddc01383490696474431e953b217a30d421181352ee21bac38387010b4a0e1c2d381bf065212aa003c003054249d2001d13b0b9203fc01780071f260034918800b000649dc0529273114e0ab43d887c90512023c37e838503724c8a001c5c90afa1be403887c90512000c04792cb0f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x842093c12707f10d16903912313e64fca17ec1cb0dee1e8a15dc2bb2d010a06274835c82ff05fc13c82d882ff08ac16c8281037205fc080428184560b6417e834520320a748f88295233a0eb49039117069a1bf414d91bf04d645ec78d899b23fa060c03682812c4255941a492030f622514a564345845602bc08042fd8456000c245822b05b213a417e801300ce54e405e96e885fb08ac00192050292185c05e920684570b6411582fc867f12e402042fd8972131c2628279022e0102115c2d9098e08aa16cc2d91eea0bf40818f7c85fb0b647ba8447006a3c0a16cc2d908820a847be42d988863c0a169c4f90dca10c49554215836604020cac4e326d60b4c4be4191819206640ca860e82af3154548848f032205f410a815709da0b6210ac4e715223134595807f067d0646626820b18aa2a445f980c90ece068c43e8b2b0f0e055c5cd82210176039a0abc4e902ad05e662a8179189a2a440be820b09d20bf459541799522315462c81790d7a2e6a0bccc510a22315462c8a91091e14bc5958bf3019222d443e8787078e31320abcc4d026208cc50e8c5312ba0854091853b068a214c03a883f03225c4c0a181571866313c34184d307ee05e401a84a3000505e6091834500ea05e21a2ca91067f314c62a839f01922fca17ec1a317e50b665cd8c530a42316210ac7510e96082c62c817d89ce05de0c4810f82a60ddc08781491526317c2658c4c821f0624717835d02a60ddc3308697021e0c9419f834502fa57740bb8a9b18a611fc61b41778eaa05da0c4c39702a7054c3308bdf0e2d054e330875b02a61c4a066c757019905de19296a902ee06220c5c18b047d02061c480808273176410a40c1818204e2069c32d01a50b5e5ef82a4856704c41f1428985124442151c6711f89075601b8940831f0e64272413b87fa2342091c12304ee063c1a0832509d204c40dc81651c5e04ec2518035000623940ea896c827713a40568e2f02760ddc1b9412386820a8c091413b8416577409d9431153e0ec450e42a389d200d431188ae824709dc274848b09d20d7425180030882048c95b42978bde2d6a097c497025e52f2006c35d001a040c12ccbdf0759003627484211f0600341d9420989ba0e32010c02104120d720bacadf08220522010c29f05421274010835d04f2040c03a825902ea004a12cc5e502922a4c62d851b1899008612c802103d223645ce402184b223640f48bdf004202940c2947305f9008614b802109990a5e2138bdf09723d342d4835d06c213a42144259884e131c0828bdf093a01c426484bd06ba139c10582590aaa161416c82a328aa1fc212cc49d17be1324263807106ba139c10584bd04b20a8c347813484b3109c24e8bdf06ba139c08294f92a02096415982d7174e08144d08119852e0462214c4e7183d109e1ae84e902061274210842717be2c9c7c185a9002653e438185a30639109e0018bdf088600fc747842924291086273835c88370ecc7c143cf80223f521d9c20b17be1c64b4084831082068c59543ad854204021cfc49707665c9a1aec48b09460cae150844482332dd43d48bef08d60cac08c42a39afa10841d64287884e2af211fc2ad224d009e1948026830b029413d4081951e254c180404180820d5c1cf835d0021010621e804122be45648ad85732aaa0f0431580f51102221c44181850f261da427884f3079e453c01f8de922ba09ac87a823f0b2e352c2dc4041887a119c2bb843d0836010443d87b710e60a1c32880810df64acc92582a3088b00fc2218103000510f6036808321ba436c5cc9078873f0e7c8ad435d86ae15dc20d86a306b9106e95a9621039a072c927829d007d0046008806c873f196488e41fb874e03240fd40f795960e7c44b8aaf15fa2b6407b8afa873f2abc20d8afd06ee201c5658809073e2bdc2748a6488372bf41948aca864752eca0a809485231c5c186875d0e2a1b64148841d002a286ca02933d034e0c8c7ae4417973a146462e42918e2e1314a0281a70646101a007ca43001d033630080cc80870a4422280428823177423b8acc881f11048ae440b8912121c54e4401893a2b7c001402b8056380204bc02b012d054e015815287ff00ac2ad43f980561592007c02b001d0fce0158fa2821f00ac087439d80560e72090c02b02410fbe015868487cf00ac31a43d3805639ba1e1c02b1db10eee015868c835f00ac0d7412b805604aa1dac02b1f4d0ebe0158c9c875300ac4f143a1805618ba1c3c02b0dbd0dae015933e86cb00ac38d433d80561b32195c02b0d550c0e015856a82a300ac0a843018056159a17fc37708ca0df212bc725064108ee17f8f810476095c2238f0484af00d412b8f8085ff095c2218f0484af0a842208f8a8477040c7c5422387f2474c8e683fd1ec907c636e86c083c715dc2b891328293078c68181490a2233fa0f1cad509ce34240f18bd3199207c4274966317ca2004447883f0f321ff45b28223029233fc0cd964d0742137467c814706b6034c9ec84a528a208ec03b80cb0edd07c666481e304ae13a45b241e389ce342466484e916ca598c0d38d0b142228540f8822905fe540a0a4c1e309ce078c0a48d0b0eba1b6c181966318c21b048008bdf0546040c08041498606078c26e8cf915aa0cac2738cc916ca34243a38147065a0c0434a81488657) (ReplayFast.packedGroup 6 0x16dc3e78775202e095403a8377019e41444d181aa82072fe40a08a9b18ee055c34388050f0e040c073942d2b5609f405782d715360e6405d839b1745050654d8c7702ae1a1c40188790eae039ca368bf88207040c54d820b18ee317c3088156820705dc63b80e706ba0e64251922081972fe454d8c5f18ee039c0ab903f041605f406540fb84421c9a073c48f08162a4a065c1570eae13ac06486010196139c24580e71cb23e241cc40e782ae122c073971918be0ddc28e815300ed039e24a83c70f125ad2065c17d166e14742738b308147032cafe40659dfa3c942198f2c80a3066c0f94033888e5782010c3d121ed003e2748021006619b4330800f1f061c64b4084830192069c15e84710576039c3c3887d0ece082a007c0330cda003c02884dd014a13a40d381011c42389414e82a11f7205341484051898a00ca007c033098a00cc13b8bdf0cba19a4010849d067a198433684e9034e09d41a38269001e028c14e829303a205841e98195082d003e019866109d219b413481a7057a2f7c1c88277064a008424e86690cba192c3ae830d0522003c22a84072cd2082c0bc85b72d2100ce274802108e21d740d38051020600cc273806508360962032c1030bea17942d8863b0dba055c12c968109060194129403380a20a840d3802109d201443ae8397093a5dac26e80fb08e2040c5ef8101072e1c4c36e8a410d5a062422582bd0bea17cc2f286eb05f2282408a84bd027e0bec1b283bb04c2207c0a183e70b6200cc0a489570c3a180443a887f269205040fd889d196628ec5ea8bcd02e2034c5de414182922b5c52b904b157900ce019814100fe05c405d8519138e2de45bb8b1f0d42333a0b8c2bd063e2c2c5828aff0c3a06840fd887e8283050428c817114ed05065618a5d065a2bc2019c23b0066050467081cf02e30c7c536904b149d050615e814101761e6c0b88196806700cc4e38f0f0c723bfa0cbc31f160e5cd457f4141a5c221e489c861d063d03ee3ae802100a2127408183972ed61f4426e81a709d20f240c4838d0b42117434c84cd29ea0b1a028c4e900421d740d384e709ba0144b7b803500321c5c1bb835f08e203ec60f968109060aec7c187190dca16dc064946719b503ee387835f041614a428c8c5d2dfa31ac27e8b2e80a31374b7b938b0eba0d7c38b84e9034e01440d3875d0e1e1b5c36c835f099a03ec32081e080cb307c6a983791651008601081410eba069c27489a1040601944be94ed1e7a03ec25d92fb053a0a442fe840b04fd03ee3ae87f32aee13343028a3280cb268410384e909ce00840a0875d034e1bac08b84c5006a007410e87f32aee1c3c01f84af08da0aecb49931b14262ecc07d87b10f6e0d1c3de887305f6256c46282cf062610c48ca40218282069c5ef810328a6065c71285b500421c343308101183e067c46c4021a8a6065c0a081a70b6a09e43ae8bdf0a86081c1028103004217cc2fa83ef099a01945d38b2704b10196032856908da0ebc31f873e832f065c14f8152832f17d40a080210eba150c1038197053e076412282c683b31c243e8977908da0e3416341978b0a5dd20a0c75d02820764415875d0a86081c0cb85f503120e5c5ef9775058e0d9c52082f905e61c4c13081052735076641581030d26069c712881f0da2108a0cbc175065506461ae882a81d303a45e3852319d21b6c0ab83970d8103a6353820a816f041c3008a6301920e9c05b87810f0e4d2443e8b970c42075c182869d191d02de53180c9078e06ca000cb03057a041c3008a6301920e9c19281d916ba2cec482890103ba19ec0008197079a4b843e985e701ce03a405b819083bb041c3008a63074e2d7459d867b03b907c62968a63164e0e5c0f38107072a50ac58141e792f62d04652415b820e14b43008a6301920e9c59381b30d2207c40d3823503ce0ac40ad827d044e08b4b90897b16ba2cec14b86c70e8e19ec1e641e78c0203243ea93490f0e21d41e38ca1116a2e120adc1a90d222c9c1c481070a5a180453180c9064a0ac413e81ad03ce02bc0ad83d512f5056e05783f90a62056a0f8cb03057a1a445938389020e14b43008a6301921e7ca1580e70f021e1c9a4887d056209f422282a50bca5ad40f8897a888b298c29680c9020e1a4415e879f01ce1e049a48b9704aa2c0ca158b2707120c94712815b030a0a8472b897a887b3a4c89f440f814a004a1adc03500060a8420742fd9d6257f411380cbac0a5324a4694d9019619e4972878301cd084e37e86fb054505ce37b892a8247048c15941298af20bf203bc1291a0e01dc2748b6880ef01dc0b281291a0e139c5bf407780ee2b640a48ccd0eae084c21e4077999a2b6403b81490eae1a1c400883f111e1114686844d19f60d6c069944528a218ac0b9876e889b04a426e8d06888b04a42738d0682532b640a48129064a111403a8499184111160a48ad9073e032461043bf91620efa21ec229076e20043cc885f28750b0e1618bd08853185c0a44427a27e47546a7927a8823274439843e38df207aa1d9c0c9044e0ce21d8c35d2e86128c245827e84471ac401689bf0d02263c11181cd05350eb611a8c80873331ec2f78c76852f0a5c5af430386060c6a063c0c9018e569204ac617080a02521b9c23f22821be489f43618cee2bb20ccc19913f90d3611f912f2756)) (q (ReplayFast.packedGroup 6 0x32401d407d8cda0032011c023023a305453f80b11636089c609807d001e305c3a484dd181630342db807f26061c64011807d001e305c2918b890d4e145c60740b189d201f606b8c110047047400680b100460d0403e96d7017101f6058800d023a04c401180c500fa148c5c7407d801a137c011c0b10046047403e8b208163008c006800f09d22c940588aff0d4e145c58f40b1804613a400781b90161008e0118125001e03e4545811d02a9049608e800d0046064405c4023823a01f40118a8701f204c485d8c1a8047145c0928523034a06c426e80f921760cb400687570d4e2e348168022836303e485d8c18834b003408e8b930d4e3092092c11d1512069453381250c0e2a020d2c00d0d4e145c542417da17601da0aacc2f21763082098c07d185102e605c8c2a80fb01f405c411d823a035e03e80d6824b1374541411d823a148c2738b8f001a03b61a180ec823b05f42738c2a81f303e403e8c2c81f300342918b9101f21a9c28b8c2281f3309c37580d681eb32fc00640d78172147428f8b9501ea0ddc06b800c81eb147460b8c2d09962a2a06bc34303fd02e605c80d681db0e540ff40d78a3a30ba062c0c501720d04b6a40c58cda02e6062851d182e30b424b888d164a086426583250652003460280d7172a04c405a80b881af0ddc1bc812518110316006851d151614e40c840b9826208cc0aa88ed2e2502d6062892700ea0e7a058cb250a462bfa049cb5d16222e143ff8b4e811f034c15a80ad2a0e0e24089404f829217bc03b40199b7209dc052800d0d1200d41368279015a0a7c25c804f0106023c00c8ff1204e3c54833857d014d006613680a5001a36e413b86890972013c041827900323d2489290f9220a024c8b2401984da029401a800d1b7209dc34480ad053e12e40278083011e09e49628589016210fc00c92b48163092c3dc87790f6202c405a92e6816315f405880a722f902c607a83c100ae1aa48d0816d016250ca047c2a320da45ac8dd92bf165a4662027c26d04ee36e405280d3001a02b41c484b9053e09e401a92c50d12023c2c092cb0f621ee43db87bd0f2621cc06b804f0bc603e414c90e5210a42341e0955500ae1a5c35480b92a0203b4866894305b503e67eb81a520c9035e13682771b72029400680ad0972023c1cb8279006a4b142d8844701ae160496587b710e61ee43bc87930f621ef437b88a52d6219442a6854b1ffa4084787869707d250cc0b6805704b603e408d40d7a58a24ec7e9408f84ee02946dc80ad053e0034344803504da09e404791231e8e3fbc87b907f2206458c049c0931ea1023e13c8035011e111c77f408f8af209e46dc8035258a09dc052800d0d12111c7ef8fc71fb63fac45d816d048217241e0862b01ea1a5c08e808f2a461e3205bcff10862455a000c0b70001001e00380032d7e035c0d841c588aa4daa010d13f0042459a0d5c35d094625f20cac2770329069e920923b086640aa0cfc137001905760cf80ac82b305640ae83f918d106861c4800c833f5c1c06a419ba6d600641694197872a00320cac0a5015906260e58f1482f3003c2514177868200320b8c2c30a690586143825c82af131c069414f899203520a0c4c5098e02b2097c2f30019043e09e800c82070db436940e79fde4134afc960481ab0bc400640d385ea0032065c06d2246588491240ad85f2003203dc07d14ca01ec2918a4e80fb003c1ae882b001901ee006807b038e299203dc07b072a04f40fe851714b901ee28e8a5e80b703540ef82f2801b00340ab4023845a0edc400888f107e1e640a393d928a2034ca22802300b201ec2d983df0f1e4c32006c00d015a082a006c07d0196039c02d800f001a01dc81f84e9166d0036065807d01ce08b400681030b6e17bc0e24103819601f40068bf50eae22dcb82400d8d2e01f406580e7045a016c007800d09d23e0c72c917917e9003603e80cb01ce016c81f84e906ee01f4065805b001e003411685091629032e0a480ad0416032c59986af00f9032e274805a815b139c02d407d80b6139c02d84e92d0229440ab820b153a039c1c98a9f1525016e03e805b015a29a202dc0cb044a01f402d810f041629ec300810282470a2c63c410f80fa032c2908aa106ba053c28a8a98815b01f4065810f015a1474550410f80b601f453d86010416032c0ab8231020758c4549407d80b6039c065815700fa040c105888d025e0e6c0a080af021e2c540918bf482830e6c28380eb0a8a099496a8410825f032c02d80e7025e043c11784471d7904be28f8b86821f03240974103821e01f6065851f00fa032c117805b01ce040c2758601041658c472c8ebc80fb01f4081805b02ae1a1c4018879100a1e1c07380cb0eaa0efa081cbff0a3a032a03ec0cb1886040c1bb807c8207055c06584cb00b501f6065807d0a3a2ffa03ec32502ae032c02d80c90a3a2cdc2568327187a16b4135807c80b738bc0ab80cb00b6147463f405b8282040c59980cb0eb22a74117835d2d520ddc1a9885110aa216c9a492e1100e0edc192847302aa2fecad5882d015e01d402d964102c23fcc9c04161953a2fec064944d04fa0abc12a818504ad050608184eb1665040e0658759153a2fec0648f890291032e0658b3109d6082c0818fb515362fe40648c770c0205540ab822d02060c94073835d18be) (q (ReplayFast.packedGroup 6 0x1a60478009054a02a401587c7007609ec11c85c700d215745a8828b025503c601d8009005a4fcc078408f801a023c0158009059204dc082800f014a4dbc098811985420462098c00f004604c427381510273157c2034105814a5704052835d26de1b0c0119701016213bc1ae86bf0d660e842ec8406811f00ac04782e70019023e015800d004600240478137001200349b7810501720afc01d827b049a1ee4408825f027103c60f5803b01e208ea09cc00f007613740a88fb9047607ac45080f192521094916408f86ba00349b78023011e5c04058408f86ba0afc12687b710e61ee4408803b047607ac4508dd7247212f4b5892328057002405680a5001a00ac01d818528fe023c0b2800d0b321ee43c980ad007613a43368a31005a0b044df408f8012003401580f1011d046e007815b00ee1bf490340f1801e02b4052800d00760614a3f866701de4fcc0d98077017a0d1437e89d281df003c011802d029a056c0a1408f801202b4006866d001202b4052800d00560d7400680ad00760614a3f8667097603bc9f9808f005903be056803b030a51fc063823b042207ac8f8802d2629031e1ae80230076023c05894550aad02c601d80b0811f263c0a686fd03cd00ae00480ad0076023c9c0830f0076061413084bb0cda19bc01583c4811f023c01140c58272116410d40b19772070c24c8bb6811f002405680a5001202b4337866d0cce00ec0c28319058a18f4056803b030a097c130808f28e6054424e8175005a46c2047c301097600ec19e808f09ba05447dc802d0c16026a047c6b709ca0e1c1e2400980120236171800c80130024172800c810f0c641b24009853a0022038c403083d017601d87c08013002416e800c80930e5c0474009853e00249f9829f0091002601d8049001227043e0897d07ee127422a844121990026024803b0086280496587b70fda1ee43c987b10f92003408087c126d60e3c4be83f702da09cc344849d13e2002408d80f101de115411080bb0556347c06390048093042402e80490076010c50092cb0f6e1fb43dc87930f621f24006897d08e204040b6868913e209cc004811b01e203bc11080bb0556031c8014049a506481c024904280bb00ec817404982da017201ed0c124fe14cc8c5403b801a00ec09b803b098e09d401d8183020209e401d8275010e139c024813d08e2060c01e87b10f7a008ca08805501fa003c13580e305f626642ac82e302a2076c780807108863fda038c04908e200ec13a808709ce09e40c1803d0f6e1fb401180fd2822003c1358075027a132415e80e305f626642ac82e302a2267408e4049807609d404384e72822019c13c804900ea004c9f9817f00d601c2043c087098e00ea043c27900765044251848b00ce004c9f9807080d703940d9808d126100ee13a808709d2021c035804b001e09e4718881f2bc609ac01180c52952286c2b785530aaa0be4a8394a72c360ddc1c482bd05f637b41b286730e6a1cec0588471093a0fc420e815900ea0f2c11584b92c5600ea0acc3a7029201dc4da86010bde3d6c1e686cf194d00ee12687b70fda0af403a811d024a0c7c26a80bb00760f3c0778167119d049630085b70812328208ec33107ae20143c3882d15fa148c53b40b1809602340ba80b081c7008c00781b302b6050c00040c58676131407180c480d7021c274806a81f3079c2918b02819705244da8f5b265e2af2035c08701f204741d6808701f204740fe8235037201ac24e844b08e20be432580d5004609ac13c859909ce38c43db87ed0f621ef43b2800f00ea057417d8ded02b2218c1908e970ce62ac415095390af6079402a8193024a061c0bf84410195061e03a8187028e064403b93f30bde5ada0a3c19916b6335c5638147044e00ea0ccc32d169a0dec5c141918e9e1804b11418786660cc411481550076051c68d85171a2d055657e837b157104960f582111e02118a08ec08709ce38940928e2500d6127407c82f9004609ac13c80870b32139c71887b70fda003c0ae82fb1bda04c4572858b29561ea42e98e130506083c286811d02a30df40a1cbb503862ee40d183d8823b047464b89d2823b11c4007811d013607ac2db831f030e3372098c2a51c6a4daa035c0f904d6021c718806b02620eb40ae4131846a0564190872d0a8501ae07c82f9010e139c0078e2500d60496505810d82b60402035ce2504d6207c718815d1bda01ac152899f0bc2415a035c32b15ca1ea40ba85d10baa01aa07cc02304d609e4043859909ce1edc3f68075053e0e241ca8293053a25f426e9601093a11c415e8377001e040420f936b019e0bec086864b05ca0c6c1e1831d02861054339811d01f21a9418f84d5017600ec9f38198823b0cc41b18187063e067453b410d88ae003c06984cd0a7a218c1e9850081f30af406b832f01d607dc55e40eb8c021d3c1d381a3019201dc5de8727194d035e3a7832d033a01ea067c6910003041c0f3854714c61d24367819d0001031606980b98f8a1d7c1b7865a8163012c50d833e810f021c0258a1b0916128c13c833e810f0d7413c80b1072e07bc17c80d501d606ac023826b052a3894a769743010e05741d480ce816302c40d58047053a02e405f8151074902e602383b08163128c13c810d004606ac057953900ce004c0a4807707aa1474569403b874e) (ReplayFast.packedGroup 6 0x12cc2908170800300a40118395072e0e24003801905ba00ec13d82e506ee0004067801f81721d7c00f85aa80030e2401482dd072a0e5c1728377000e0064011833500021a5c01d827b28fe0a1412687b710e600f400b801f1a7e099a01ec007003200ec16d86250ca6128c495402980460e541cb838905ba00ec1718377056a00a401e830f00ee05c40158521198d00ae03b802b0ffe05c201ec3950052001c00c82dd00460b8c14e839707120b94142824d0f6e1fb41bb803d029201dc15e8019007609ec12a81170bde032a01ec00700320bec01182b50d2e0dbc25181710cea00ac3ff96ab066227aa015c149007632d424c8ab28053001c16e82e505c600a425c803b061e059400c827b04c20bec142824d0f6e1fb42708d0f022e128c1ab83fb137a0cca014c0070972001c16e803b00460b8c14e92c505ca00a4185800706ee0b8c1728397072a006400e8e3d057a0bec142824d0f6e1fb43dc8793007a0c7c08b802b008a1a8c26a80bb0dc90116050811c805700ec0418189053200aa01ec00706ee0b7417182e5072e0e5400c82bd05f60e24142824d0f6e1fb41e582b50c02045c01e8083008a16dc1e7844721cd01163f68873066219442f78f10807b00f406b95eb024900f615e809302da0472015c0a720cd00a600c803b04f61a5c1b7897709464a24689892a801719b41be4009801242fa003c00700190026841943d1e41001e005802917be0b7c13b82e104d20c940118009056a001c0dc803b008623343db88730f721e4c3d887bd1402141c9f9802b012e00f437c8076805700ec021823b042207ac79c917f24721b1408f816b0192089c168943c800f00a40058277066e0b7c1708bdf037200ec02188cd0f6e1fe400480452d7e00ac1a48385000e0eb4579404589460eb44f040298052002c16f827705c20cdc134834300121374022829522010116007800b17be00ec16f804305c223343db88730f721e4c3d887bd066e28040118009056a014c16b804500ee2784165828b18f2015403480970df200f2022c0a90076002c16f805317be010c1708591140200244f082cd05960a2c1b4828d18f202040428045131e0dac0c7854100dd011637c8045041a107a042c4ff0ed5020626e802d2d7e11a42e7845b031d00a60058029052a0d0415e8bdf00760b7c021827705c223343db87f910e61ee43c987b10f7a0cdc1348a01064a008c1d38009056a020404783490132025c01e86f9008a228c1c1860112f259c43148627098100f69f9803b0086430493f803d0826462c6e48085287a0eccaa84099a7e600ec02188cd0f6e21cc3d887bd0f92280411d821103d60eac91c91a31e7245fc0b586c520460324a1e80990671023e9f980af00162f7c01d82df00860b8446687b710e61ec4500802300120ad4a56808f012e02c431294f28163195445186eb14d6265c379940b1771025e9f9803b008623343dc87930f621ef4041928125063e6c8c68dc92d8a50f405583b32d75023e0f583ab2472468c8bf83e1246502060058029052a2f7c01d82df008609dc17088cd0f6220c419b83410686002427784cf01020b3416585d7011e128c01d801311ca283c04b94bf1c86122c4db409795e6000a047c76b141e1332040c00b05c20b7c015c00913c100a6005833700120b5c13e8341057a0d0c1928023005200aa034d3f3007608ec10881eb20523ce491c917f02d63ebc0dd83b3287900ae0b081490bd650b41888ad700f6272c55240298012002c16b834104722f7c01d82df008609dc17088cd0f6e21cc1a184ef005218942b182cd081a13643b5898f114600b2014c00b06860d04277833700120b5c054803b05be014c11c82e117be09dc2c88269004600a401282cb0bb6177c38b87610286063c016402985b6020414583e518f21284037801280170034005813d001202b400589dd001600ec2168009015a0614015808f017e00a411a8069059606a43888c7880d3057400f839c8053002c0348009015a0294015808f017e02bc01d83f3085a16643dc8793030a18f402181b9004600a40368b0d049231e40d4895304c619bc180408f801202b44ea800a805700ec004800b085a02b40c283190cde00aa034c0ed001500ae18b8365077602fc147400b80160032014c03b11de298c4d9810701921d54123400b8056002c04787c700125702005c0290012002c1ae800f0231002e034802b011e0024005804d012e04c40ad97431e35025e02683b08017002c00480290056023c3e380692a0204345a8400b811e002401482a5015201a4136802b0f8e002401d950109de2d4425e813f001656643ce815f083101a62108029011e002401587c707fe1cdc0a9826d004600ec034804d052a139c11c8097074602c409c409787da1e5a034c0290b8216fc0478009054a02a4577936a80530034047802b001201a409b803b0542359c1ae827b28fe095401184e701de06cc0a482d9017a00a4238848f08ee10e461d813b203501a6047803b04f651fc01587c7001203c403495c10e2e00ec13d947f0046025c27380ef02a24fcc08d4097897a1c5c01d827b28fe008c05880c712de56645f34069807609ec0158009054a01a4099809680d3023c00482a5015200ac3e3803b04f651fc078859100d2003c27380ef020a020400585a70a7a04d2082c00f06f9)))) (q (q (ReplayFast.packedGroup 6 0x9ec1ba83ea802f131c004c005007600040698185014a005c004802727e60f2c01d95e50806007c4c74027800a000406980170012029446990e6803f15a44fd92bc801300140008017001247548608359240d005e22080090afa001400080d5053a07b408480f304e60402004c005000213140694005801a00ec5ef8005003e549c3db8873004e002417482ed04760a8c000803b1ede084c4624009804e00ec006800905d608ec0028bdf1e5a00047b7801f0b060c549304009804e2f7c00b800900b9009e13b800d003e549c3db8873000a005c5ef802705d20bb49f980010076100c50c91eb11ba4b02013c277003e009c01493f2804b2f7c012936a80530034175801f0b06001400b8bdf000200ec20189c5143247ac0e69260804f09dc00f93f3001a000417b829d003e005c5ef8070803f2f7c00b803b000a3e6401b800123aa09dc134857b24fe462c96587b10f661f243b287bd0fb21da4a1e954906120c1c4378003003e02bc14e8295246e46b4a9e834b05520a9c9368449084e209c41484512992093c931401f800649fc2bd803b1f3200dc74d800123aa410c0148d6109ee5544300874f0c3e037406c83cd10fa18cc0488200800b00b4017800d000a0ba401d801f0476127c3d882ed052a10ac1288026805f003400282e90076007c11d849f0f620bb400b80011eca3e6c0178f55052a00b601d8045003f110413b801f001a001417682e9002e0cdc5ef8001005a016c02680c3013e0274710855f097a1c5c08581af078900b601d8bdf002e007c014800103da003400282e9006e54c43d887bd05da15f4192823d04d2107c7ae871710b200bc37c862d064619142f485b3007a1eb4aa49551285a280a014c401038a138a00fc277001a00141768001003e005c00180372a621ecc3b487b10fb21f241748bdf04d20a5402988bc803f09dc006800505d2005c00180372a621ecc3b482ed17be10fc3be901d012900162208004801300240064005801a005c01d801f000a002479082eb047600047b2842f039a3e4414d8ca91ea90026000858e800b110413b8029000a005c000800d05ee007c14a800123a607ac8d588ab097649e2002c01f052a005c006803b008654c43d887c90fb21ecc3b4802904d2014c001834300020bdc3368ca30c9600243dc87790eca15f45ef8005005a1bf403b402d800200ec111840108aa10bc0e691a70536473a002c017000602bc5ef83250076101c01682fd245a0014254402d805a1154200405380023a0443785490a9645fc8b982951b7e45b2004c01700520844006800104ee42fc6e39091003e00ec02195310f6e1fe43d887d90f7a1f241a082690012420c18383092a920a54845829b0b920d2c6df82a9054e1bf410f81c107d225e431983da80530a7400fc441088e005c01d80432a62007c3db87f920520b5c73c86fd085e0e14268903a803f00a413b8017003d00a6014803b008b005c5ef87c0807b111c7fc402bab620aa41538354805300345ef82eb0076005c021953111a600040f6804510b1009e000803b1f623da40178f58804b32a416b4017801a005c0008664802f0a74006802505d600645ef82e900764b1446687b710e61ec413480011d42007400b8f4f1e263cb47d280f3077a017c35482931ebd005e01d803d002d009600682eb00322f7c174803b258a23343dc879300020094013802923d5009e00c8aba804b007400682eb00322f7c174803b258a23343dc87930f621ef4142826906820d0c015802500a6009c842919101e60ef437a81d52bf9009e1bb943d2a9221bc1848389072a0e5c15e8027003a43341fe815880a71ecc3b487b10f7a2f7c1928001212645d48ed943d2a920ef437a87a72bfa4d7c11380d105a20752012cbdf00020094809402b801a0bac00c8bdf05d200ec96288cd0f661da400e826900561c7c74087b10eca0a141a08325072a0af4223904f07fa028a015cbdf04d2003401582eb00320ba401d92c5119a01163db8873007b18b4452402b803a0f2c0008d31088e21bc16a812d201d009600682eb17be0ba401d92c5119a1ecc3b487b10fb21ef414295f5004900a600c90e720d2009e0799490804b003417582e904d22f7c8368fd71ffe56b4ad885332a9202ac57395510d3e089c30080c906aa0a4c803401f97be107a00bc4471e29001e5ea8baf004e2ef2000c00d000e00d400040158596048a000c001003e0b5c16f8bdf05c20d041a18015002e001c25c94550692074c55897010972006414283c509ba009404d8019050a09343db87f9005200ac90f89110b6e0b4a015c07f007a00ac1c1836115f900f61c08a770cee29ca015cc93039a1be4041402983d60ff40d34025807608ec9c888f72c42019200bc01d000d005619b8017002a009416d855525ce001a00bc007066e0b5c5ef8cbb133e005c2a992e6803f001c26380010a06001a000c29f05c600ec14e8395072e0e24003801905ba09ec1728029295a00040158237003e0c2a015c9271872157432b401f82ca008c171803b258a0b940038019050a0b741bb82b5003e00ac0fa81b2803f0b7401d82e3295a001c00c827b258a0b94a3f8019094600ec944892b143e05cc31c4001871200a4a5682dd05c60a74172830b00520e24003801905ba00ec13d82e5000200f400f81f0807b0e541cb837700ee) (ReplayFast.packedGroup 6 0x24e0008f3681230004385408f800224b2042c54f0019020e41e800c81030dc4006407f80021ac203dcab1001901ce1b2800c80e30004aea406f858a0032034c00122310196000911680bf0004890405d8002445202dc001223d0166000912280ab000487b405380023bfa028c0011e7d011600090ee80870004892403f8002452a01ec00120f900de000912e806700048a3402d85de0032015c0012251009e0009134804b00047f04021800244ca00fc001047d0076000912c80370ee411d401780023d143518f48801334ac5c18ce70cee3462003c4a3000b122c000821c800709d4000800d00120bb40038343000a07a401a8003001a0d0c002800905da001c0f4803504d2000499b897303d2128c24e8235024e01cc22a92ee801300040068343000a001c38b8017003625b40a48077004e24bc30b8008803700040068343000a001c38b8017066e328c01086b1027a0bdc0f4897312e212741c5845b0eed000e00f843b0882000a00bc0351561001e0068343072a0016000800d02ee0af40028035000e005c00d82e1003a007e8ae8435227d0076000803512da052414a800d003e002c9cb804e80370004006803512da09a402a801b0292007cb7b801c803f000474881ea802f0004003800d000a00d40bb8337064a0094170801703161ac43368001006a008c0a1817b19e24bba00bc00108e200340118017003e00b4899401f852a0af40059397036a007c5024025800200140bb8007001a00d438b802103161ac414a8023028606b437081b5141e058c266402180021c5c03b802d001345ac37d9132800f0a74002c001001a001400382eb05da00247f78f4712ea45748998bdb19bd0026000800d000e0bb4175800504d20c94004896d008a05240288617007e44b483c80230392005a004c4c5000f000400282b9000200140068177066e0c9400382ad0012459c7f78f4712ea457406f814900f629bc55e8aa50c3214aa00ec001029201dc01386f9006d00260008007055a001438b86fd00ee007425f40078002001400682dd05d2001c7f78f4712ea457483f80df039629ba003c3cb258a014c02d803d080a10a2002c00d000a0b8417584c5004900160028043006600160008177000e0ab438b80051fde45ac0e786fb17da29e45e48beb02fa2c4a002c001000e00341568177066e0c9426387170dfa01dc0118143054a09f465183c9001a0bdc054800506d2040c004802127222fb453c8bc921762faa010c00107fa111c7f2400980023d142b6807f14f1001e000800d19aa05dc19b82bd04d20c9416e82e9258a001c7f790f722d60a2483f862d01e6072ca4887a326ba1e3414986f10fb2008c0159102800f00341cb92c506ee001c02d80591a2a0e24011802101ee01fc0048b830c222d7a02dc001258a3d2478b8eff02523cd202cc00100a60ff47f2914d221604a483a405380023fb483e91690252443a010c0010dee02da003c077000e1bdc041400780021bdc46380068037459c8998f4722ba45ac029800121ee015c01c916b226615ec00682f720fe0ad448d88130042206400d87950ef6036c6e483392a850156000857b227e3cec878913d00060dcc2cb843d1d0221ac14a88711cbe43fa029c2df149a0a22028c0011fda10e48ad4045808a000a019c001006501360008033008501160008f3b21e244f415b8fe28087000407f403d8002443416a915f20f204a48ae403b800207ac0f1834c806f185c8af402f8002052a014cf67122216dc90f40278002459c1f19168803f02bc03b82ff06fe2af46438cc5028a014200bc14914de03345de400980f603241d38b1101262e045a28b8516ba2d3c47486010e920c2418380fa800b00041d3807b000a487c488856d17b61854300942d26ce2d7c59d87d30dde19ec0fc400580f62c1ca168b0e8003001400b8001029e0a740044017808a0026002800900020a7c00f812e8013005c01d80090f81005e26280050002055a004c009002e001400fc001053e053a00bc009000a000414f812e8013005c00280010012007c052812f053a00a200fc005007609ec004800106e900260178017003e00dc0028001001209b40528a0125961ec43de93f30079002600480050002010c14e80268087002400f8017006e15ec96587b1009a010c2218009003e005c01b857b25961ec40268043005e192c02987b30ed21ee43bc8765007641a482680e7042e28a4a718eb129921a949d34043806e000493f904324c60164afe80b30986010a029c005002e15ec00f8009022a489c1a79210809b00dc00b857b25961ecc3b4802f003e01349f9927f25061924931404d802e001401d801f068900be00b801f000a000402680a5025e0a740178029805225f2017c037002e007c02680a514024b2c3d887bd000a0004097829d04da00f4221802e809b0014000803b04f60dd44c74045800a000414e812e80874754121927a807b481c8ea92631196462a017d06d1ffe410c8098da9204a05bc826402d82f2013a014c1c50939009e264812e803f0014000801f025e1324004401f803e00341cb804e803f00341cb83950012005c002829d003e009c1368029093a128c09b81110336115425e84e701f20bec22380372a621ec43ec87bd000228d44ad8441207100a614e801712f9009e00b841e803f0014000803b0b62)) (q (ReplayFast.packedGroup 5 0xb4046800d063606ca000c04304d60014003800f001201dc00180690016011c150953900ce0074009806b0001007602e86fd00b1004e1508009000e003c0d982fb093a013c2258055147600fa005c0f5042a02b406a806f00160092004c0130006050400984c700260064001800904f60ddc0d08023000a010c0cb8007001e00ac00e80cf012e13140698317063214fc29e829f006a12e424e80c5005e0274010807907fa3e5c01940218042014a015c01300120064001827b0412001a010c43100a1002600980030282000c0028023000e004c13584e72bc6018c03083cb00ea05fc25a84c50096207c7188019001e0ddc0d08197019e37b4039830309721cec018800908da05d40204009857a0f2c0bf800f08e214fc10d81b700420c7c29180088043003c09280e90eae3d6c0ce85ef15f9004e0038023000a000c021801300d2003c26e803b014a0654097810f00420544037815b012601942d0844100b1008611d801f07ee00ac22085a10041004e021800700460014001827900d20134a7a8091002611c4038800f021e1324071809902a101c600f80ab03d5013600282790006013404880672a720402026c00300d203540028e310086001c007802300e201bc02682a100f60544012c01f08860092038c15b02b901360018069015a192c135800504f238c403a8043000e003c01184dd009a02bca9c8067002601c4238853f0a62064c71283ad02ba0bec32f867300fa01fc0a3800919ca0dec65e407f874e18040c881bf0eae0554ad587812692075c9b383510dde330203ec01f03d6011410888df005501a614f829d0099010e2738006807709ec1c6807e800b067c002401d80be0b641fe8068801b016437b8042800b000c00280ad00fa0254044826b0116028c0018005015a0354052828103020634274801d0076003404f850f0946103a04fc00301aa029c05489d8801b003404f82a4814f19fc5db81c3016a2ee201dc003000a02b4052809504d613a400e80030566029a00ec18d0302035431e828103d6008400f8437003a128401d83f500563a5c22e87230242195a01dc28102ca12ec01d40ab87ea00aa003c0070153128c2458000800f0d74003409580060014056807d0006025427480a3000a02b4052828104f6059427084bb071a01fc01d80a780ee1474b4540a38006001426280ac800b13a4251829d053e0012001cbdf04ee000a00ac23b004e5b0c00f400d802a0032005c00b0019021e043800c80930124006406b80d60032000c00106b50286060800c80f3000403c409f84de003204ec00108bd026e478800c81334dbc0064097800212fa04ac3b50019) (q (ReplayFast.packedGroup 4 0xd400c83cb004600240a48601000600140bf807504f6023c12a8bbd2b0e29ba002c001098a0024021837700020064011800500060124003800b002e05b4008803c800f002402181b3000a065c15e81a106ee0004003800f0046000c135881f00961c84339811702b1002e0a48ad7199603942494001804600240a48601000e003c1d380050006010c0058069000201740878115029201dc3a482bd06fa03847b3800d14b62ec4042867b0dda09c2006c4c901310006034800b0086000408780090366000c00284c9025e0ad404c802302921804003800f057a0df4089823b003e009c0b4857f001a16c41368045097a015c01b88190c56110400a861b0d3603aa006c1b301320df411d801f0072009c1ee81da8017010c0048007000601a406a8195015a0ad4325800b00ca017c02e806d0aea00340dc81fd12be1f2c02d400d800601b4003800f001201dc0118005057a0df40708029010600341bf81bd157a0ecc643400d977a49bc5d7400b8002000c0218069032a09ec06a82b50012001c00780050366020c00582350142026c043400b86fa006c0894001800e003c0048077000609e41358043000203f4a4194f50016003412c801c801b06cc04089992a7612f4087837d03d600dc013896b0c56239a005c007001e002403b8003053e) (ReplayFast.packedGroup 0 0x400181410002131c0cb83770002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35162 : (runProg 6 (evenMask 217) (s35162,get4 s35162 0) p35162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h46 h82 h84 h86 h88 h100 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z6935,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R Z4550 u96 96),Z7645,(R u15 Z741 15)⟩,⟨Z1831,(R (R Z5432 u87 87) u96 96),Z1831,Z1831⟩,⟨(R u63 Z2815 63),(R Z6207 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z162 u20 20),Z3842,(R Z7052 u82 82),(R Z162 u20 20)⟩,⟨Z1038,(R (R (R Z4803 u72 72) u87 87) u100 100),Z7767,Z1038⟩,⟨Z2039,(R Z5586 u26 26),Z2039,Z2039⟩,⟨(R u63 Z3035 63),Z6530,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4077 u96 96),(R Z7193 u82 82),(R u65 Z434 65)⟩,⟨Z1345,(R Z4907 u26 26),Z1345,Z1345⟩,⟨Z2338,(R Z5782 u100 100),Z2338,Z2338⟩,⟨Z3208,Z6718,Z3208,Z3208⟩⟩,⟨⟨(R u108 Z600 108),(R Z4375 u26 26),Z7344,(R u108 Z600 108)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5054 u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),Z6043,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z6829,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3658,Z6976,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4636,Z7671,(R u15 Z760 15)⟩,⟨(R u38 Z1925 38),(R (R Z5472 u87 87) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2884 u24 24),Z6286,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,Z7112,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4825 u26 26) u72 72),Z7801,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z5648,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨Z3084,Z6564,Z3084,Z3084⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4130 u87 87),(R Z7235 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1392,(R Z4962 u87 87),Z1392,Z1392⟩,⟨(R u46 Z2364 46),Z5865,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3238 63),Z6738,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4414 u26 26),Z7433,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5110 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6078,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3445,Z6850,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,Z6998,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4716,Z7703,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 (R u38 Z1941 38) 46),(R (R Z5522 u26 26) u100 100),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u113 Z2953 113),Z6407,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z3990 u72 72) u87 87),Z7135,(R u86 Z290 86)⟩,⟨(R Z1260 u26 26),(R (R Z4853 u72 72) u96 96),Z7852,(R Z1260 u26 26)⟩,⟨(R u106 Z2171 106),Z5707,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u108 Z3116 108),Z6606,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z506,Z4176,(R Z7256 u82 82),Z506⟩,⟨(R u84 Z1434 84),Z4987,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2499 108),Z5958,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3261 127),(R Z6757 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u46 Z681 46),Z4456,Z7571,(R u46 Z681 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5143 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2688 84),Z6119,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3501,Z6881,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,Z7021,(R u65 Z115 65)⟩,⟨(R u84 Z952 84),(R (R Z4748 u72 72) u120 120),Z7738,(R u84 Z952 84)⟩,⟨Z2015,(R (R (R Z5548 u26 26) u100 100) u120 120),Z2015,Z2015⟩,⟨(R u106 Z3003 106),Z6470,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4034 u72 72),Z7157,(R Z374 u24 24)⟩,⟨Z1318,(R Z4881 u72 72),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5748 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3163 127),Z6650,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4340 u87 87),(R Z7280 u82 82),(R u79 Z557 79)⟩,⟨Z1478,(R Z5016 u100 100),Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6003,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6792,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z718,Z4508,Z7612,Z718⟩,⟨Z1789,Z5186,Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z6162,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,(R Z6906 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z6959,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R Z4568 u100 100),Z7651,(R u79 Z745 79)⟩,⟨(R Z1844 u44 44),(R Z5453 u87 87),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u63 Z2826 63),(R Z6223 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z175 84),Z3849,Z7070,(R u84 Z175 84)⟩,⟨(R Z1048 u22 22),(R (R Z4811 u72 72) u87 87),Z7776,(R Z1048 u22 22)⟩,⟨(R u38 Z2043 38),(R Z5600 u96 96),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3051 127),Z6538,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4084 u100 100),(R Z7217 u82 82),(R u65 Z446 65)⟩,⟨Z1356,(R Z4911 u100 100),Z1356,Z1356⟩,⟨(R Z2343 u110 110),(R (R Z5786 u100 100) u120 120),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3216,Z6722,Z3216,Z3216⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4380 u26 26) u96 96),Z7356,(R u108 Z607 108)⟩,⟨(R u86 Z1531 86),(R (R Z5091 u87 87) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2570 113),Z6059,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,Z6836,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z6982,(R u65 Z30 65)⟩,⟨(R u15 Z764 15),Z4680,Z7686,(R u15 Z764 15)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5504 u87 87),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u49 Z2917 49),Z6310,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,Z7118,(R u65 Z237 65)⟩,⟨Z1142,(R Z4834 u72 72),Z7807,Z1142⟩,⟨(R Z2104 u42 42),(R Z5658 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3093,Z6578,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z492 106),Z4138,(R Z7239 u82 82),(R u106 Z492 106)⟩,⟨Z1401,(R Z4967 u26 26),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5871,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6742,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4418 u26 26),Z7446,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5114 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6093,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,Z6856,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,Z7003,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4726 u120 120),Z7711,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1947 38),(R Z5530 u26 26),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2961,Z6422,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3996 u26 26) u72 72),Z7139,(R u15 Z308 15)⟩,⟨Z1265,(R (R Z4857 u72 72) u96 96),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z5714 u96 96) u100 100) u120 120),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3125 63),Z6622,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4184,(R Z7262 u82 82),(R u15 Z524 15)⟩,⟨Z1447,(R Z4991 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z5967,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z6763 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,Z4468,Z7586,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5147 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6130,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7034,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4754 u26 26) u72 72),Z7742,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2025,(R Z5564 u26 26),Z2025,Z2025⟩,⟨(R u106 Z3008 106),Z6486,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4042 u72 72),Z7171,(R Z378 u24 24)⟩,⟨Z1326,(R (R Z4891 u72 72) u120 120),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5752 u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3175,Z6666,Z3175,Z3175⟩⟩,⟨⟨Z573,(R Z4352 u87 87),(R Z7291 u82 82),Z573⟩,⟨Z1491,(R Z5020 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6019,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z6810,Z3320,Z3320⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4516 u96 96) u100 100),Z7622,(R Z722 u110 110)⟩,⟨Z1810,(R Z5190 u120 120),Z1810,Z1810⟩,⟨(R u38 Z2756 38),(R Z6170 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3578,(R Z6910 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z6964,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R Z4577 u100 100) u120 120),Z7658,(R u79 Z749 79)⟩,⟨(R u38 Z1879 38),(R (R Z5460 u87 87) u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2860,(R Z6231 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z199 1),Z3861,Z7097,(R u1 Z199 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z4815 u26 26) u72 72) u96 96),Z7784,(R Z1075 u87 87)⟩,⟨Z2047,(R Z5607 u96 96),Z2047,Z2047⟩,⟨(R u127 Z3062 127),Z6543,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4104,(R Z7225 u82 82),(R u65 Z452 65)⟩,⟨Z1366,Z4919,Z1366,Z1366⟩,⟨(R u46 (R u38 Z2350 38) 46),Z5826,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨Z3225,Z6728,Z3225,Z3225⟩⟩,⟨⟨Z612,(R Z4400 u26 26),Z7368,Z612⟩,⟨(R u86 Z1535 86),(R (R Z5099 u87 87) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2593 u82 82),Z6066,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,Z6840,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3697,Z6986,Z35⟩,⟨(R u15 Z768 15),Z4692,Z7690,(R u15 Z768 15)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5509 u26 26),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u49 Z2929 49),Z6326,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z249,(R Z3895 u72 72),Z7122,Z249⟩,⟨(R Z1153 u24 24),(R (R Z4838 u72 72) u96 96),Z7820,(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),(R Z5662 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3097 u44 44),Z6594,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4146 u96 96),(R Z7245 u82 82),(R u106 Z498 106)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4975 u26 26),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5915,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6748 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4424,Z7454,(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),Z5125,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z6098,Z2647,Z2647⟩,⟨Z3488,Z6862,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7009,(R u65 Z70 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4737 u26 26) u72 72),Z7721,(R (R Z888 u20 20) u26 26)⟩,⟨Z2001,(R (R Z5537 u26 26) u96 96),Z2001,Z2001⟩,⟨(R (R Z2988 u26 26) u42 42),Z6445,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4004 u72 72),Z7145,(R u15 Z320 15)⟩,⟨Z1277,(R (R Z4863 u72 72) u100 100),Z1277,Z1277⟩,⟨(R Z2212 u44 44),(R (R Z5729 u96 96) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3137 63),Z6627,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4316 u26 26) u87 87),(R Z7266 u82 82),(R u79 Z539 79)⟩,⟨Z1456,Z5001,Z1456,Z1456⟩,⟨(R u113 Z2525 113),Z5986,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z6778,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z692,Z4490,Z7590,Z692⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5153 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2727 113),Z6138,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3539,Z6894,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z7042 u82 82),(R u65 Z130 65)⟩,⟨(R u84 Z1005 84),(R Z4760 u72 72),Z7748,(R u84 Z1005 84)⟩,⟨Z2030,(R Z5577 u26 26),Z2030,Z2030⟩,⟨Z3013,Z6495,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z411 1),Z4052,(R Z7178 u82 82),(R u1 Z411 1)⟩,⟨(R Z1335 u82 82),(R Z4896 u72 72),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2295,(R (R Z5765 u100 100) u120 120),Z2295,Z2295⟩,⟨(R u46 Z3189 46),Z6702,(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4360 u87 87) u120 120),Z7321,(R Z587 u44 44)⟩,⟨Z1496,Z5042,Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6026,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z6817,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),(R Z4536 u96 96),Z7633,(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R (R Z5419 u26 26) u87 87),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2775 u22 22),(R Z6190 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3591,(R Z6916 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z6972,(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R Z4584 u100 100),Z7665,(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),(R (R Z5468 u87 87) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2876,Z6254,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z211 1),Z3866,Z7108,(R u1 Z211 1)⟩,⟨(R u86 Z1111 86),(R (R Z4821 u26 26) u72 72),Z7795,(R u86 Z1111 86)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5616 u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z3073,Z6559,Z3073,Z3073⟩⟩,⟨⟨(R Z480 u26 26),(R Z4112 u120 120),(R Z7229 u82 82),(R Z480 u26 26)⟩,⟨Z1382,(R Z4954 u87 87),Z1382,Z1382⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z5861 u120 120),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R Z3229 u110 110),Z6733,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4410 u26 26) u120 120),Z7397,(R u15 Z621 15)⟩,⟨Z1545,(R Z5103 u26 26),Z1545,Z1545⟩,⟨(R u49 Z2609 49),Z6072,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z6846,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,Z6992,(R u1 Z39 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4704,Z7696,(R (R Z810 u72 72) u96 96)⟩,⟨(R u38 Z1937 38),(R (R Z5518 u26 26) u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2943 113),Z6346,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z260 38),(R Z3974 u72 72),Z7128,(R u38 Z260 38)⟩,⟨Z1254,(R Z4847 u72 72),Z7831,Z1254⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5671 u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3111 108),Z6602,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z502,Z4160,(R Z7249 u82 82),Z502⟩,⟨Z1423,Z4979,Z1423,Z1423⟩,⟨Z2454,Z5931,Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z6753 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R Z4432 u100 100),Z7471,Z671⟩,⟨Z1659,(R Z5135 u120 120),Z1659,Z1659⟩,⟨(R Z2669 u20 20),Z6106,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,Z6868,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,Z7015,(R u1 Z92 1)⟩,⟨Z935,(R Z4743 u72 72),Z7732,Z935⟩,⟨Z2007,(R (R Z5541 u26 26) u96 96),Z2007,Z2007⟩,⟨Z2992,Z6451,Z2992,Z2992⟩⟩,⟨⟨Z354,(R Z4020 u72 72),Z7151,Z354⟩,⟨Z1286,(R (R Z4867 u72 72) u100 100),Z1286,Z1286⟩,⟨(R u108 Z2224 108),(R Z5743 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),Z6643,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4326 u87 87) u96 96),(R Z7272 u82 82),(R u79 Z550 79)⟩,⟨Z1466,(R Z5008 u96 96),Z1466,Z1466⟩,⟨(R u113 Z2529 113),Z5995,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),Z6785,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z708,Z4500,Z7602,Z708⟩,⟨Z1785,(R Z5169 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2738 113),Z6146,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,Z6900,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z150,Z3829,(R Z7046 u82 82),Z150⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4767 u72 72),Z7756,(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u38 Z2034 38),(R Z5582 u26 26),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3024 63),Z6507,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4068 u26 26),(R Z7187 u82 82),(R u1 Z423 1)⟩,⟨(R Z1340 u82 82),(R (R Z4901 u72 72) u120 120),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u46 Z2304 46),(R (R Z5776 u100 100) u120 120),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3195,Z6710,Z3195,Z3195⟩⟩,⟨⟨(R Z591 u44 44),(R Z4368 u87 87),Z7332,(R Z591 u44 44)⟩,⟨Z1503,Z5049,Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R Z6034 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z6822,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4543 u96 96) u120 120),Z7641,(R u15 Z734 15)⟩,⟨Z1824,(R (R Z5427 u26 26) u87 87),Z1824,Z1824⟩,⟨Z2806,(R Z6199 u82 82),Z2806,Z2806⟩,⟨Z3602,Z6922,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z6936,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4551 u96 96),Z7646,(R u79 Z742 79)⟩,⟨Z1834,(R Z5441 u87 87),Z1834,Z1834⟩,⟨(R u63 Z2820 63),(R Z6210 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z164 u20 20),Z3843,Z7058,(R Z164 u20 20)⟩,⟨(R Z1044 u22 22),(R (R Z4807 u72 72) u87 87),Z7768,(R Z1044 u22 22)⟩,⟨Z2040,(R Z5587 u96 96),Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z6531,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4078 u96 96),(R Z7200 u82 82),(R u65 Z437 65)⟩,⟨Z1349,Z4908,Z1349,Z1349⟩,⟨Z2339,(R (R Z5783 u100 100) u120 120),Z2339,Z2339⟩,⟨Z3210,Z6719,Z3210,Z3210⟩⟩,⟨⟨Z602,(R Z4376 u26 26),Z7347,Z602⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5055 u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),Z6050,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3394,Z6830,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,Z6979,(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R Z4640 u120 120),Z7672,(R u15 Z761 15)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R (R Z5500 u87 87) u120 120),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R Z2885 u24 24),Z6287,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7115,(R u65 Z227 65)⟩,⟨(R u86 Z1122 86),(R (R Z4827 u72 72) u96 96),Z7802,(R u86 Z1122 86)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u120 120),(R Z5650 u120 120),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u120 120),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u120 120)⟩,⟨Z3086,Z6566,Z3086,Z3086⟩⟩,⟨⟨Z486,(R Z4132 u87 87),(R Z7236 u82 82),Z486⟩,⟨Z1393,(R Z4964 u87 87),Z1393,Z1393⟩,⟨(R u46 (R u38 Z2368 38) 46),Z5868,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u63 Z3241 63),Z6739,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z643,(R Z4415 u26 26),Z7434,Z643⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5111 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6079,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z6853,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,Z6999,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4720,Z7705,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z5526 u26 26),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u113 Z2955 113),Z6410,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3992 u72 72) u87 87),Z7136,(R (R Z295 u72 72) u102 102)⟩,⟨Z1261,(R (R Z4854 u72 72) u96 96),Z1261,Z1261⟩,⟨(R u106 Z2172 106),(R (R Z5709 u96 96) u100 100),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u108 Z3117 108),Z6607,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z512,(R Z4178 u120 120),(R Z7257 u82 82),Z512⟩,⟨(R u84 Z1435 84),(R Z4988 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2504 u110 110),Z5959,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3263 127),(R Z6758 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,(R Z4458 u120 120),Z7577,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6122,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3503,Z6882,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,Z7024,(R u65 Z116 65)⟩,⟨(R u84 Z953 84),(R Z4749 u72 72),Z7739,(R u84 Z953 84)⟩,⟨Z2016,(R (R Z5549 u26 26) u100 100),Z2016,Z2016⟩,⟨Z3004,Z6471,Z3004,Z3004⟩⟩,⟨⟨Z375,(R Z4036 u72 72),Z7160,Z375⟩,⟨Z1320,(R Z4882 u72 72),Z1320,Z1320⟩,⟨(R u108 Z2274 108),(R Z5749 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3164 127),Z6651,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z562,(R Z4346 u87 87),(R Z7281 u82 82),Z562⟩,⟨Z1480,(R Z5017 u100 100),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6006,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z6807,Z3317,Z3317⟩⟩,⟨⟨(R Z719 u110 110),Z4512,Z7615,(R Z719 u110 110)⟩,⟨Z1791,(R Z5187 u120 120),Z1791,Z1791⟩,⟨Z2750,Z6163,Z2750,Z2750⟩,⟨Z3572,(R Z6907 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z6960,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R Z4572 u100 100),Z7653,(R u79 Z746 79)⟩,⟨Z1871,(R (R (R Z5454 u87 87) u96 96) u100 100),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6226 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3854,Z7072,(R u84 Z181 84)⟩,⟨(R u86 Z1057 86),(R (R Z4812 u72 72) u87 87),Z7779,(R u86 Z1057 86)⟩,⟨(R u38 Z2044 38),(R Z5604 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3056 127),Z6539,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4092,(R Z7218 u82 82),(R u65 Z447 65)⟩,⟨Z1357,Z4916,Z1357,Z1357⟩,⟨(R Z2344 u110 110),(R (R Z5787 u100 100) u120 120),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3218,Z6723,Z3218,Z3218⟩⟩,⟨⟨Z608,(R (R Z4384 u26 26) u100 100),Z7360,Z608⟩,⟨Z1532,(R (R Z5092 u87 87) u100 100),Z1532,Z1532⟩,⟨(R u113 Z2572 113),Z6062,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3403,Z6837,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z6983,(R u65 Z31 65)⟩,⟨(R u15 Z765 15),(R Z4682 u120 120),Z7687,(R u15 Z765 15)⟩,⟨(R u38 Z1930 38),(R Z5505 u87 87),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2920 49),Z6311,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,Z7119,(R u65 Z238 65)⟩,⟨Z1145,(R (R Z4835 u72 72) u120 120),Z7815,Z1145⟩,⟨(R Z2105 u42 42),(R Z5659 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3094 u44 44),Z6579,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z495 106),Z4140,(R Z7240 u82 82),(R u106 Z495 106)⟩,⟨Z1404,(R (R Z4968 u26 26) u96 96),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5872 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z6745,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4419 u26 26),Z7450,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5115,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6094,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z6857,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,Z7006,(R u65 Z65 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4728 u120 120),Z7712,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1977,(R Z5531 u26 26),Z1977,Z1977⟩,⟨Z2965,Z6426,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),(R Z3998 u72 72),Z7142,(R u15 Z309 15)⟩,⟨Z1267,(R (R Z4858 u72 72) u96 96),Z1267,Z1267⟩,⟨(R u106 Z2182 106),(R (R Z5715 u96 96) u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3126 63),Z6623,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4186,(R Z7263 u82 82),(R u15 Z529 15)⟩,⟨Z1452,(R Z4992 u100 100),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z5970,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),Z6769,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4470 u96 96),Z7587,(R u46 Z689 46)⟩,⟨Z1712,(R Z5149 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2713 49),Z6131,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3521,Z6890,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,Z7035,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4756 u72 72),Z7745,(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2027,(R Z5572 u26 26),Z2027,Z2027⟩,⟨Z3009,Z6487,Z3009,Z3009⟩⟩,⟨⟨(R Z379 u24 24),(R Z4044 u72 72),Z7172,(R Z379 u24 24)⟩,⟨Z1327,(R Z4892 u72 72),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5762 u100 100),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3177,Z6667,Z3177,Z3177⟩⟩,⟨⟨Z576,(R Z4354 u87 87),(R Z7292 u82 82),Z576⟩,⟨Z1492,Z5030,Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6022,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z6811,Z3321,Z3321⟩⟩,⟨⟨(R Z723 u110 110),(R Z4530 u96 96),Z7630,(R Z723 u110 110)⟩,⟨(R Z1812 u100 100),(R Z5191 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u38 Z2761 38),(R Z6174 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3582,(R Z6911 u82 82),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z6969,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4578 u100 100) u120 120),Z7659,(R u79 Z750 79)⟩,⟨Z1897,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1897,Z1897⟩,⟨Z2865,Z6242,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z200 1),Z3862,Z7105,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z4816 u26 26) u72 72) u100 100),Z7785,(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2048,(R Z5613 u100 100),Z2048,Z2048⟩,⟨(R u127 Z3063 127),Z6546,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,Z4106,(R Z7226 u82 82),Z455⟩,⟨Z1369,Z4920,Z1369,Z1369⟩,⟨(R u46 Z2351 46),Z5853,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3226 u110 110),Z6729,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z618,(R Z4404 u26 26),Z7369,Z618⟩,⟨Z1536,(R Z5100 u87 87),Z1536,Z1536⟩,⟨Z2594,Z6067,Z2594,Z2594⟩,⟨Z3418,Z6841,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,Z6989,(R u1 Z36 1)⟩,⟨(R u79 Z785 79),Z4696,Z7691,(R u79 Z785 79)⟩,⟨(R u38 Z1934 38),(R (R Z5510 u26 26) u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2930 49),Z6338,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z251 38),(R Z3931 u96 96),Z7125,(R u38 Z251 38)⟩,⟨(R Z1154 u24 24),(R (R Z4839 u72 72) u100 100),Z7821,(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),(R Z5667 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u108 Z3105 108),Z6595,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z499,(R Z4148 u96 96),(R Z7246 u82 82),Z499⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4976 u26 26) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5919,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6749 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4426 u96 96),Z7455,(R u79 Z659 79)⟩,⟨Z1629,(R Z5128 u100 100),Z1629,Z1629⟩,⟨Z2652,Z6099,Z2652,Z2652⟩,⟨Z3489,Z6863,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3760,Z7010,(R Z87 u82 82)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4738 u72 72),Z7722,(R (R Z889 u22 22) u26 26)⟩,⟨Z2002,(R (R Z5538 u26 26) u96 96),Z2002,Z2002⟩,⟨(R (R Z2989 u26 26) u42 42),Z6446,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4006 u72 72) u96 96),Z7146,(R u79 Z341 79)⟩,⟨Z1282,(R (R Z4864 u72 72) u100 100),Z1282,Z1282⟩,⟨(R Z2214 u44 44),(R Z5730 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3139 63),Z6629,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4320 u87 87),(R Z7269 u82 82),(R u79 Z543 79)⟩,⟨Z1457,(R (R Z5002 u96 96) u100 100),Z1457,Z1457⟩,⟨(R u113 Z2526 113),Z5990,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z6782,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,Z4494,Z7594,Z702⟩,⟨Z1765,(R (R Z5154 u100 100) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,Z6895,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R Z7043 u82 82),Z139⟩,⟨(R u84 Z1006 84),(R Z4762 u72 72),Z7751,(R u84 Z1006 84)⟩,⟨(R u38 Z2031 38),(R Z5579 u26 26),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3018,Z6498,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R Z4062 u87 87),(R Z7179 u82 82),(R u1 Z414 1)⟩,⟨(R Z1336 u82 82),(R (R Z4898 u72 72) u120 120),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u46 Z2300 46),(R Z5767 u100 100),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3190,Z6703,Z3190,Z3190⟩⟩,⟨⟨(R Z588 u44 44),(R Z4362 u87 87),Z7322,(R Z588 u44 44)⟩,⟨Z1497,(R Z5044 u120 120),Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6027,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z6818,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z730 15),(R Z4538 u96 96),Z7634,(R u15 Z730 15)⟩,⟨Z1819,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1819,Z1819⟩,⟨(R u86 Z2788 86),(R Z6194 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3595,Z6919,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z6973,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R Z4588 u100 100),Z7666,(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),(R (R Z5469 u87 87) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2881 u24 24),Z6255,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,Z7109,(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),(R (R Z4822 u26 26) u72 72),Z7796,(R u86 Z1112 86)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5629 u120 120),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z3075,Z6561,Z3075,Z3075⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4114,(R Z7230 u82 82),(R (R Z482 u26 26) u42 42)⟩,⟨Z1388,(R (R Z4955 u87 87) u96 96),Z1388,Z1388⟩,⟨(R u46 Z2358 46),Z5862,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3233 63),Z6735,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4411 u26 26) u120 120),Z7422,(R u15 Z622 15)⟩,⟨(R u86 Z1546 86),(R (R Z5104 u26 26) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),Z6074,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,Z6847,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,Z6993,(R u1 Z40 1)⟩,⟨Z811,Z4708,Z7697,Z811⟩,⟨(R u46 (R u38 Z1938 38) 46),(R Z5519 u26 26),(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨(R u113 Z2946 113),Z6347,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3976 u72 72),Z7129,(R u38 Z262 38)⟩,⟨(R Z1256 u26 26),(R Z4848 u72 72),Z7832,(R Z1256 u26 26)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5704,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3112,Z6603,Z3112,Z3112⟩⟩,⟨⟨(R u106 Z503 106),Z4168,(R Z7250 u82 82),(R u106 Z503 106)⟩,⟨Z1424,(R Z4980 u96 96),Z1424,Z1424⟩,⟨(R Z2479 u44 44),Z5954,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3257 127),(R Z6754 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,Z4448,Z7488,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u20 20),Z6107,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3496,Z6871,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,Z7016,(R u1 Z100 1)⟩,⟨(R Z940 u20 20),(R Z4745 u72 72),Z7733,(R Z940 u20 20)⟩,⟨Z2009,(R (R Z5543 u26 26) u100 100),Z2009,Z2009⟩,⟨Z2995,Z6454,Z2995,Z2995⟩⟩,⟨⟨Z360,(R Z4026 u72 72),Z7152,Z360⟩,⟨Z1287,(R Z4877 u72 72),Z1287,Z1287⟩,⟨Z2241,(R Z5745 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6646,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4328 u87 87) u96 96),(R Z7275 u82 82),(R u79 Z551 79)⟩,⟨Z1467,(R (R Z5009 u96 96) u120 120),Z1467,Z1467⟩,⟨(R u113 Z2530 113),Z5998,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z6786,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z709,(R Z4502 u120 120),Z7603,Z709⟩,⟨Z1786,Z5182,Z1786,Z1786⟩,⟨(R u113 Z2739 113),Z6147,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3555,(R Z6902 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z152,Z3830,(R Z7047 u82 82),Z152⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R Z4799 u26 26) u72 72) u87 87),Z7757,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2036,(R Z5583 u26 26),Z2036,Z2036⟩,⟨(R u63 Z3025 63),Z6510,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4072,(R Z7190 u82 82),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z4902 u72 72) u120 120),Z1341,Z1341⟩,⟨Z2313,(R Z5778 u100 100),Z2313,Z2313⟩,⟨(R u46 Z3196 46),Z6711,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨Z593,(R Z4370 u26 26),Z7333,Z593⟩,⟨Z1504,Z5050,Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R Z6035 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z6826,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4544 u96 96) u120 120),Z7642,(R u15 Z735 15)⟩,⟨Z1825,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1825,Z1825⟩,⟨(R u63 Z2808 63),(R Z6202 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,Z6925,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z6937,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4552 u96 96),Z7649,(R u79 Z743 79)⟩,⟨Z1837,(R Z5442 u87 87),Z1837,Z1837⟩,⟨(R u63 Z2821 63),(R Z6211 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z165 u20 20),Z3847,Z7066,(R Z165 u20 20)⟩,⟨(R Z1045 u22 22),(R (R Z4808 u72 72) u87 87),Z7769,(R Z1045 u22 22)⟩,⟨(R u38 Z2041 38),Z5596,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3045 127),Z6534,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4079 u96 96),(R Z7201 u82 82),(R u65 Z440 65)⟩,⟨Z1350,Z4909,Z1350,Z1350⟩,⟨Z2341,(R Z5784 u100 100),Z2341,Z2341⟩,⟨Z3212,Z6720,Z3212,Z3212⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4378 u26 26) u96 96),Z7354,(R u108 Z604 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5056,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),Z6054,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,Z6831,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z6980,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4648,Z7676,(R u15 Z762 15)⟩,⟨(R u38 Z1927 38),(R Z5501 u87 87),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2912,Z6290,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3882,Z7116,(R u65 Z232 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4828 u72 72) u100 100),Z7805,(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2095,Z5652,Z2095,Z2095⟩,⟨Z3089,Z6567,Z3089,Z3089⟩⟩,⟨⟨Z488,(R Z4134 u26 26),(R Z7237 u82 82),Z488⟩,⟨Z1394,(R Z4965 u87 87),Z1394,Z1394⟩,⟨(R u46 (R Z2371 u42 42) 46),(R Z5869 u120 120),(R u46 (R Z2371 u42 42) 46),(R u46 (R Z2371 u42 42) 46)⟩,⟨(R u63 Z3242 63),Z6740,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4416 u26 26),Z7444,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5112 u26 26) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6090,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z6854,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7000,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4722 u120 120),Z7706,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1943 38),(R Z5528 u26 26),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2956 113),Z6414,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R (R Z3994 u26 26) u72 72),Z7137,Z300⟩,⟨Z1262,(R (R Z4855 u72 72) u96 96),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5712 u96 96) u100 100),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3119,Z6618,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z518 15),(R Z4180 u120 120),(R Z7258 u82 82),(R u15 Z518 15)⟩,⟨(R u84 Z1440 84),Z4989,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2510 49),(R Z5962 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R Z6761 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z683,(R Z4460 u120 120),Z7578,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5145 u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6126,Z2700,Z2700⟩,⟨Z3505,Z6883,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,Z7025,(R u65 Z117 65)⟩,⟨Z963,(R Z4750 u72 72),Z7740,Z963⟩,⟨Z2019,(R (R Z5550 u26 26) u100 100),Z2019,Z2019⟩,⟨Z3006,Z6482,Z3006,Z3006⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4038 u72 72) u120 120),Z7161,(R Z376 u24 24)⟩,⟨Z1321,(R Z4889 u72 72),Z1321,Z1321⟩,⟨(R u108 Z2275 108),(R (R Z5750 u96 96) u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3165 127),Z6662,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z565,(R Z4348 u87 87),(R Z7282 u82 82),Z565⟩,⟨Z1482,(R (R Z5018 u100 100) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6007,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z6808,Z3318,Z3318⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4514 u96 96) u100 100),Z7616,(R Z720 u110 110)⟩,⟨Z1808,Z5188,Z1808,Z1808⟩,⟨Z2753,Z6166,Z2753,Z2753⟩,⟨Z3575,(R Z6908 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z6961,(R u1 Z14 1)⟩,⟨(R u79 Z747 79),(R Z4574 u100 100),Z7654,(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),(R (R Z5458 u87 87) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2849 127),(R Z6227 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3858,Z7080,(R (R Z189 u72 72) u100 100)⟩,⟨(R u86 Z1058 86),(R (R Z4813 u26 26) u72 72),Z7780,(R u86 Z1058 86)⟩,⟨(R u38 Z2045 38),(R (R Z5605 u96 96) u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3057 127),Z6541,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4098,(R Z7220 u82 82),(R u65 Z449 65)⟩,⟨Z1361,Z4917,Z1361,Z1361⟩,⟨(R Z2345 u110 110),(R Z5788 u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3221,Z6724,Z3221,Z3221⟩⟩,⟨⟨(R u108 Z609 108),(R Z4392 u26 26),Z7361,(R u108 Z609 108)⟩,⟨Z1533,(R Z5096 u87 87),Z1533,Z1533⟩,⟨(R u113 Z2573 113),Z6063,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,Z6838,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,Z6984,(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R Z4684 u120 120),Z7688,(R u15 Z766 15)⟩,⟨(R u38 Z1931 38),(R (R Z5507 u87 87) u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2921 49),Z6314,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z7120,(R u65 Z239 65)⟩,⟨Z1148,(R Z4836 u72 72),Z7816,Z1148⟩,⟨(R Z2107 u42 42),(R (R Z5660 u96 96) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3095 u44 44),Z6590,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z496,Z4142,(R Z7241 u82 82),Z496⟩,⟨Z1413,(R (R Z4969 u26 26) u100 100),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5895,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z6746,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4420 u26 26),Z7451,(R u79 Z656 79)⟩,⟨Z1619,(R Z5116 u96 96),Z1619,Z1619⟩,⟨(R u113 Z2636 113),Z6095,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z6860,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,Z7007,(R u65 Z66 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4732,Z7715,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1978,(R (R (R Z5532 u26 26) u96 96) u100 100),Z1978,Z1978⟩,⟨Z2966,Z6438,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z314 15),(R Z4000 u72 72),Z7143,(R u15 Z314 15)⟩,⟨Z1268,(R (R Z4860 u72 72) u100 100),Z1268,Z1268⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5716 u96 96) u100 100),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3127 63),Z6624,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4188,(R Z7264 u82 82),(R u15 Z530 15)⟩,⟨Z1454,(R Z4999 u120 120),Z1454,Z1454⟩,⟨(R u49 Z2518 49),Z5978,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z6773,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4474 u100 100),Z7588,(R u46 Z690 46)⟩,⟨(R Z1736 u42 42),(R Z5151 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2718 49),Z6134,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3524,Z6891,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7036,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4757 u72 72) u96 96),Z7746,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2028,(R (R Z5574 u26 26) u120 120),Z2028,Z2028⟩,⟨(R u106 Z3010 106),Z6490,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z406,(R Z4046 u72 72),(R Z7176 u82 82),Z406⟩,⟨Z1330,(R Z4893 u72 72),Z1330,Z1330⟩,⟨(R u108 Z2287 108),(R Z5763 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3184,Z6670,Z3184,Z3184⟩⟩,⟨⟨Z579,(R Z4356 u87 87),Z7297,Z579⟩,⟨Z1494,(R Z5033 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6023,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,Z6815,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z726 15),(R Z4532 u96 96),Z7631,(R u15 Z726 15)⟩,⟨(R Z1813 u100 100),Z5192,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u38 Z2765 38),(R Z6182 u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3585,(R Z6914 u82 82),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z6970,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R Z4579 u100 100) u120 120),Z7660,(R u79 Z751 79)⟩,⟨Z1911,(R (R Z5462 u87 87) u96 96),Z1911,Z1911⟩,⟨Z2870,Z6250,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z201 1),Z3863,Z7106,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4818 u26 26) u72 72),Z7786,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2049,(R (R Z5614 u100 100) u120 120),Z2049,Z2049⟩,⟨Z3068,Z6547,Z3068,Z3068⟩⟩,⟨⟨Z459,Z4108,(R Z7227 u82 82),Z459⟩,⟨Z1371,(R (R Z4952 u26 26) u87 87),Z1371,Z1371⟩,⟨(R u46 Z2352 46),(R Z5854 u120 120),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R Z3227 u110 110),Z6730,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4406 u26 26),Z7370,(R u15 Z619 15)⟩,⟨(R u86 Z1543 86),(R Z5101 u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2597 49),Z6070,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z6842,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,Z6990,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z4698 u120 120),Z7694,(R u79 Z788 79)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R (R Z5511 u26 26) u100 100),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u49 Z2932 49),Z6342,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3959,Z7126,(R u38 Z256 38)⟩,⟨Z1235,(R Z4843 u72 72),Z7822,Z1235⟩,⟨(R u106 Z2116 106),(R Z5668 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3108,Z6598,Z3108,Z3108⟩⟩,⟨⟨(R u106 Z500 106),(R Z4150 u100 100),(R Z7247 u82 82),(R u106 Z500 106)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4977 u26 26),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5923,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6751 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4428 u96 96),Z7458,(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),Z5132,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2653,(R Z6102 u82 82),Z2653,Z2653⟩,⟨Z3491,Z6866,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7013,Z88⟩,⟨Z917,(R (R Z4740 u72 72) u96 96),Z7730,Z917⟩,⟨Z2004,(R (R (R Z5539 u26 26) u96 96) u120 120),Z2004,Z2004⟩,⟨(R (R Z2990 u26 26) u42 42),Z6447,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4008 u72 72) u96 96),Z7149,(R u79 Z344 79)⟩,⟨Z1283,(R (R (R Z4865 u72 72) u100 100) u120 120),Z1283,Z1283⟩,⟨(R u108 Z2217 108),(R Z5738 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3140 63),Z6631,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4322 u87 87),(R Z7270 u82 82),(R u79 Z544 79)⟩,⟨Z1464,(R Z5004 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z5991,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z6783,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z703,Z4496,Z7595,Z703⟩,⟨Z1770,(R Z5155 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2732 113),Z6142,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,Z6898,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R Z7044 u82 82),Z141⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4765 u72 72) u120 120),Z7752,(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u38 Z2032 38),(R Z5580 u26 26),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3019 63),Z6503,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4064 u87 87),(R Z7181 u82 82),(R u1 Z415 1)⟩,⟨(R Z1338 u82 82),(R Z4899 u72 72),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u46 Z2301 46),(R Z5774 u100 100),(R u46 Z2301 46),(R u46 Z2301 46)⟩,⟨(R u46 Z3193 46),Z6706,(R u46 Z3193 46),(R u46 Z3193 46)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4364 u87 87),Z7330,(R Z589 u44 44)⟩,⟨Z1499,Z5047,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6030,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,Z6819,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),(R Z4540 u96 96),Z7636,(R u15 Z731 15)⟩,⟨Z1821,(R (R (R Z5421 u26 26) u87 87) u100 100),Z1821,Z1821⟩,⟨(R u86 Z2797 86),(R Z6195 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3598,Z6920,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z6974,(R u65 Z24 65)⟩,⟨Z758,Z4628,Z7667,Z758⟩,⟨(R Z1922 u102 102),(R (R (R Z5470 u87 87) u100 100) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2882 u24 24),Z6270,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,Z7110,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4823 u26 26) u72 72) u120 120),Z7797,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u102 102) u120 120),Z5630,(R (R (R (R Z2079 u72 72) u100 100) u102 102) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u102 102) u120 120)⟩,⟨Z3080,Z6562,Z3080,Z3080⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4116,(R Z7231 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨Z1389,(R (R Z4956 u87 87) u100 100),Z1389,Z1389⟩,⟨(R u46 (R u38 Z2362 38) 46),(R Z5863 u120 120),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u63 Z3234 63),Z6736,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4412 u26 26) u120 120),Z7424,(R u15 Z630 15)⟩,⟨(R Z1549 u96 96),(R (R Z5105 u26 26) u100 100),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2621 113),Z6075,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,Z6848,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,Z6994,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4710 u120 120),Z7698,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z5520 u26 26),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R u113 Z2947 113),Z6402,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3978 u72 72),Z7130,(R Z268 u22 22)⟩,⟨(R Z1257 u26 26),(R (R (R Z4849 u72 72) u96 96) u100 100),Z7840,(R Z1257 u26 26)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5705 u120 120),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3113 108),Z6604,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z504 106),Z4172,(R Z7254 u82 82),(R u106 Z504 106)⟩,⟨(R u84 Z1428 84),(R Z4981 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2497 108),Z5955,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3259 127),(R Z6755 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z677,Z4452,Z7567,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5138 u96 96) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u20 20),Z6110,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3498,Z6872,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,Z7019,(R u1 Z102 1)⟩,⟨(R Z941 u20 20),(R Z4746 u72 72),Z7734,(R Z941 u20 20)⟩,⟨Z2010,(R (R Z5546 u26 26) u100 100),Z2010,Z2010⟩,⟨(R u106 Z2997 106),Z6455,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z364,(R Z4028 u72 72),Z7155,Z364⟩,⟨Z1315,(R Z4879 u72 72),Z1315,Z1315⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5746 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3154 127),Z6647,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4330 u87 87) u100 100),(R Z7276 u82 82),(R u79 Z555 79)⟩,⟨Z1470,(R Z5010 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z5999,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),Z6790,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z711,(R Z4504 u120 120),Z7604,Z711⟩,⟨Z1787,Z5183,Z1787,Z1787⟩,⟨(R u113 Z2743 113),Z6158,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z6904 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z156,Z3831,(R Z7050 u82 82),Z156⟩,⟨Z1023,(R (R Z4800 u72 72) u87 87),Z7758,Z1023⟩,⟨Z2037,(R (R Z5584 u26 26) u120 120),Z2037,Z2037⟩,⟨(R u63 Z3030 63),Z6522,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4074,(R Z7191 u82 82),(R u1 Z426 1)⟩,⟨Z1343,(R Z4903 u72 72),Z1343,Z1343⟩,⟨Z2314,(R Z5779 u100 100),Z2314,Z2314⟩,⟨(R u46 Z3197 46),Z6713,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4371 u26 26),Z7342,(R u108 Z595 108)⟩,⟨Z1510,(R Z5051 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6038,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z6827,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z737 15),(R Z4546 u96 96),Z7643,(R u15 Z737 15)⟩,⟨Z1828,(R (R Z5429 u26 26) u87 87),Z1828,Z1828⟩,⟨(R u63 Z2811 63),(R Z6203 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,Z6926,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,Z6944,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R Z4560 u100 100),Z7650,(R u79 Z744 79)⟩,⟨(R Z1843 u44 44),(R (R Z5451 u87 87) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u63 Z2824 63),(R Z6222 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z167 u20 20),Z3848,Z7067,(R Z167 u20 20)⟩,⟨(R Z1046 u22 22),(R (R Z4809 u72 72) u87 87),Z7773,(R Z1046 u22 22)⟩,⟨(R u38 Z2042 38),(R (R Z5598 u96 96) u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3049 127),Z6535,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4080 u96 96),(R Z7216 u82 82),(R u65 Z441 65)⟩,⟨Z1355,(R Z4910 u96 96),Z1355,Z1355⟩,⟨(R Z2342 u110 110),(R Z5785 u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3214,Z6721,Z3214,Z3214⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4379 u26 26) u96 96),Z7355,(R u108 Z606 108)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5088 u26 26) u87 87),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2569 113),Z6058,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,Z6832,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,Z6981,(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4676,Z7685,(R u15 Z763 15)⟩,⟨(R u38 Z1928 38),(R (R Z5503 u87 87) u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2914 49),Z6291,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,Z7117,(R u65 Z233 65)⟩,⟨Z1141,(R Z4830 u72 72),Z7806,Z1141⟩,⟨Z2099,(R (R Z5653 u96 96) u100 100),Z2099,Z2099⟩,⟨(R Z3092 u44 44),Z6570,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z491,(R Z4136 u26 26),(R Z7238 u82 82),Z491⟩,⟨Z1400,(R Z4966 u26 26),Z1400,Z1400⟩,⟨Z2401,(R Z5870 u120 120),Z2401,Z2401⟩,⟨(R u63 Z3244 63),Z6741,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4417 u26 26),Z7445,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5113 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6091,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z6855,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,Z7002,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4724 u120 120),Z7710,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R (R Z5529 u26 26) u120 120),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R u113 Z2958 113),Z6418,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z3995 u26 26) u72 72),Z7138,(R u15 Z302 15)⟩,⟨Z1264,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5713 u96 96) u100 100),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3124,Z6619,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4182,(R Z7259 u82 82),(R u15 Z519 15)⟩,⟨(R Z1443 u96 96),Z4990,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2511 49),(R Z5963 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z6762 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z685,Z4464,Z7585,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5146 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6129,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R Z6884 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,Z7026,(R u65 Z118 65)⟩,⟨(R Z969 u87 87),(R (R Z4753 u72 72) u87 87),Z7741,(R Z969 u87 87)⟩,⟨Z2024,(R (R Z5563 u26 26) u120 120),Z2024,Z2024⟩,⟨(R u106 Z3007 106),Z6483,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4040 u72 72) u120 120),Z7170,(R Z377 u24 24)⟩,⟨Z1324,(R Z4890 u72 72),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5751 u96 96) u120 120),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3166 127),Z6663,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z568,(R Z4350 u87 87),(R Z7290 u82 82),Z568⟩,⟨Z1490,(R Z5019 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6018,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z6809,Z3319,Z3319⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4515 u96 96) u100 100),Z7617,(R Z721 u110 110)⟩,⟨Z1809,Z5189,Z1809,Z1809⟩,⟨Z2755,Z6167,Z2755,Z2755⟩,⟨Z3577,(R Z6909 u82 82),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z6962,(R u1 Z16 1)⟩,⟨(R u79 Z748 79),(R Z4576 u100 100),Z7657,(R u79 Z748 79)⟩,⟨(R u38 Z1874 38),(R (R Z5459 u87 87) u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6230 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z194,Z3860,Z7081,Z194⟩,⟨(R u86 Z1059 86),(R (R Z4814 u26 26) u72 72),Z7781,(R u86 Z1059 86)⟩,⟨(R u38 Z2046 38),(R Z5606 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3061 127),Z6542,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4100,(R Z7224 u82 82),(R u65 Z450 65)⟩,⟨Z1364,(R Z4918 u120 120),Z1364,Z1364⟩,⟨Z2347,Z5824,Z2347,Z2347⟩,⟨(R Z3224 u110 110),Z6725,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4398 u26 26),Z7364,(R u108 Z611 108)⟩,⟨(R u86 Z1534 86),(R Z5098 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2575 113),Z6064,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,Z6839,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,Z6985,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4688,Z7689,(R u15 Z767 15)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z5508 u87 87),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u49 Z2927 49),Z6318,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,(R Z3894 u72 72),Z7121,Z247⟩,⟨(R Z1150 u24 24),(R Z4837 u72 72),Z7817,(R Z1150 u24 24)⟩,⟨(R Z2108 u42 42),(R Z5661 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3096 u44 44),Z6591,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z497,Z4144,(R Z7242 u82 82),Z497⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4974 u26 26),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5903,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z6747,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4422,Z7452,(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R Z5117 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6096,Z2645,Z2645⟩,⟨Z3467,Z6861,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7008,(R u65 Z68 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4733 u72 72),Z7717,(R (R Z887 u20 20) u22 22)⟩,⟨Z1983,(R (R Z5536 u26 26) u96 96),Z1983,Z1983⟩,⟨(R Z2987 u26 26),Z6442,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4002 u72 72),Z7144,(R u15 Z317 15)⟩,⟨Z1273,(R (R Z4862 u72 72) u100 100),Z1273,Z1273⟩,⟨Z2189,(R Z5726 u96 96),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6626,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4314 u26 26) u87 87),(R Z7265 u82 82),(R u15 Z531 15)⟩,⟨Z1455,Z5000,Z1455,Z1455⟩,⟨(R u49 Z2524 49),Z5982,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z6777,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u46 Z691 46),(R Z4476 u100 100),Z7589,(R u46 Z691 46)⟩,⟨(R u106 Z1758 106),(R Z5152 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2719 49),Z6135,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,Z6893,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R Z7041 u82 82),(R u65 Z129 65)⟩,⟨(R u84 Z1004 84),(R (R Z4758 u72 72) u100 100),Z7747,(R u84 Z1004 84)⟩,⟨Z2029,(R Z5576 u26 26),Z2029,Z2029⟩,⟨(R u106 Z3011 106),Z6494,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4048 u72 72),(R Z7177 u82 82),(R u1 Z408 1)⟩,⟨Z1333,(R Z4894 u72 72),Z1333,Z1333⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5764 u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3186,Z6671,Z3186,Z3186⟩⟩,⟨⟨Z582,(R (R Z4358 u87 87) u120 120),Z7298,Z582⟩,⟨Z1495,Z5034,Z1495,Z1495⟩,⟨Z2541,Z6025,Z2541,Z2541⟩,⟨Z3324,Z6816,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),(R Z4534 u96 96),Z7632,(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R (R Z5418 u26 26) u87 87),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u38 Z2767 38),(R Z6186 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3589,(R Z6915 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z6971,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R Z4580 u100 100) u120 120),Z7661,(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),(R (R Z5463 u87 87) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2871,Z6251,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z206 1),Z3864,Z7107,(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4820 u26 26) u72 72),Z7794,(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2050,(R Z5615 u100 100),Z2050,Z2050⟩,⟨Z3071,Z6558,Z3071,Z3071⟩⟩,⟨⟨Z470,(R Z4110 u120 120),(R Z7228 u82 82),Z470⟩,⟨Z1381,(R Z4953 u87 87),Z1381,Z1381⟩,⟨(R u46 (R u38 Z2356 38) 46),Z5855,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R Z3228 u110 110),(R Z6731 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4408 u26 26),Z7386,(R u15 Z620 15)⟩,⟨(R u86 Z1544 86),(R Z5102 u26 26),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2598 49),Z6071,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z6845,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,Z6991,(R u1 Z38 1)⟩,⟨(R u79 Z791 79),(R Z4700 u120 120),Z7695,(R u79 Z791 79)⟩,⟨(R u38 Z1936 38),(R Z5517 u26 26),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2940 113),Z6343,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z258,(R Z3963 u120 120),Z7127,Z258⟩,⟨Z1247,(R (R Z4846 u72 72) u120 120),Z7830,Z1247⟩,⟨Z2135,(R (R Z5669 u100 100) u120 120),Z2135,Z2135⟩,⟨(R u108 Z3109 108),Z6599,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4152 u100 100),(R Z7248 u82 82),(R u106 Z501 106)⟩,⟨(R u84 Z1422 84),(R Z4978 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5927,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6752 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R Z4430 u100 100),Z7460,Z669⟩,⟨(R Z1631 u24 24),Z5134,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2664,(R Z6103 u82 82),Z2664,Z2664⟩,⟨Z3493,Z6867,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z7014,(R u1 Z91 1)⟩,⟨Z934,(R (R Z4741 u72 72) u100 100),Z7731,Z934⟩,⟨Z2006,(R (R Z5540 u26 26) u96 96),Z2006,Z2006⟩,⟨(R (R Z2991 u26 26) u42 42),Z6450,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4012 u72 72) u100 100),Z7150,(R (R Z349 u72 72) u87 87)⟩,⟨Z1285,(R (R Z4866 u72 72) u100 100),Z1285,Z1285⟩,⟨(R u108 Z2223 108),(R (R Z5740 u96 96) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),Z6642,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4324 u87 87),(R Z7271 u82 82),(R u79 Z545 79)⟩,⟨Z1465,(R Z5006 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z5994,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z6784,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z705,Z4498,Z7596,Z705⟩,⟨Z1773,(R Z5156 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2733 113),Z6143,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3543,Z6899,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z146,Z3828,(R Z7045 u82 82),Z146⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4766 u72 72),Z7753,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u38 Z2033 38),(R (R Z5581 u26 26) u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3023 63),Z6506,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4066 u26 26),(R Z7186 u82 82),(R u1 Z420 1)⟩,⟨(R Z1339 u82 82),(R Z4900 u72 72),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u46 Z2303 46),(R Z5775 u100 100),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u46 Z3194 46),Z6707,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4366 u87 87),Z7331,(R Z590 u44 44)⟩,⟨Z1500,(R Z5048 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6031,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,Z6820,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4542 u96 96) u120 120),Z7640,(R u15 Z732 15)⟩,⟨Z1822,(R (R Z5425 u26 26) u87 87),Z1822,Z1822⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6198 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3601,Z6921,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,Z6975,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4632,Z7670,(R u15 Z759 15)⟩,⟨Z1923,(R (R Z5471 u87 87) u100 100),Z1923,Z1923⟩,⟨(R Z2883 u24 24),Z6283,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,Z7111,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4824 u26 26) u72 72),Z7800,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z5647 u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3082,Z6563,Z3082,Z3082⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4120,(R Z7232 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1390,(R Z4961 u87 87),Z1390,Z1390⟩,⟨(R u46 (R u38 Z2363 38) 46),Z5864,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u63 Z3235 63),Z6737,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4413 u26 26),Z7427,(R u15 Z632 15)⟩,⟨Z1553,(R Z5109 u26 26),Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6076,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3439,Z6849,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z6995,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4712 u120 120),Z7702,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1940 38),(R (R Z5521 u26 26) u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2952 113),Z6406,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3980 u72 72),Z7134,(R u86 Z281 86)⟩,⟨(R Z1259 u26 26),(R (R Z4851 u72 72) u96 96),Z7842,(R Z1259 u26 26)⟩,⟨(R u106 Z2170 106),(R Z5706 u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3114 108),Z6605,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4174,(R Z7255 u82 82),(R u106 Z505 106)⟩,⟨(R u84 Z1429 84),Z4983,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2498 108),Z5957,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3260 127),(R Z6756 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u46 Z678 46),Z4454,Z7568,(R u46 Z678 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5142 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2682 84),Z6118,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3500,Z6873,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,Z7020,(R u1 Z104 1)⟩,⟨(R u84 Z951 84),(R Z4747 u72 72),Z7735,(R u84 Z951 84)⟩,⟨Z2013,(R (R Z5547 u26 26) u100 100),Z2013,Z2013⟩,⟨Z2998,Z6458,Z2998,Z2998⟩⟩,⟨⟨Z366,(R Z4032 u72 72),Z7156,Z366⟩,⟨Z1317,(R (R Z4880 u72 72) u120 120),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5747 u96 96) u120 120),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3162 127),Z6648,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4332 u87 87) u100 100),(R Z7277 u82 82),(R u79 Z556 79)⟩,⟨Z1471,(R Z5011 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6002,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z6791,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z714,Z4506,Z7611,Z714⟩,⟨Z1788,Z5185,Z1788,Z1788⟩,⟨(R u113 Z2744 113),Z6159,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R Z6905 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z159,Z3832,(R Z7051 u82 82),Z159⟩,⟨Z1037,(R (R (R Z4802 u72 72) u87 87) u96 96),Z7766,Z1037⟩,⟨Z2038,(R (R Z5585 u26 26) u120 120),Z2038,Z2038⟩,⟨(R u63 Z3031 63),Z6527,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z429,Z4076,(R Z7192 u82 82),Z429⟩,⟨Z1344,(R Z4906 u87 87),Z1344,Z1344⟩,⟨Z2315,(R (R Z5780 u100 100) u120 120),Z2315,Z2315⟩,⟨Z3199,(R Z6714 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z599,(R Z4374 u26 26),Z7343,Z599⟩,⟨Z1516,Z5052,Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z6042,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z6828,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z739 15),(R Z4548 u96 96),Z7644,(R u15 Z739 15)⟩,⟨Z1830,(R (R Z5430 u26 26) u87 87),Z1830,Z1830⟩,⟨(R u63 Z2814 63),(R Z6206 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,Z6930,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35162 ok35162)
