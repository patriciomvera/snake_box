import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s24967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848737299611694) (lf 57349) (lf 57349)) (node (lf 6715398561535624495238) (lf 1080963977670688822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16443285653) (lf 1062954526560845862) (lf 16443285653) (lf 16443285653)) (node (lf 2105583) (lf 8707908141265799938108) (lf 2105583) (lf 2105583))) (node (node (lf 84122371432581) (lf 774711504548462608) (lf 84122371432581) (lf 84122371432581)) (node (lf 1369155863667130408) (lf 95665833902126) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1876069) (lf 972891874627551295) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 3422773267) (lf 864785696656195608) (lf 3422773267) (lf 3422773267)) (node (lf 35738222026781) (lf 136355548954736) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943819) (lf 127550328438796) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 18143888187405) (lf 927847081589604380) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663173) (lf 127556167467020) (lf 1663173) (lf 1663173)) (node (lf 16577896691) (lf 972880879511109668) (lf 16577896691) (lf 16577896691)) (lf 89619862126608))) (node (node (node (lf 1204359) (lf 107214866694202) (lf 1204359) (lf 1204359)) (node (lf 10920940888539839889416) (lf 13825835086) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1777753) (lf 1004411580500721714) (lf 1777753) (lf 1777753)) (node (lf 8658067553) (lf 8560262135479863541828) (lf 8658067553) (lf 8658067553))) (node (node (lf 11476787339) (lf 6715398548333900709904) (lf 11476787339) (lf 11476787339)) (node (lf 1466517) (lf 1080963974449463350) (lf 1466517) (lf 1466517)) (node (lf 16443547845) (lf 1062977070374420584) (lf 16443547845) (lf 16443547845)) (lf 3244337)) (node (node (lf 1243006692703223812) (lf 783709906368053272) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1564855) (lf 122608834625599) (lf 1564855) (lf 1564855)) (node (lf 16175177901) (lf 747678904554389524) (lf 16175177901) (lf 16175177901)) (lf 3178857)) (node (node (lf 1564823) (lf 11544100904) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125297862) (lf 1044957719029415956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114405) (lf 936859778536783908) (lf 16712114405) (lf 16712114405)) (lf 963877532842246168))) (node (node (node (lf 4630683653) (lf 16107044899) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 136350985551968) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 794719) (lf 1004413780731969604) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 9002983999846767853648) (lf 3260675) (lf 3260675))) (node (node (lf 3154239495) (lf 7600923328666862616592) (lf 3154239495) (lf 3154239495)) (node (lf 1499305) (lf 113262583201856) (lf 1499305) (lf 1499305)) (node (lf 15503777959) (lf 1044909887320260616) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 12282175639) (lf 10201563160) (lf 12282175639) (lf 12282175639)) (node (lf 178127595151426) (lf 1004411577682149384) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040911023) (lf 8560136008302017871892) (lf 16040911023) (lf 16040911023)) (lf 3195253)) (node (node (lf 10805780625) (lf 102265856147496) (lf 10805780625) (lf 10805780625)) (node (lf 16174948497) (lf 114362027737124) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393833) (lf 7231925408891845099558) (lf 66528440393833) (lf 66528440393833)) (lf 864783491727163427))) (node (node (node (lf 13355786375) (lf 131952334995552) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 105564793733166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 106994141370981130044981282) (lf 1004417079401119814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326229)) (node (node (lf 1140957193) (lf 1116971880478933008) (lf 1140957193) (lf 1140957193)) (node (lf 33539064487979) (lf 1080969472007602240) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117024664621465828) (lf 8560226073697495678984) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342663)) (node (node (lf 10268876937) (lf 131952938975260) (lf 10268876937) (lf 10268876937)) (node (lf 1035945575865442498) (lf 105014500835340) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 141303419347153) (lf 972868784883023908) (lf 141303419347153) (lf 141303419347153)) (lf 3383707)) (node (node (lf 1368103) (lf 92367299018792) (lf 1368103) (lf 1368103)) (node (lf 14564352149) (lf 1004400584578973734) (lf 14564352149) (lf 14564352149)) (node (lf 8389615675) (lf 8707836073776157229098) (lf 8389615675) (lf 8389615675)) (lf 107215270019136)))) (node (node (node (node (lf 548869) (lf 878304194132918326) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 12483657786) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106488855) (lf 1004400584847409194) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056431) (lf 8707755023276515573828) (lf 2056431) (lf 2056431))) (node (node (lf 756683911430455428) (lf 756683908678221840) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 7084387493895012302902) (lf 1466419) (lf 1466419)) (node (lf 7047258149) (lf 1044957723055947856) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 12013707411) (lf 94568201273368) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 117654187360342) (lf 12953559227) (lf 12953559227)) (node (lf 15772246187) (lf 972880879511109644) (lf 15772246187) (lf 15772246187)) (lf 3539291)) (node (node (lf 221199) (lf 105561438289948) (lf 221199) (lf 221199)) (node (lf 15906513093) (lf 122605478903828) (lf 15906513093) (lf 15906513093)) (node (lf 16577880275) (lf 891820483057057828) (lf 16577880275) (lf 16577880275)) (lf 94568939978776))) (node (node (node (lf 1597579) (lf 12886237248) (lf 1597579) (lf 1597579)) (node (lf 15637749897) (lf 16107536496) (lf 15637749897) (lf 15637749897)) (node (lf 66526963769369) (lf 1004417078058942514) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658034753) (lf 9003056050843736145988) (lf 8658034753) (lf 8658034753))) (node (node (lf 909820593553129611) (lf 783705506442493968) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 2007229) (lf 864793389479493690) (lf 2007229) (lf 2007229)) (node (lf 7986815079) (lf 74769206706184) (lf 7986815079) (lf 7986815079)) (lf 3195187)) (node (node (lf 10268876947) (lf 105563317338136) (lf 10268876947) (lf 10268876947)) (node (lf 17248559293) (lf 122604673400840) (lf 17248559293) (lf 17248559293)) (node (lf 7584211023) (lf 936830091722522644) (lf 7584211023) (lf 7584211023)) (lf 3342697)) (node (node (lf 8191210140627507527822) (lf 1116987276863143976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 105014500835364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 1062960569982205988) (lf 8121147447) (lf 8121147447)) (lf 107212585271320))) (node (node (node (lf 107762072748165) (lf 16644595832) (lf 107762072748165) (lf 107762072748165)) (node (lf 130304812884139) (lf 136350985584760) (lf 130304812884139) (lf 130304812884139)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 9003074076237361938520) (lf 3178761) (lf 3178761))) (node (node (lf 9731956871) (lf 864770301614358544) (lf 9731956871) (lf 9731956871)) (node (lf 12953510041) (lf 131954281152576) (lf 12953510041) (lf 12953510041)) (node (lf 66527500754985) (lf 7969741112153366380552) (lf 66527500754985) (lf 66527500754985)) (lf 3506497)) (node (node (lf 12282159239) (lf 94569274605596) (lf 12282159239) (lf 12282159239)) (node (lf 1459221259480481796) (lf 1004417075240370184) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211049) (lf 7674728321559367811092) (lf 7584211049) (lf 7584211049)) (lf 3252619)) (node (node (lf 303139) (lf 8855301938875533361192) (lf 303139) (lf 303139)) (node (lf 50033618214931) (lf 122610042732580) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259417176) (lf 7305793449980110340134) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 136352529088632) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 864786794288775214) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1876163) (lf 1044957722384859206) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 114908697059465) (lf 94568200765464) (lf 114908697059465) (lf 114908697059465)) (node (lf 94905178124558541550600218) (lf 13825212494) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117024664621449384) (lf 9002983960264349253640) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3457359)) (node (node (lf 119307817394313) (lf 864786790262095900) (lf 119307817394313) (lf 119307817394313)) (node (lf 8486466157489704943750) (lf 122607492284428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1085498367919587536) (lf 846770192460890148) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 107214061027363)) (node (node (lf 56628540203047) (lf 11678351406) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443400389) (lf 1004410480183771174) (lf 16443400389) (lf 16443400389)) (node (lf 138004951548090) (lf 8560172053591711318066) (lf 138004951548090) (lf 138004951548090)) (lf 11544060000)))) (node (node (node (node (lf 286731) (lf 927848737836482614) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 102266125123642) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311441748167) (lf 936853737262678058) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023615) (lf 7969903274725300846660) (lf 2023615) (lf 2023615))) (node (node (lf 1138699) (lf 837764098355052560) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 8855301946572114755638) (lf 12550856883) (lf 12550856883)) (node (lf 7852564549) (lf 1004421478253002834) (lf 7852564549) (lf 7852564549)) (lf 3408169)) (node (node (lf 14161240211) (lf 94568201551896) (lf 14161240211) (lf 14161240211)) (node (lf 105565801365676) (lf 131949717749856) (lf 105565801365676) (lf 105565801365676)) (node (lf 1639378441600868458) (lf 1044942872669356044) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440993)) (node (node (lf 1319063) (lf 1015836) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 1004400583371014164) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 972885277557686308) (lf 16309182643) (lf 16309182643)) (lf 878301993096364056))) (node (node (node (lf 872488965) (lf 1116998268757737507) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 1080977171810222158) (lf 102816082665643) (lf 102816082665643)) (node (lf 136903762043033) (lf 1062954527366152242) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249018097) (lf 8560262136579375169606) (lf 17249018097) (lf 17249018097))) (node (node (lf 1206980094170578948) (lf 7084369458605781860368) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11437512784544503578646) (lf 12483035194) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040927463) (lf 7231790284410349322248) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 1253525) (lf 9150449835259330035736) (lf 1253525) (lf 1253525)) (node (lf 581699) (lf 860278797419986952) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 6936723450620822208532) (lf 7449731119) (lf 7449731119)) (lf 3309933)) (node (node (lf 4362346525) (lf 95668786282536) (lf 4362346525) (lf 4362346525)) (node (lf 62127843434513) (lf 105015306240036) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 1062963868517138468) (lf 16712130791) (lf 16712130791)) (lf 107214597963804))) (node (node (node (lf 4764803079) (lf 113262784675918) (lf 4764803079) (lf 4764803079)) (node (lf 129754989961386) (lf 8855256906177794457646) (lf 129754989961386) (lf 129754989961386)) (node (lf 106390194929471083827036192) (lf 1044957722250641476) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326217)) (node (node (lf 13892706443) (lf 9664462864) (lf 13892706443) (lf 13892706443)) (node (lf 2040001) (lf 8855365002464456196160) (lf 2040001) (lf 2040001)) (node (lf 108807751488355205487820840) (lf 7305793433487435923464) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195205)) (node (node (lf 13745439023113) (lf 95669054717980) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 1044957718224109576) (lf 1630279) (lf 1630279)) (node (lf 7584194641) (lf 8707836061681529323540) (lf 7584194641) (lf 7584194641)) (lf 3506553)) (node (node (lf 1368227) (lf 11275075624) (lf 1368227) (lf 1368227)) (node (lf 16309215443) (lf 129755190755364) (lf 16309215443) (lf 16309215443)) (node (lf 16712114409) (lf 8560199068592405823526) (lf 16712114409) (lf 16712114409)) (lf 92369916264488))) (node (node (node (lf 13745036271623) (lf 7084234350616960499728) (lf 13745036271623) (lf 13745036271623)) (node (lf 4362461201) (lf 131953073193006) (lf 4362461201) (lf 4362461201)) (node (lf 1892547) (lf 936859785985917002) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 114358941237384) (lf 83569326391320) (lf 114358941237384) (lf 114358941237384)) (node (lf 138001260109995) (lf 14362083414) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742795) (lf 936830091722391564) (lf 7315742795) (lf 7315742795)) (lf 3162451)) (node (node (lf 1946378251) (lf 1116988373152940060) (lf 1946378251) (lf 1946378251)) (node (lf 12175328513094792527882) (lf 122608834625548) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 882803388063301668) (lf 1990771) (lf 1990771)) (lf 107213927612432)) (node (node (lf 88859811120682653817520134) (lf 1116988376643207214) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2007257) (lf 936853736994242598) (lf 2007257) (lf 2007257)) (node (lf 70926889558077) (lf 8560172059089269456956) (lf 70926889558077) (lf 70926889558077)) (lf 136352529481848)))) (node (node (node (node (lf 1204357) (lf 1116999922186387510) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 105564659777600) (lf 2751766537) (lf 2751766537)) (node (lf 8191327264458147414166) (lf 1099000916034355242) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445859000902036996286) (lf 7969930296323065118788) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5033271307) (lf 94567664451600) (lf 5033271307) (lf 5033271307)) (node (lf 16308986035) (lf 12214599734) (lf 16308986035) (lf 16308986035)) (node (lf 16443580645) (lf 1044957723592818776) (lf 16443580645) (lf 16443580645)) (lf 3162411)) (node (node (lf 15944596496403) (lf 7600842268271616311320) (lf 15944596496403) (lf 15944596496403)) (node (lf 516151) (lf 14965792804) (lf 516151) (lf 516151)) (node (lf 132507057873069) (lf 1044949469739221004) (lf 132507057873069) (lf 132507057873069)) (lf 3539297)) (node (node (lf 1269903) (lf 783720904437121064) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 1004413777510744084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250681444) (lf 936857579513495588) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 10200834072))) (node (node (node (lf 1409392645) (lf 13826023502) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 1117010366875762774) (lf 129205167038635) (lf 129205167038635)) (node (lf 12765570287405265141786) (lf 1004411581171810364) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 8707800062571324244042) (lf 3162371) (lf 3162371))) (node (node (lf 3154255887) (lf 7084387473004291375120) (lf 3154255887) (lf 3154255887)) (node (lf 12282290327) (lf 1116994970223067194) (lf 12282290327) (lf 12282290327)) (node (lf 16040911047) (lf 882780298319003656) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 1677910023) (lf 10201284632) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 1004400582565707784) (lf 1630403) (lf 1630403)) (node (lf 16175194287) (lf 7231970434992514236436) (lf 16175194287) (lf 16175194287)) (lf 3457393)) (node (node (lf 6509830169) (lf 100066832859176) (lf 6509830169) (lf 6509830169)) (node (lf 12396716473473078771728) (lf 108864469516324) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781975) (lf 1098997064119549988) (lf 16577781975) (lf 16577781975)) (lf 94569274605603))) (node (node (node (lf 4765048839) (lf 117658683703382) (lf 4765048839) (lf 4765048839)) (node (lf 7449468967) (lf 102266258800686) (lf 7449468967) (lf 7449468967)) (node (lf 876647) (lf 1099000917779185732) (lf 876647) (lf 876647)) (lf 3178773)) (node (node (lf 1187857) (lf 927820694518611984) (lf 1187857) (lf 1187857)) (node (lf 12953395353) (lf 1080969471202164800) (lf 12953395353) (lf 12953395353)) (node (lf 132506789404841) (lf 8707745983091911983112) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)) (node (node (lf 10330573015638421454856) (lf 1409052) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12027736546106338197510) (lf 105013292728332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192107241) (lf 891803990382395428) (lf 132507192107241) (lf 132507192107241)) (lf 3375485)) (node (node (lf 1315106069458231330) (lf 927833888658145320) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1089988771729391762) (lf 134155384815652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712016089) (lf 8707908129171172032550) (lf 16712016089) (lf 16712016089)) (lf 107214062059566))) (node (node (node (lf 9740061023700435124228) (lf 94567663894544) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583834153) (lf 8855364992568851546158) (lf 7583834153) (lf 7583834153)) (node (lf 1925283) (lf 1044946177043005514) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 1204243) (lf 756688308603781144) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 16643981402) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040960235) (lf 107756703219724) (lf 16040960235) (lf 16040960235)) (lf 3490135)) (node (node (lf 12550627475) (lf 864793387331960860) (lf 12550627475) (lf 12550627475)) (node (lf 1053955576127045770) (lf 122609505796108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896979) (lf 1062947375842476068) (lf 7986896979) (lf 7986896979)) (lf 10939924496)) (node (node (lf 127005338443943) (lf 12215222326) (lf 127005338443943) (lf 127005338443943)) (node (lf 16443449493) (lf 972882534013272102) (lf 16443449493) (lf 16443449493)) (node (lf 14020102025498824900668) (lf 8707800054874742849596) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 11677319203))))) (node (node (node (node (node (lf 90117) (lf 1116988373152940067) (lf 90117) (lf 90117)) (node (lf 8486322024707362447522) (lf 1116992774689718326) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098997070428668052) (lf 1062972118746890278) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2105567) (lf 7674737355146901635140) (lf 2105567) (lf 2105567))) (node (node (lf 92918464454789) (lf 6420223621556246741008) (lf 92918464454789) (lf 92918464454789)) (node (lf 1369155862459121680) (lf 9150666020136072118318) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 7315726437) (lf 972891881539829840) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 5570453523) (lf 11543969816) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 16107143280) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943787) (lf 129749620129804) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 33537050976269) (lf 105559559241756) (lf 33537050976269) (lf 33537050976269)) (node (lf 15906463941) (lf 127558314950668) (lf 15906463941) (lf 15906463941)) (node (lf 16846332147) (lf 1044938474622779428) (lf 16846332147) (lf 16846332147)) (lf 1080953530431176720))) (node (node (node (lf 1335431) (lf 107214866743354) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 14362706006) (lf 11342766217) (lf 11342766217)) (node (lf 66526963769431) (lf 909832140035276850) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658067521) (lf 8707836088069808390212) (lf 8658067521) (lf 8658067521))) (node (node (lf 11476885643) (lf 6862972500923845558288) (lf 11476885643) (lf 11476885643)) (node (lf 2007219) (lf 105565599039546) (lf 2007219) (lf 2007219)) (node (lf 1099008067021611204) (lf 1099005867393450088) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3309873)) (node (node (lf 1243008891726479364) (lf 7084387477402337886232) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564847) (lf 122609640030271) (lf 1564847) (lf 1564847)) (node (lf 15906676909) (lf 846758097832935444) (lf 15906676909) (lf 15906676909)) (lf 3211625)) (node (node (lf 1826967) (lf 927836092513239080) (lf 1826967) (lf 1826967)) (node (lf 8191291231262545068174) (lf 1062954525352886292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2040053) (lf 945866977925742628) (lf 2040053) (lf 2040053)) (lf 89620398997528))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 11543740512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778331) (lf 936856487451033668) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 8707908152260916215888) (lf 3285391) (lf 3285391))) (node (node (lf 5301723143) (lf 864770299735310352) (lf 5301723143) (lf 5301723143)) (node (lf 1499289) (lf 117660629778496) (lf 1499289) (lf 1499289)) (node (lf 9076870068535266164902) (lf 1062924286098178056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 14429659287) (lf 83569326899224) (lf 14429659287) (lf 14429659287)) (node (lf 178125514752004) (lf 909832137216704520) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040714415) (lf 8707709960891962720276) (lf 16040714415) (lf 16040714415)) (lf 3228021)) (node (node (lf 12953329817) (lf 837761896110571560) (lf 12953329817) (lf 12953329817)) (node (lf 131955422773392) (lf 122609505796132) (lf 131955422773392) (lf 131955422773392)) (node (lf 70926621122665) (lf 7231970444888118886438) (lf 70926621122665) (lf 70926621122665)) (lf 864783498371137576))) (node (node (node (lf 11208351879) (lf 136350381572192) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 864786792409727022) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1892581) (lf 1004418178912763974) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 44531361882121) (lf 79173159485456) (lf 44531361882121) (lf 44531361882121)) (node (lf 67624059232307) (lf 1116998269026631744) (lf 67624059232307) (lf 67624059232307)) (node (lf 1080992019110461608) (lf 9002947931467330224136) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162443)) (node (node (lf 119307280490633) (lf 136350985551900) (lf 119307280490633) (lf 119307280490633)) (node (lf 963883583311200390) (lf 122606686879756) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 141303419314385) (lf 1044926379994693668) (lf 141303419314385) (lf 141303419314385)) (lf 3441023)) (node (node (lf 30239724216359) (lf 819750801236213806) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728709) (lf 860290894061338662) (lf 1728709) (lf 1728709)) (node (lf 8255135803) (lf 7305793456577180106802) (lf 8255135803) (lf 8255135803)) (lf 1409187)))) (node (node (node (node (lf 90119) (lf 864791188308672547) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 102266124894266) (lf 1384489) (lf 1384489)) (node (lf 47834326425623) (lf 882810541734133802) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056415) (lf 9002902928456405270596) (lf 2056415) (lf 2056415))) (node (node (lf 756688309476966532) (lf 8855193839290336739344) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 32439284424723) (lf 105565330604086) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852630117) (lf 1062963874087403600) (lf 7852630117) (lf 7852630117)) (lf 3260711)) (node (node (lf 12013723795) (lf 94568201322520) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187757) (lf 1080981565830070358) (lf 106115557187757) (lf 106115557187757)) (node (lf 1941613) (lf 909834881834975244) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 188431) (lf 786460) (lf 188431) (lf 188431)) (node (lf 1941713) (lf 860278798225293332) (lf 1941713) (lf 1941713)) (node (lf 16577880243) (lf 909834881834975268) (lf 16577880243) (lf 16577880243)) (lf 107213927677976))) (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (node (lf 127554691580040) (lf 16644407416) (lf 127554691580040) (lf 127554691580040)) (node (lf 1549304248486510616) (lf 1004418177570586674) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8657969249) (lf 9003074065242245660740) (lf 8657969249) (lf 8657969249))) (node (node (lf 9887580933094851559428) (lf 8855220860888101011472) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 2007189) (lf 8855301948771138011194) (lf 2007189) (lf 2007189)) (node (lf 7047274567) (lf 972852292208394248) (lf 7047274567) (lf 7047274567)) (lf 3277107)) (node (node (lf 1220755) (lf 7600923333064909127704) (lf 1220755) (lf 1220755)) (node (lf 1153027620231151776) (lf 1004384089891045384) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584210991) (lf 972858889278357524) (lf 7584210991) (lf 7584210991)) (lf 3178861)) (node (node (lf 1318945) (lf 94569275293736) (lf 1318945) (lf 1318945)) (node (lf 1712209) (lf 122606686879780) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 1098989367538040868) (lf 7986798647) (lf 7986798647)) (lf 107213658325020))) (node (node (node (lf 1105927) (lf 1597564) (lf 1105927) (lf 1105927)) (node (lf 12617883818) (lf 7084369475098456277038) (lf 12617883818) (lf 12617883818)) (node (lf 1827023) (lf 972885277557686335) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 9003074085033454960744) (lf 3211529) (lf 3211529))) (node (node (lf 11745239183) (lf 113259361976336) (lf 11745239183) (lf 11745239183)) (node (lf 16711606441) (lf 136352327729216) (lf 16711606441) (lf 16711606441)) (node (lf 66528037642341) (lf 8560036922513145774088) (lf 66528037642341) (lf 66528037642341)) (lf 3522881)) (node (node (lf 14429642887) (lf 864783491727163420) (lf 14429642887) (lf 14429642887)) (node (lf 1876165) (lf 1004418174752014344) (lf 1876165) (lf 1876165)) (node (lf 62129722695761) (lf 7969876226739257507860) (lf 62129722695761) (lf 62129722695761)) (lf 3375481)) (node (node (lf 319523) (lf 864783495753891880) (lf 319523) (lf 319523)) (node (lf 63228026183699) (lf 127556167467044) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130793) (lf 7674728331454972461094) (lf 16712130793) (lf 16712130793)) (lf 11274838056))) (node (node (node (lf 13356032135) (lf 684626310076760080) (lf 13356032135) (lf 13356032135)) (node (lf 4362461225) (lf 113261375242286) (lf 4362461225) (lf 4362461225)) (node (lf 1876131) (lf 1062958376529264710) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 114909770817673) (lf 783709901133414424) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916399648939) (lf 131955220676686) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925227) (lf 81366276538380) (lf 1925227) (lf 1925227)) (lf 3490127)) (node (node (lf 14563877001) (lf 11677319196) (lf 14563877001) (lf 14563877001)) (node (lf 1663051) (lf 107764957872140) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837136) (lf 936842186350477348) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 756694357259911184)) (node (node (lf 88858040197222780681601030) (lf 927837192293302318) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584277) (lf 1004411579695415334) (lf 14161584277) (lf 14161584277)) (node (lf 68727732084845) (lf 7969930286427460468786) (lf 68727732084845) (lf 68727732084845)) (lf 13087637600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534855512118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 12886310976) (lf 2751782921) (lf 2751782921)) (node (lf 135804250415303) (lf 1004418177033715754) (lf 135804250415303) (lf 135804250415303)) (node (lf 1958111) (lf 8707773037675025088580) (lf 1958111) (lf 1958111))) (node (node (lf 1006739467) (lf 864785696119324688) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 9150449851752004452406) (lf 12282388627) (lf 12282388627)) (node (lf 7852564517) (lf 1044957723190165586) (lf 7852564517) (lf 7852564517)) (lf 3424553)) (node (node (lf 14161436819) (lf 6862972505321892069400) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 1117024657305698416) (lf 1564735) (lf 1564735)) (node (lf 1639378441399517284) (lf 1062957271447273484) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473761)) (node (node (lf 1319055) (lf 131948912312348) (lf 1319055) (lf 1319055)) (node (lf 44535523139655) (lf 882810540257738772) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 1044942872669356068) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878304192119652376))) (node (node (node (lf 1409359877) (lf 1116998268757762112) (lf 1409359877) (lf 1409359877)) (node (lf 96218878664843) (lf 1117005968829251662) (lf 96218878664843) (lf 96218878664843)) (node (lf 136354006220952) (lf 1062972119552196658) (lf 136354006220952) (lf 136354006220952)) (node (lf 17249018049) (lf 8707836089169320017990) (lf 17249018049) (lf 17249018049))) (node (node (lf 1206980094371930116) (lf 100065222246416) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11437512784544503480342) (lf 131953878499386) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577798375) (lf 7674512142180183867400) (lf 16577798375) (lf 16577798375)) (lf 3506487)) (node (node (lf 1220741) (lf 864774699660869656) (lf 1220741) (lf 1220741)) (node (lf 614467) (lf 1004393985495842824) (lf 614467) (lf 614467)) (node (lf 16175194347) (lf 7231871355800711905300) (lf 16175194347) (lf 16175194347)) (lf 3342701)) (node (node (lf 6509830173) (lf 783718700582027304) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192721) (lf 122607492284452) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130775) (lf 1098992666072973348) (lf 16712130775) (lf 16712130775)) (lf 1597468))) (node (node (node (lf 2617368583) (lf 1080977171206242382) (lf 2617368583) (lf 2617368583)) (node (lf 15839232173) (lf 9150404811357684154414) (lf 15839232173) (lf 15839232173)) (node (lf 843877) (lf 1062957277017636932) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 11745222791) (lf 131951059927056) (lf 11745222791) (lf 11745222791)) (node (lf 1384601) (lf 927847084676726848) (lf 1384601) (lf 1384601)) (node (lf 13282160193960349040680) (lf 7674728314962298044424) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227973)) (node (node (lf 18143619751945) (lf 100067101294620) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687948871) (lf 1062954524547579912) (lf 56630687948871) (lf 56630687948871)) (node (lf 8657969257) (lf 801731996492808228) (lf 8657969257) (lf 8657969257)) (lf 3539321)) (node (node (lf 1400995) (lf 131952670539816) (lf 1400995) (lf 1400995)) (node (lf 14430134419) (lf 129749620613156) (lf 14430134419) (lf 14430134419)) (node (lf 16712114393) (lf 8560226090190170095654) (lf 16712114393) (lf 16712114393)) (lf 1080956280485314600))) (node (node (node (lf 13745036271621) (lf 83572547584016) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583834159) (lf 136351119769646) (lf 7583834159) (lf 7583834159)) (node (lf 1892515) (lf 1004418179181199434) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 114359947894926) (lf 774711505085333528) (lf 114359947894926) (lf 114359947894926)) (node (lf 138001260044443) (lf 131955757547606) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742763) (lf 91262015537164) (lf 7315742763) (lf 7315742763)) (lf 3342675)) (node (node (lf 3959660571) (lf 95665833492508) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519691862294538) (lf 111063492804620) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255348851) (lf 891810587452260388) (lf 8255348851) (lf 8255348851)) (lf 878297594512916496)) (node (node (lf 88859811120685952352403462) (lf 95669055356974) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777813) (lf 1004417077253636134) (lf 1777813) (lf 1777813)) (node (lf 68727329366077) (lf 9002893916859104002108) (lf 68727329366077) (lf 68727329366077)) (lf 878301994572759086)))) (node (node (node (node (lf 1335429) (lf 107214598537270) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 1080969475228827712) (lf 7046766629) (lf 7046766629)) (node (lf 9076798002144061571222) (lf 882810542271004722) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105473) (lf 8560226106682844512324) (lf 2105473) (lf 2105473))) (node (node (lf 2885804043) (lf 1080958478233501712) (lf 2885804043) (lf 2885804043)) (node (lf 16308920467) (lf 131953610063926) (lf 16308920467) (lf 16308920467)) (node (lf 15638241477) (lf 1062968272133914712) (lf 15638241477) (lf 15638241477)) (lf 3195179)) (node (node (lf 15944596496389) (lf 783709904489005080) (lf 15944596496389) (lf 15944596496389)) (node (lf 516143) (lf 122606687084582) (lf 516143) (lf 516143)) (node (lf 15906726061) (lf 1062963868517138444) (lf 15906726061) (lf 15906726061)) (lf 3162467)) (node (node (lf 1564827) (lf 819749701456150568) (lf 1564827) (lf 1564827)) (node (lf 114912858300615) (lf 1004417076045676564) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675405039932162148) (lf 972886377069330468) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 13087473688))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498123) (lf 11543511130) (lf 129204227498123) (lf 129204227498123)) (node (lf 12765696389844703002650) (lf 891820491177246788) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 8707836091368343273546) (lf 3187075) (lf 3187075))) (node (node (lf 5301739535) (lf 102264245534736) (lf 5301739535) (lf 5301739535)) (node (lf 16577388711) (lf 1116994970223116346) (lf 16577388711) (lf 16577388711)) (node (lf 16040911015) (lf 909801896485879816) (lf 16040911015) (lf 16040911015)) (lf 3506491)) (node (node (lf 3691192343) (lf 10201333784) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 882810539452432392) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 7305757411287486660628) (lf 16040943823) (lf 16040943823)) (lf 3482023)) (node (node (lf 4362346513) (lf 819747497601056808) (lf 4362346513) (lf 4362346513)) (node (lf 16174948559) (lf 122608834625572) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 1062977062656868388) (lf 16577781943) (lf 16577781943)) (lf 94569275613224))) (node (node (node (lf 9597689991) (lf 1117010366271782998) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 837765194645454894) (lf 96218744414351) (lf 96218744414351)) (node (lf 942183) (lf 909835989198389318) (lf 942183) (lf 942183)) (lf 3195157)) (node (node (lf 9346855575561) (lf 8855364976076177129488) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711688361) (lf 1116998268757999680) (lf 16711688361) (lf 16711688361)) (node (lf 136905372803301) (lf 9002893888271801679880) (lf 136905372803301) (lf 136905372803301)) (lf 3162439)) (node (node (lf 10268893321) (lf 117659287601180) (lf 10268893321) (lf 10268893321)) (node (lf 12027736550504384708614) (lf 122605478772748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507192107217) (lf 909818389160312868) (lf 132507192107217) (lf 132507192107217)) (lf 3391869)) (node (node (lf 10773348921001831055364) (lf 963862685677174824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1777875) (lf 860280998456541222) (lf 1777875) (lf 1777875)) (node (lf 9445854497302812360920) (lf 7969840210036866383914) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 100067102187574))) (node (node (node (lf 9740061028098481635332) (lf 837748699420655632) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583637521) (lf 927837189072076846) (lf 7583637521) (lf 7583637521)) (node (lf 1990851) (lf 1044957722653294666) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 1812111379) (lf 783720903363379224) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 16107044960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846266603) (lf 111055640756236) (lf 16846266603) (lf 16846266603)) (lf 3539287)) (node (node (lf 12550627467) (lf 12482723868) (lf 12550627467) (lf 12550627467)) (node (lf 14027415749) (lf 122609640030220) (lf 14027415749) (lf 14027415749)) (node (lf 8255332435) (lf 882808885621522468) (lf 8255332435) (lf 8255332435)) (lf 13087408144)) (node (node (lf 100617059360903) (lf 927841590339813430) (lf 100617059360903) (lf 100617059360903)) (node (lf 2007237) (lf 1004421475300212774) (lf 2007237) (lf 2007237)) (node (lf 115457138689183988937637950) (lf 9002947960054632546364) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 11678277678))))) (node (node (node (node (node (lf 155653) (lf 1116988373153112110) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 100067101868086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 1098983323579875366) (lf 1761367) (lf 1761367)) (node (lf 2105535) (lf 7748524331441874059332) (lf 2105535) (lf 2105535))) (node (node (lf 92919001391241) (lf 7084306408210998558736) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369155863667130384) (lf 1080959576402952238) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 7852597349) (lf 1004421478118785104) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 10134659219) (lf 927836091439497240) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 963883576398102606) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 134148203511820) (lf 16846250187) (lf 16846250187)) (lf 3440987)) (node (node (lf 10478020867438799962132) (lf 1080969471201902620) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1941707) (lf 134155384815628) (lf 1941707) (lf 1941707)) (node (lf 16443662547) (lf 1062952873400696868) (lf 16443662547) (lf 16443662547)) (lf 1116999919636250640))) (node (node (node (lf 1597575) (lf 107214866972730) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 1409114) (lf 15637749927) (lf 15637749927)) (node (lf 53332287348761) (lf 1004413779524010034) (lf 53332287348761) (lf 53332287348761)) (node (lf 8658034801) (lf 9002983993249698086980) (lf 8658034801) (lf 8658034801))) (node (node (lf 13624369291) (lf 7084333429808762830864) (lf 13624369291) (lf 13624369291)) (node (lf 16443138197) (lf 7600923351756606799930) (lf 16443138197) (lf 16443138197)) (node (lf 1892455) (lf 1099008066416705644) (lf 1892455) (lf 1892455)) (lf 3326257)) (node (node (lf 1243008891927830532) (lf 102264782405656) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1581121) (lf 134155384815679) (lf 1581121) (lf 1581121)) (node (lf 1080994218402152620) (lf 882786895388770324) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3260777)) (node (node (lf 1564815) (lf 94569275064360) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297806) (lf 1062972117538930708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007269) (lf 972888576092618788) (lf 2007269) (lf 2007269)) (lf 107212585041944))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 1117024660526923888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 778327) (lf 1004417079266902084) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 9003074071839315427408) (lf 3293443) (lf 3293443))) (node (node (lf 5301985295) (lf 8855301925681393827856) (lf 5301985295) (lf 5301985295)) (node (lf 2039991) (lf 12885639232) (lf 2039991) (lf 2039991)) (node (lf 1908841) (lf 1098953083654012936) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 12282159251) (lf 1116976278525394968) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 1004413776705437704) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8855513644349823500462) (lf 7305793440084505690132) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)) (node (node (lf 12953329809) (lf 105564391079976) (lf 12953329809) (lf 12953329809)) (node (lf 1728595) (lf 122609640030244) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 7969840207837843128358) (lf 66528306077785) (lf 66528306077785)) (lf 864783491928686632))) (node (node (node (lf 13355835527) (lf 13087244384) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 8855301942174068244526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1925349) (lf 1004421477447696454) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 5435957261) (lf 9150666003643397701648) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117020816129425576) (lf 8560262102494514708488) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195211)) (node (node (lf 14563877013) (lf 11543740444) (lf 14563877013) (lf 14563877013)) (node (lf 1035941177349128326) (lf 105014769303564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445818464107210014928) (lf 1062940778772611108) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3506559)) (node (node (lf 56628540153895) (lf 837765199745728558) (lf 56628540153895) (lf 56628540153895)) (node (lf 2007251) (lf 1004406082137194534) (lf 2007251) (lf 2007251)) (node (lf 16846315707) (lf 7674728338052042227762) (lf 16846315707) (lf 16846315707)) (lf 1597612)))) (node (node (node (node (lf 155655) (lf 864791188510081078) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 1080966176693944378) (lf 2751782949) (lf 2751782949)) (node (lf 103367511432038939215151126) (lf 1004410480452206634) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023663) (lf 7674755369545411149892) (lf 2023663) (lf 2023663))) (node (node (lf 756688309946753158) (lf 783720902826508304) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11289920813158002606098) (lf 7896071254737473241142) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7315693637) (lf 1062972121565462608) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 14161207443) (lf 1080958478770372632) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 136347495694426) (lf 12685107373) (lf 12685107373)) (node (lf 13429788193594314408036) (lf 936856480001851404) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375457)) (node (node (lf 86441664369572614215221262) (lf 16107044892) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941701) (lf 1004393986301149204) (lf 1941701) (lf 1941701)) (node (lf 16846315731) (lf 936856480001851428) (lf 16846315731) (lf 16846315731)) (lf 783709901133471768))) (node (node (node (lf 7158066364012550996100) (lf 13087801408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1409148) (lf 1400875) (lf 1400875)) (node (lf 16711885015) (lf 1004421476105519154) (lf 16711885015) (lf 16711885015)) (node (lf 8657969217) (lf 7969903275824812474438) (lf 8657969217) (lf 8657969217))) (node (node (lf 1206973497100812292) (lf 9150368766067990708240) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134153036513428) (lf 9150449853951027707962) (lf 134153036513428) (lf 134153036513428)) (node (lf 7047274535) (lf 666607514057605128) (lf 7047274535) (lf 7047274535)) (lf 3326259)) (node (node (lf 10268876933) (lf 864774697781821464) (lf 10268876933) (lf 10268876933)) (node (lf 1597507) (lf 105012487553032) (lf 1597507) (lf 1597507)) (node (lf 7449960495) (lf 1044916484390027284) (lf 7449960495) (lf 7449960495)) (lf 3195245)) (node (node (lf 2214830105) (lf 6862972514117985091624) (lf 2214830105) (lf 2214830105)) (node (lf 62128917192783) (lf 105014769303588) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 972891874627551268) (lf 7986667575) (lf 7986667575)) (lf 11544059932))) (node (node (node (lf 1006706695) (lf 963883583041880142) (lf 1006706695) (lf 1006706695)) (node (lf 129754989961386) (lf 100067235512366) (lf 129754989961386) (lf 129754989961386)) (node (lf 12987084341976450662432) (lf 1004421477313478724) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3260681)) (node (node (lf 13892722831) (lf 117657408552976) (lf 13892722831) (lf 13892722831)) (node (lf 1581225) (lf 12885917760) (lf 1581225) (lf 1581225)) (node (lf 66528037642281) (lf 7674647250169005228040) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 14429905047) (lf 11274616860) (lf 14429905047) (lf 14429905047)) (node (lf 1613957) (lf 1004421473286946824) (lf 1613957) (lf 1613957)) (node (lf 7584194665) (lf 8707745989688981749780) (lf 7584194665) (lf 7584194665)) (lf 3424633)) (node (node (lf 352291) (lf 113260972589096) (lf 352291) (lf 352291)) (node (lf 12470512451469747699730) (lf 127558314950692) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130777) (lf 7969876236634862157862) (lf 16712130777) (lf 16712130777)) (lf 13087604776))) (node (node (node (lf 7305658333200028598407) (lf 774702708455309328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154452497) (lf 117659421818926) (lf 3154452497) (lf 3154452497)) (node (lf 1925351) (lf 1062972120894373958) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 87970662170760) (lf 864774695634042904) (lf 87970662170760) (lf 87970662170760)) (node (lf 103916399583387) (lf 136353267253326) (lf 103916399583387) (lf 103916399583387)) (node (lf 7449976939) (lf 846758097832804364) (lf 7449976939) (lf 7449976939)) (lf 3211601)) (node (node (lf 7969714099905612644488) (lf 927837185984806940) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 50033081278475) (lf 122608700391436) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153054011731804368) (lf 972870983906312228) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 94568939913232)) (node (node (lf 88859811120685952419553314) (lf 95669055127598) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16443400341) (lf 909832139229970470) (lf 16443400341) (lf 16443400341)) (node (lf 68727732084797) (lf 7674728343549600366652) (lf 68727732084797) (lf 68727732084797)) (lf 131954482970736)))) (node (node (node (node (lf 1106053) (lf 107214598258742) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 927847087897952320) (lf 7046766631) (lf 7046766631)) (node (lf 119311441649815) (lf 1004421475568648234) (lf 119311441649815) (lf 119311441649815)) (node (lf 1958079) (lf 9002920942854914785348) (lf 1958079) (lf 1958079))) (node (node (lf 1812045835) (lf 11543904272) (lf 1812045835) (lf 1812045835)) (node (lf 16308953267) (lf 864791192335286326) (lf 16308953267) (lf 16308953267)) (node (lf 6778560549) (lf 1062972121699680338) (lf 6778560549) (lf 6778560549)) (lf 3457321)) (node (node (lf 7748434236364146507923) (lf 7084333434206809341976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 122604673818632) (lf 532543) (lf 532543)) (node (lf 1639378441600868452) (lf 936859778536783884) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490145)) (node (node (lf 1564833) (lf 1117024657037197340) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929465414) (lf 1004410478975811604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 1062957271447273508) (lf 2007157) (lf 2007157)) (lf 864774695634100248))) (node (node (node (lf 2483101701) (lf 105561438314560) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 113261241401422) (lf 129204361732267) (lf 129204361732267)) (node (lf 67626072694859) (lf 1099000916571226162) (lf 67626072694859) (lf 67626072694859)) (node (lf 17248952513) (lf 7969930299621600002122) (lf 17248952513) (lf 17248952513))) (node (node (lf 1171471) (lf 819734303461523472) (lf 1171471) (lf 1171471)) (node (lf 12282388647) (lf 12483264570) (lf 12282388647) (lf 12282388647)) (node (lf 15638257863) (lf 747672307484622856) (lf 15638257863) (lf 15638257863)) (lf 3522871)) (node (node (lf 1237015) (lf 113259898847256) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 860280996443275272) (lf 680003) (lf 680003)) (node (lf 16175194343) (lf 8560036929110215540756) (lf 16175194343) (lf 16175194343)) (lf 3285391)) (node (node (lf 2214797329) (lf 8855220874082240544808) (lf 2214797329) (lf 2214797329)) (node (lf 1513271053890756686) (lf 107764957872164) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880279) (lf 1044953867785797668) (lf 16577880279) (lf 16577880279)) (lf 117660831105052))) (node (node (node (lf 4764852231) (lf 1117005970372755534) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 819750798014988334) (lf 1433647) (lf 1433647)) (node (lf 876645) (lf 1062972120760156228) (lf 876645) (lf 876645)) (lf 3293453)) (node (node (lf 13892706439) (lf 136349106503696) (lf 13892706439) (lf 13892706439)) (node (lf 2039977) (lf 963875879816708160) (lf 2039977) (lf 2039977)) (node (lf 13282196222757368004648) (lf 7748515291257270468616) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260741)) (node (node (lf 48929945329673) (lf 102266124582940) (lf 48929945329673) (lf 48929945329673)) (node (lf 47834057990151) (lf 1062972116733624328) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161873) (lf 846767993437601828) (lf 7584161873) (lf 7584161873)) (lf 3187075)) (node (node (lf 1466531) (lf 136350717116456) (lf 1466531) (lf 1466531)) (node (lf 16309182611) (lf 129757338239012) (lf 16309182611) (lf 16309182611)) (node (lf 17249018089) (lf 8560262118987189125158) (lf 17249018089) (lf 17249018089)) (lf 107213659013160))) (node (node (node (lf 22541666230281) (lf 684626314640162832) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583686673) (lf 11677958190) (lf 7583686673) (lf 7583686673)) (node (lf 1990891) (lf 972888583004946506) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 936836693155233928) (lf 92369177608216) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7010609527555859234970) (lf 136353804124246) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8255266891) (lf 97859890610188) (lf 8255266891) (lf 8255266891)) (lf 3359063)) (node (node (lf 6107144219) (lf 864791188308672540) (lf 6107144219) (lf 6107144219)) (node (lf 15772278987) (lf 122609103093772) (lf 15772278987) (lf 15772278987)) (node (lf 7852679251) (lf 936846584397053988) (lf 7852679251) (lf 7852679251)) (lf 878301992559493136)) (node (node (lf 100617059377319) (lf 837769597792239670) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443449541) (lf 945860936248999974) (lf 16443449541) (lf 16443449541)) (node (lf 14020102025499227619388) (lf 7969930291925018607676) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 864786790262095907)))) (node (node (node (node (lf 1597573) (lf 13087752250) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 1116998272247857216) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798002144061472918) (lf 1004410480989077554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067577) (lf 8707800059272789360708) (lf 8658067577) (lf 8658067577))) (node (node (lf 5033287691) (lf 1116987275252531216) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 963870382258569270) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443613413) (lf 1062972122102333528) (lf 16443613413) (lf 16443613413)) (lf 3178801)) (node (node (lf 10182728842672787832836) (lf 8855220865286147522584) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581247) (lf 105014501302310) (lf 1581247) (lf 1581247)) (node (lf 16175177957) (lf 1062968266563715084) (lf 16175177957) (lf 16175177957)) (lf 3309923)) (node (node (lf 1826971) (lf 837764099965665320) (lf 1826971) (lf 1826971)) (node (lf 131405666967751) (lf 1004418175557320724) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407238955417700) (lf 1044943972181000228) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 927848735823216664))) (node (node (node (lf 4630618117) (lf 1597530) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 131952938975322) (lf 129205167055019) (lf 129205167055019)) (node (lf 12765696389844702937114) (lf 1004411581708681284) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3219847) (lf 9002983996548232970314) (lf 3219847) (lf 3219847))) (node (node (lf 3154239499) (lf 837748701971038224) (lf 3154239499) (lf 3154239499)) (node (lf 9076653868811560468630) (lf 9150666026733141884986) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781959) (lf 936823494652755976) (lf 16577781959) (lf 16577781959)) (lf 3522875)) (node (node (lf 5838675991) (lf 131951596797976) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 1004410478170505224) (lf 1728707) (lf 1728707)) (node (lf 16040943791) (lf 7453331363877431509012) (lf 16040943791) (lf 16040943791)) (lf 3539313)) (node (node (lf 6509830161) (lf 819747499480105000) (lf 6509830161) (lf 6509830161)) (node (lf 14027448465) (lf 111063492804644) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 1099005860212703268) (lf 16577650871) (lf 16577650871)) (lf 94569274826792))) (node (node (node (lf 10134560903) (lf 1117010368419266646) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 9150422825756193669166) (lf 131403384971431) (lf 131403384971431)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (lf 3277077)) (node (node (lf 1140973581) (lf 1080943082923048976) (lf 1140973581) (lf 1140973581)) (node (lf 1116998272919339160) (lf 105561438552128) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 132506789388457) (lf 7969903241739952013320) (lf 132506789388457) (lf 132506789388457)) (lf 3211591)) (node (node (lf 119307280507017) (lf 11543461916) (lf 119307280507017) (lf 119307280507017)) (node (lf 127008023109831) (lf 12818087948) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419347177) (lf 936839987327189028) (lf 141303419347177) (lf 141303419347177)) (lf 3416479)) (node (node (lf 10773348921001831055364) (lf 1080956277062631464) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564352197) (lf 1004396186532397094) (lf 14564352197) (lf 14564352197)) (node (lf 2056315) (lf 7969876238833885413418) (lf 2056315) (lf 2056315)) (lf 107214598930486))) (node (node (node (lf 84122371432583) (lf 864770297587531792) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583834129) (lf 1080959575597514798) (lf 7583834129) (lf 7583834129)) (node (lf 1990819) (lf 1099000918181838922) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 3422724115) (lf 819749700382408728) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 16643981408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906726091) (lf 114354578292748) (lf 15906726091) (lf 15906726091)) (lf 3277145)) (node (node (lf 102264984453258) (lf 1080966172666970140) (lf 102264984453258) (lf 102264984453258)) (node (lf 1712331) (lf 118760074313740) (lf 1712331) (lf 1712331)) (node (lf 8255332403) (lf 909830483788398628) (lf 8255332403) (lf 8255332403)) (lf 927831143100301328)) (node (node (lf 127005875364007) (lf 963870387358842934) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613973) (lf 1044940128051331110) (lf 1613973) (lf 1613973)) (node (lf 2105595) (lf 8560262131081817030716) (lf 2105595) (lf 2105595)) (lf 11677491246))))) (node (node (node (node (node (lf 286725) (lf 1116999921649516590) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 864793394579767354) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48934106587207) (lf 1099000915765919782) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 7969885260326791331908) (lf 2056439) (lf 2056439))) (node (node (lf 684626317392527492) (lf 92368640737296) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1369155863667081232) (lf 1116988373421981742) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 7047258181) (lf 1044949475577888848) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 10403094675) (lf 963864888458526744) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 9150548944137946316878) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 1044926379994693644) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 10478020867438799962124) (lf 1116998268757737500) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1712325) (lf 105013292859412) (lf 1712325) (lf 1712325)) (node (lf 16443662515) (lf 1098981670956531748) (lf 16443662515) (lf 16443662515)) (lf 107212584484888))) (node (node (node (lf 1204363) (lf 12885426211) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 1409120) (lf 128104447402121) (lf 128104447402121)) (node (lf 66526426882073) (lf 936853737799548978) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658034785) (lf 8707908145663846449220) (lf 8658034785) (lf 8658034785))) (node (node (lf 13624500363) (lf 95667175669776) (lf 13624500363) (lf 13624500363)) (node (lf 1548437) (lf 864793389076840506) (lf 1548437) (lf 1548437)) (node (lf 7449944167) (lf 666607512983797768) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 10268876947) (lf 837753099614896152) (lf 10268876947) (lf 10268876947)) (node (lf 11806492703664705601568) (lf 105012487356424) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1957999) (lf 909808493555646484) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 1826959) (lf 1080958479844114472) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125265038) (lf 1099000914557960212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147479) (lf 1044946171204288548) (lf 8121147479) (lf 8121147479)) (lf 1116982327987077144))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 131952939073648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778319) (lf 945863686705791044) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8707908156658962727000) (lf 3326211) (lf 3326211))) (node (node (lf 9731956875) (lf 9150449830861283524624) (lf 9731956875) (lf 9731956875)) (node (lf 12953510057) (lf 12885688384) (lf 12953510057) (lf 12953510057)) (node (lf 66528037642343) (lf 7674593206973476683784) (lf 66528037642343) (lf 66528037642343)) (lf 3473729)) (node (node (lf 14429642899) (lf 9150666008041444212760) (lf 14429642899) (lf 14429642899)) (node (lf 1459221259480481796) (lf 936853734980976648) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 7453367392674450538516) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 105563922038928) (lf 864783493874843688) (lf 105563922038928) (lf 105563922038928)) (node (lf 63228026216531) (lf 118760074313764) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515480) (lf 8560136018197622521894) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 11274616867))) (node (node (node (lf 11208417415) (lf 1117024657037197347) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 9150449847353957941294) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990885) (lf 1044943978019749958) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 5435957257) (lf 1080943083728535568) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124558541550665754) (lf 13825163342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117024664621465768) (lf 8707836055084459556872) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359055)) (node (node (lf 10805780617) (lf 837765192095219740) (lf 10805780617) (lf 10805780617)) (node (lf 1035945575395639430) (lf 105015306240012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153054011731837160) (lf 1098969576328445988) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539327)) (node (node (lf 30239724199943) (lf 864786797510000686) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728661) (lf 882810541465698342) (lf 1728661) (lf 1728661)) (node (lf 16846250171) (lf 7969876243231931924530) (lf 16846250171) (lf 16846250171)) (lf 117660831809622)))) (node (node (node (node (lf 155659) (lf 13087719478) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 1116994973712973882) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215052822) (lf 891817740988891178) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023647) (lf 7748542345840383574084) (lf 2023647) (lf 2023647))) (node (node (lf 756688309946753156) (lf 819749699845537808) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11289920815357025861650) (lf 864791190456238134) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7315693605) (lf 1099000918584492112) (lf 7315693605) (lf 7315693605)) (lf 3375401)) (node (node (lf 12013756563) (lf 1116987275789402136) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 1117024657037197408) (lf 12953559213) (lf 12953559213)) (node (lf 1639371844329750628) (lf 972885277557686284) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408225)) (node (node (lf 1319067) (lf 16643981340) (lf 1319067) (lf 1319067)) (node (lf 129756332376260) (lf 1004396185324437524) (lf 129756332376260) (lf 129756332376260)) (node (lf 16846315699) (lf 945863679390810148) (lf 16846315699) (lf 16846315699)) (lf 783709902542848024))) (node (node (node (lf 1089541) (lf 105564055797824) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 113261241172046) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564384921) (lf 1044957721042681906) (lf 14564384921) (lf 14564384921)) (node (lf 8657838145) (lf 7969930297422576746566) (lf 8657838145) (lf 8657838145))) (node (node (lf 1206980094371930122) (lf 783705508321542160) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1499191) (lf 864793391358541882) (lf 1499191) (lf 1499191)) (node (lf 6912794663) (lf 6936642379230459625480) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 10268876933) (lf 8855301930079440338968) (lf 10268876933) (lf 10268876933)) (node (lf 565315) (lf 122604673597448) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 1062930883167944724) (lf 7449927727) (lf 7449927727)) (lf 3244397)) (node (node (lf 2214830097) (lf 7084333443002902364200) (lf 2214830097) (lf 2214830097)) (node (lf 53331750412305) (lf 122606955348004) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130803) (lf 1044949469739221028) (lf 16712130803) (lf 16712130803)) (lf 13087637532))) (node (node (node (lf 2617319431) (lf 113260637192270) (lf 2617319431) (lf 2617319431)) (node (lf 15839109290) (lf 819750796135940142) (lf 15839109290) (lf 15839109290)) (node (lf 12987084341976450596896) (lf 1044942878508122180) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3293449)) (node (node (lf 11745222795) (lf 9664413712) (lf 11745222795) (lf 11745222795)) (node (lf 1581209) (lf 927847082797678656) (lf 1581209) (lf 1581209)) (node (lf 13282196226605860044900) (lf 7969840191345168711688) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178821)) (node (node (lf 1253401) (lf 92365419511836) (lf 1253401) (lf 1253401)) (node (lf 15369543813) (lf 1044940126038065160) (lf 15369543813) (lf 15369543813)) (node (lf 8657969261) (lf 7969930269934786052116) (lf 8657969261) (lf 8657969261)) (lf 3449251)) (node (node (lf 417827) (lf 117659019165736) (lf 417827) (lf 417827)) (node (lf 12470512453668770955282) (lf 129749620351012) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641238745) (lf 8560172046994641551398) (lf 136905641238745) (lf 136905641238745)) (lf 107213658734632))) (node (node (node (lf 1122313) (lf 6420151563962208682000) (lf 1122313) (lf 1122313)) (node (lf 7583686697) (lf 11677728814) (lf 7583686697) (lf 7583686697)) (node (lf 1990887) (lf 1099000917913403462) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 936836693155233928) (lf 10200776728) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001394393259) (lf 13825441870) (lf 138001394393259) (lf 138001394393259)) (node (lf 8255283307) (lf 882786895388639244) (lf 8255283307) (lf 8255283307)) (lf 3293521)) (node (node (lf 1946378259) (lf 95663954444316) (lf 1946378259) (lf 1946378259)) (node (lf 12175256455500754599946) (lf 108864469516300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153054011597586640) (lf 1062942977795899428) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 94567664214032)) (node (node (lf 88859811084653856798556166) (lf 1080959579624177710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1777861) (lf 1004413778718703654) (lf 1777861) (lf 1777861)) (node (lf 70926889558125) (lf 7969876248729490063420) (lf 70926889558125) (lf 70926889558125)) (lf 136350985904248)))) (node (node (node (node (lf 1138821) (lf 107214598307894) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 963875884916981824) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798002144061571270) (lf 1044940128319766570) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1827007) (lf 7748569367438147846212) (lf 1827007) (lf 1827007))) (node (node (lf 2885787659) (lf 927836090902626320) (lf 2885787659) (lf 2885787659)) (node (lf 12550824083) (lf 117659958689846) (lf 12550824083) (lf 12550824083)) (node (lf 15906709733) (lf 1099000918718709842) (lf 15906709733) (lf 15906709733)) (lf 3506473)) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 122605479125012) (lf 516155) (lf 516155)) (node (lf 16175177963) (lf 972891874627551244) (lf 16175177963) (lf 16175177963)) (lf 3514795)) (node (node (lf 1826977) (lf 131949717749788) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929465358) (lf 1004411578487455764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867123) (lf 1098986069003108388) (lf 68727597867123) (lf 68727597867123)) (lf 864774695835664408))) (node (node (node (lf 4630585349) (lf 13825064995) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431499) (lf 117659287683158) (lf 102815948431499) (lf 102815948431499)) (node (lf 67626072629275) (lf 882810542942093372) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303889133760) (lf 8560226109981379395658) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1140973575) (lf 8855256889685120040976) (lf 1140973575) (lf 1140973575)) (node (lf 12282388631) (lf 102261024571450) (lf 12282388631) (lf 12282388631)) (node (lf 15638257831) (lf 846751500763168776) (lf 15638257831) (lf 15638257831)) (lf 3359035)) (node (node (lf 1677910035) (lf 117657945423896) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 860285394489851912) (lf 1614019) (lf 1614019)) (node (lf 16175194319) (lf 6936741465019331723284) (lf 16175194319) (lf 16175194319)) (lf 3441009)) (node (node (lf 4362346521) (lf 7084369471799921393704) (lf 4362346521) (lf 4362346521)) (node (lf 1513271052884099088) (lf 122608700391460) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880247) (lf 1062968266563715108) (lf 16577880247) (lf 16577880247)) (lf 136352529055772))) (node (node (node (lf 4764917767) (lf 113262784905294) (lf 4764917767) (lf 4764917767)) (node (lf 3154468903) (lf 7084387489496965791790) (lf 3154468903) (lf 3154468903)) (node (lf 942181) (lf 1098986074036666436) (lf 942181) (lf 942181)) (lf 3326221)) (node (node (lf 13892968591) (lf 9664692240) (lf 13892968591) (lf 13892968591)) (node (lf 2039961) (lf 1080969471202115648) (lf 2039961) (lf 2039961)) (node (lf 136905372803303) (lf 7969876220142187741192) (lf 136905372803303) (lf 136905372803303)) (lf 3293509)) (node (node (lf 10330573015638421454868) (lf 105564659515420) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12027736550504854511682) (lf 1099000913752653832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 111225898279995991999184976) (lf 882796790993436708) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3219847)) (node (node (lf 1315073083908046852) (lf 11275305000) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 133605092909203) (lf 134153237332004) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018073) (lf 8707836071577133973542) (lf 17249018073) (lf 17249018073)) (lf 95669055676462))) (node (node (node (lf 79790579942186610048679940) (lf 8855121781696298680336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362412049) (lf 927837187193028654) (lf 4362412049) (lf 4362412049)) (node (lf 1925315) (lf 1004421477716131914) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 114359947894920) (lf 756688306724732952) (lf 114359947894920) (lf 114359947894920)) (node (lf 9224227824150620029098) (lf 786522) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 103358119837708) (lf 7181262891) (lf 7181262891)) (lf 3424599)) (node (node (lf 6107389979) (lf 1080963973643681820) (lf 6107389979) (lf 6107389979)) (node (lf 13893197963) (lf 114362027737100) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 1044932977064558628) (lf 7852679219) (lf 7852679219)) (lf 864780748316999696)) (node (node (lf 96218610196615) (lf 864791195556511798) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564237461) (lf 1004418176765280294) (lf 14564237461) (lf 14564237461)) (node (lf 14020102025499227553852) (lf 8560226102284798001212) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 864786790463569966)))) (node (node (node (node (lf 1138823) (lf 927848738104918074) (lf 1138823) (lf 1138823)) (node (lf 7046766601) (lf 105564660006976) (lf 7046766601) (lf 7046766601)) (node (lf 9076798001593970114710) (lf 891817741525762098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 9002947964452679057476) (lf 8658067569) (lf 8658067569))) (node (node (lf 5033517067) (lf 94567664680976) (lf 5033517067) (lf 5033517067)) (node (lf 1548467) (lf 1080963973644025910) (lf 1548467) (lf 1548467)) (node (lf 15906676933) (lf 1062977068226936936) (lf 15906676933) (lf 15906676933)) (lf 3211569)) (node (node (lf 1243008891927830546) (lf 9150368770466037219352) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1564859) (lf 107764958093380) (lf 1564859) (lf 1564859)) (node (lf 132507057823917) (lf 1098997064119549964) (lf 132507057823917) (lf 132507057823917)) (lf 3342691)) (node (node (lf 1237135) (lf 864785697729937448) (lf 1237135) (lf 1237135)) (node (lf 131405532717255) (lf 1004421474092253204) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007283) (lf 1062958370958917668) (lf 2007283) (lf 2007283)) (lf 963859940656201752))) (node (node (node (lf 2483200005) (lf 1597536) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 131952938975328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1826911) (lf 909834889686761540) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 8707836094666878156880) (lf 3252619) (lf 3252619))) (node (node (lf 5301723147) (lf 105562780467216) (lf 5301723147) (lf 5301723147)) (node (lf 1581239) (lf 1080966173472718906) (lf 1581239) (lf 1581239)) (node (lf 16577781927) (lf 972852292208590856) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 5838921751) (lf 136349643374616) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 891817738707189768) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 7674692292762348781588) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 6510092321) (lf 7084387486198430908456) (lf 6510092321) (lf 6510092321)) (node (lf 132505178595473) (lf 122609103093796) (lf 132505178595473) (lf 132505178595473)) (node (lf 2039929) (lf 1099008059235991588) (lf 2039929) (lf 2039929)) (lf 783718705078321192))) (node (node (node (lf 11208302727) (lf 136352529055834) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 837765196524503086) (lf 131403384938639) (lf 131403384938639)) (node (lf 876611) (lf 936857586962661446) (lf 876611) (lf 876611)) (lf 3293461)) (node (node (lf 1140973577) (lf 1080943082923098128) (lf 1140973577) (lf 1140973577)) (node (lf 1531963) (lf 9150666030031676768320) (lf 1531963) (lf 1531963)) (node (lf 136905372803241) (lf 7969930263337716285448) (lf 136905372803241) (lf 136905372803241)) (lf 3293511)) (node (node (lf 14563877015) (lf 11543511068) (lf 14563877015) (lf 14563877015)) (node (lf 118211393151111) (lf 14965571596) (lf 118211393151111) (lf 118211393151111)) (node (lf 132507057856721) (lf 945847186716147748) (lf 132507057856721) (lf 132507057856721)) (lf 3359103)) (node (node (lf 1315106069256880132) (lf 1116985074618466344) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16443449555) (lf 860285396503117862) (lf 16443449555) (lf 16443449555)) (node (lf 8389615707) (lf 7969930282029413957674) (lf 8389615707) (lf 8389615707)) (lf 105564660326464))) (node (node (node (lf 92918464454791) (lf 9663905808) (lf 92918464454791) (lf 92918464454791)) (node (lf 1369129474180055056) (lf 1116988373153349678) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 8929278100447367282850) (lf 1004418179583852624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 5570207763) (lf 837764098891923480) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 1015904) (lf 1548349) (lf 1548349)) (node (lf 15906726059) (lf 118753161674764) (lf 15906726059) (lf 15906726059)) (lf 3293529)) (node (node (lf 15944730714125) (lf 12885426204) (lf 15944730714125) (lf 15944730714125)) (node (lf 15906513099) (lf 122610042732556) (lf 15906513099) (lf 15906513099)) (node (lf 7718199347) (lf 936852081955274788) (lf 7718199347) (lf 7718199347)) (lf 963877532305375248)) (node (node (lf 127005338427527) (lf 100067101638710) (lf 127005338427527) (lf 127005338427527)) (node (lf 2007189) (lf 1044957720237375526) (lf 2007189) (lf 2007189)) (node (lf 2105591) (lf 8707836083671761879100) (lf 2105591) (lf 2105591)) (lf 13087653934))))))
set_option maxRecDepth 524288 in
private def p24967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c33646eb8e2e1baa35fc7170e0d199e38b866680271afc00946a58d7e1a92341c6bf0d05195e35f86568ca31afc32846ad8d7e1ab2322c70b0c891bfe38586fe8ddf1c2c37746558e16195239cc73b0e711ba639d86e88d2b1cec34a46f78e9e1bda3a2c75d0eb51c0e3ae87028d731d7435c471b8ec21c6a323c7610c8d1c063b087008deb1d8437a46e78ec21b9a35bc7610d6d1abe3b086ae8e6b1cd43a246fd8e6a1bf2350c7490d41194e3a486528ddb1d5c376469f8eae1a7a230c75508c118e63aa86388de31d5437845fb8ece17ea38fc7650bf51c763b185fa8e371d7c2fd44618e36118233bc71f08c119d638e8460831b19d40c646738cee0632337c6730319191e337818c8027191c00946458c8a004a320c641002518e631c801285cf0c5c17342e9862e0ba221dc44308751036222840c881f11142074395888e0e521ccc44707310dbe199836e86e70ccc1b943cf866a0f3a226c44108993c3e0df8f0e9dfb074477e4ee188923b82780c1d31e013ae62608eb89daf06f476b4f2d838a3b6275fc5911d7d0d2619783489e57123c0ef4e9180c23a42753c3311d4d15be191856e84c70c8c1314269864609a21d4c44b075108fe0e9823e8487074c121424183a609021bcc33b06f10e8e22583a28743112c1d043a788960e9a15ec32105790bf618f82fc85ef0c7c17b42f5863e0bd2103c1d1040d080e0e8820284130744104424583a609121ecc33d07b108060e8820086cf0ce41b3441f8892107a20ec4490839106e224841a853b075414e424783a6091a1b2c33906c90d8619c836086c70ce41b144178892105a20cc44908310da619c83689de7074c7794e73889239ca28ac1d10a293ca629c856c9e4f03d403182049e4b055c791c7110ccb1d3c33242658402081c25d82648ce319c40c64f2180820d1a78fcedd068d1a4e3a786929e3b1acc37cc7170df11ac63a786b09e3714e42b34f19838203d278bc59b068e1b5c3a34f1581fa3c0a1b4c06b09820da2789c0d3019e00b21a3c32f068d3c46238802504093c3e220862f08993c3619180cb0add3c2e24b84e488a311042284f09896e139229ac5350a6611fa783c7110e9b1d3c3a64f05888206cc2264f03865e01040908edd068d3c0619d850908fd0be618f82f89dff3bec77ec05f040d3bee25f84bb0c313be611882f6851b073c1464a6784ea299a327c70b0c9d058e022816301153bde19c84b506c93bd60e884b704050bee18f82fa9de71424053824484cf0c8c1334ef1890e1352777c883110a09cc4454eed84c63bae2a0853d08fd3ba6203842a9dcf109c2128afc9dcb121c1a34ee394e62b2c13888d49dc3050c20d4345807a0d1236bc70b0dad3b7e07f803f1cea39b4090465f8e16197a76ec6d90cc31afc3304edb88da11bc2f44e518982394276cc0cb01e5188e31183269daf110431583b3089d3b560e2832a9da70cbc1a2c48d06893b4604b872e8a27122c2894ecf891e13cc0e6809703be08bc766c6e50cf13b2e2bb80fd02420a34764c0f70cb13b1e19c844b08920da2762c5cb0baa1862353c09f045d03de3aa86a681e303dc0c980f09d8709bc13c88a49d833b04249848f1c553b066ca848b1b2d39167608e1d09223912760c48b091a387a75fc11307b10ac618c82b09d7b192c3684ebb806e0d1275cc2b51ca13ade387866b8eba19aa75ac4290ad108160e882049ca307447284eb3838a03da21ec17508790e9622580d707493ac636487158e2e1c52757c31f0bce14cc30c4ead81963aae0e280ec9d5303f409141dd89120772753c4af00b20d6a752c20f1d47076c750c0791d3f19ec325c7570c953a7629c856a9d3709d42694e999d0e19f274bc6f50ec2198a74ac21d03b51cbe01880e3015918fe31f872f0a1d3a4e31d86ce9d2311a423183649cfb39f433e41df839200ec0ef4e8f8a963a36278850e9d1707240ef465d89e6143a321c6d50c8619740914e898da63a1e3a4872e9d0b08544d04e838a9a134a740c21b03b539fe32187450b391b8e37187550d9d39f631f872f1cf715342874349892201041a44e798aba156430c4e7781fe048a73ac49303bd39ce2de814d083539c60d9818d089a19bc3b0870c9cdf048c736c67f1cd71cd432e4e69831a1c0c3ae86709ccf04f42d381590b92399633387170ea1398e1dd874b8a6e15aa2b7c53904cd15a618c813b0b520acc047c5c90d5e1d843a5408d811e00540464515896e089415c8067040d144628a84550a21041e2b486010add041608381050351127e24d849f1b750e962a183a49cc30c8c1324e5f8896150c1d446a98012000c3544e5788960e9236fc70b0dbd1a6672b86988db71d54371463b8c761b6a372c7550d311b7636e86e49cbb001c00184f3045d144e2f985129cb7050c0d44e5980120004391c4ab06b118f631e87228d57190c35546dd8c7a1b72354c4f106e11a1e34387570d51395e3aa872a9cab126424d8d9684c30c8c130469b8d0e1d5c34d46858eaa1a120a4c147029600b20a2c149028a00b2195c31d0655394e2b584970ad9394603582068eb31adc3b087589c9f01fc041802c83b707240ed4e018aa215547004cad80c6019c0d448ad84e609f44564343865e0d0a653ce4f194e00c401a8cea994f393c656803b194d393e0198039007e32a2726c1bf064d) (q (ReplayFast.packedGroup 6 0x2f8c80e832106460c74155822902c2301480d82dd0aee17cc2df8a1f14d21664126826f0e86405c743850ca00f2ea418f8323200e13fc5b082470076024481186810caa4082811cba91d16124c1558c04a0432ea401d80ad01ca0e2c5f8501fa02a02b2803cbe304960c7c18e8a071eee401a80ecba9166200d45f18b1d063e0694189819506420c8c18e821903ae19f43508b6101da038444288b91162229414382e30a560b4c16a8871118e16a47b686250bf5406e6008be3063a406c6024f77863e0c8c7bb501b8be6272a80cc4831cf5405e18f832309d613c412380a717d94056329867ca02719ec31e867d1d0e12242a690129cdb048473681dca027143c22c84d0a02300fc807c1211cda076a806c4ab1de1402e2bf810307994026745859b0e6a19fa803c2e117b53c7678e840ea00b0c84191900380be0802761c3bf1d853fae2138feaa0030c5c2f0871a9fff1abc3604ffd9ffa3ffc57483b111a13ffe1d983ad11953ff64698aeb075e2bea2c7c1d303a2098a2c5c58f0b153fee2f085f69f5300b47898fa89ff33984133823503f211fa7fbc5ff0c1a159a1cbc1bd01760e5c2284e9f9d3e076a776c6211dd93fd606380c900593fce040807d00593fc60b985e105cd3fbe2dd82bc9fdb16b409f82b2941b0c145064feb827a169c2064fe9851216541564fe7892a0d1a274c173060a13a47bd4afd88a23db435ac6b50e310a5e14b82f895db2bf45768b009fcb10842148423082e24da75bceb7089918ce16686329fbf0ef41b24f6d827616a415946338c663cb47b683291fbe289a7f1c93b1fc33b9c5784fdf8716094a319cf2d1d5a3db416786329fbb24fc4e74fd1829a107a319c63300de0eac19482bf07163f427b9c1b91ee53f6e2ef8ef89fb306e40ac4fd184a63f427ebc93f15ea10a449b493f8846109449f4fd58b4e171a7e9c13b027a27f27e8ca2b120627e47e7c13b1f950436088810d03513f26023808a9edb07140658ead1f920cac184830f059e0afc7b6826700be3bf42368245002e022a7b6c0cb04ba3db47e6c017003e022a7e5c627037210a47b94fc99cc209842a082cd057e3bf27e3c22509c93f1631a8e629f8717f42f285e71ca611fa576c3ad15d93f062a180d7074d3bce09f8ef28d731ae43614fad89fe090a274cfad030d139e273846309d107ee09f85ad031a1acc158412f81a607ec1334129825204bc0164fbf809e07c27d9c5431f653ef628382448dd3056433386b2872f0e5c37487129f77053420e4fb9828610727dbc27b13513bb62268eed0be917ee35a85fa9df3188477c4fb59e26099a0c4c52703113ece06b82669de716b415843a5874a3bcc79a4fb18e1a113a7d7c13f0b5a3b2a7d6c66d0d753eae24383469f5308cc7304fa7898201ac1b34f7d86163df279ac0d71e693e960568fa38cae1b627d0c63d0da13e4e18f8f929f3f3bb42264f9d833203d27cdc0c701e53e66381870e9eff3d8c1a34f7d9efe08c4195818f03263df237ac6f50e1a1142320c6351da904e609c8137051a1aac3204f7982e60c147bc4f978cae1cca7cac5b50c313e4e2f282f90b17162c30c4f918c6a0caa7c7c4d51f1b18f433d4f8b8d923e2638a84509f0f18e433c8e8a9f0b06bc7c08f83860a14ba7c0c621089d3dfe11885fd0c020bec0cc8f569efb3d5c30482fa9ef705cc7bcc5e105d13dde27f82409cb7112472d4f758c6a15b2375c6eb0e3d3d1638e86f7081d062605a81891e893dce2288f719e460562396c63d0e593dbe03781e104553db613082670a7a09127b5c4951ed3010c7b3c3411ecb076c7b1c6830db13cee1938f3b02b13d8606283989ebf147c23f4e4d827e103a2d5c521020d14be2f08173062e18840d984410e1a1c3c35b866b0e8a0ba41738185030e17dc2fa8e4d012e13cc2bb80fd0a1e1cac37280f708c208bc14685ab0a5e1c6a7aec0851eb707040764f5981963d5e1188e609eab05dc2f182e89ea7091c1274f51845a093a7a7c193033e05b27a6c05f04093be677c844e9e9712dc1024f49827a05627a3c60d083919a633487089e8b0ba41168e609e87032c7304eb79d6e061a7a0c0cb1e6d3cfe758844e9e7b1264272473d8d961cf279dc6670d913ce606582311e6f14e47304f358a863982799c4b71df93cc624d84b509c93cbe2ef843a9dff113477cc5f71ddb1d143874ee58e361c3276fc05b00ba06a233ac6450ce93b2e0c6871e9d8714dc1d34ebb89223c5a754c5df08793a96310844c9ceb14e41314e718d7a1c62733c66502b139362fa848b0bed1d9e2208e7084cb0744132476586463bb23b1c1d11dfd1d860e78eca8ebf00d4752475d884e399a3adc0371dc91d5e1918ef88eab09ec7614623862a188a3a7c1c91dbd1d261978eba8d4f13dc353473b8c6a15aa21ec44308791c8e19887228e2f00fc73a41dd83920772385c0411d51075e0e481d6845f0734117444f8882113a1abc33106ad0d6e198835a85670c6415941f1839607c20f6c1cb03d907be0e581ee83d7072c0f541f3839607ca1b8c33306e10b9618b82e483b307240ec428f839e0a3a383c3151c990c9e18a83268d9b01041a14341865e0d021e6c33507990d6619883588873110c21c4397888e0e5a339c6cd0ce51b2e36686ca8d7b1b3435e46b58d9a1ad2334c6cd0cd1063638b818c8cdb) (ReplayFast.packedGroup 6 0x9c453c43138162408c30a903b0c0a036c1c4856d034a065407983831702100436e848901622d8418f832311b6087407081db0d02195481080ad0626024481543139702100436e848901622d845b28c0f166a3044028821d01c63a8a06dcb8108021b7424481c901622d841898bb900de08740ed86790d0219ec31d864f0dae18f45968b1f18762dac5a18331095601ec818835b00f213540da813d0c72036c08081030ce61bec7f54bb997022ec620086dd09123a2c5c084010dba122434086d7068e02c48118b3a970f15542694b81880200d401d8b8101612d3e200803b00862dac05886dd080200d480e803b00022d841c4838316de2ddc5a78b72964f100401a803b164d2e068118b26969f0e4c1ac46dd8162408c36e4723806a1c8a36ed03b169e2e0436e8c9f170e11545d84b87a0762e0436e8c9f08022d3c01a8b8709d62ee460b84f718f20e0c6278e8b1ec62cb25dcc401006a0c7c191824701220864070901f03b52ec681d80b116c2319c028845320520e241c18c8718f20e4c04c904306b12e1e81d86dd193e2e042008b4f006a3a2c81d80b116c2319c33c86810db61b5c5968c4f07120e0c6438c79072602641b84b2d880200d41a346dda0762e042008b4f006a123c36e8c7901322cb434086550dae1cbc6438387068e313a596cf2b08011b7681d84011702123c5a780352036305c36e87238432076a36ec0970d02195407080ac880340ec5e58bb9080213cc2789034880302c436e83210646017c104846f0e462d7401c8b8702122ec401e8bb5177201bc80e84830012001c80c872b08c215dc2008bd68dbb1c8c596803116b91aa61c986a90dba39625dcc72317a202c45b08bb920762f2c30a81a50c0a06545ae803d205e2ed25d6c0b116c22cfc60780e1203602b404c8c5a8e5b12ac2694723a07a40ec30a860506460c745e58b5d17a2120c3918bad09e6093c2b3854d13de286c2878271208a1cc2391d03b17961534391820b20762f2c0588b611772406c5de84f1090612ac269872d0a1d411632a902096872cec0288c3a91b7069430a83a7167e2d1c5a1855501ca0e4c46d503da07a40ec0588b610c2a0694302819517962ee45da8b5d205f0e241c183a717822ef41c98eef8ada03cc2aa80e511b51c8e81e903b01622d8418f832106460804101804b003e11b41238bcb17722eb45da8b5d012e3bbc1c4838317822ef41c984f70e453bbe058903b200a2cb45e58615034a18140ca902f01da159c77747238e46410e36e83709ddf0c8c18e821f1ddd40f605890232079410613a827d14c1245613a827d122940fe4e28271136140f619f903b01622d848148bcb17722cb4028821f0e921b64328902f00f140ee05883210646089477a503981fe048281bc31f064640b281acbad20362ef2819c5cf09c140c604b80991816406c61f502f81c22d7275ec037068e3af403c502d84a6092c815c4ff048d20d618f83210646090441a823ea05340a42448487176940a662784951795409e4cc8271133d042618f832102120a7203dc05100f540960708078a047088c8025021812e02b280ecb6106420c8c25284ab0412017c59f501b863e0c8c803c509014e091a7c7c03503b93e267c684d29cdb13cc2304c0589ee0dc2600cf890d652ff6104846f05392fe62148b0897eb03fc2ba83cc97b712145ed4bf189122fb67c781dc97cf111c062818c97c7168c2ed4bdf81fa39b25edc57701792ea632286809717185430283ab0ada06941d38b8116de2dcc1c9855511b52d861908323166313040358208906b11b400f82088e87039405640b181622fc45d4883517ce0e341c08c0117da2d84247874300763cac04c8b1d8cf21a0433e86db0caa3a1c1b880ad0762143a41acba90a1b1254021850c816302c45d4838707160df45f38c0116c22fb424a80430e863cac04c86810cfa195474380ad04fa143a2ccc54b0a1d03060308366816302c42cc80c0816330042cc80b117cd02f62e2859a81631d0c5d480bd17fa1224058803f1d1619f474383870a1e152c5f84599975202f45fe8489016200fc286cf7f1d1502c605e8bfd17160aac60280b10b8a0fcc5fc40b1975202f45fe84890a1a082c0ec867f0e6a1a0432a8b8b05aa0aac602900705422f7c1538be3063e0c8c18e8aad0b320b8418285f317b6300427f80b08a1b2e2c1558c05200e0a845ef82a717c62ea405e8bfd09120c7c191831d0a1a20d40ec901b137e1a0433f82e10caa1cd45ed859909fe0c14058c24716c2024401d80b0906b02f45fe821b175114361558c0506420c742df85c505ba05945fc40bd975202f42478c01092a03061c68be6817b2ea4286803f1d161a045988c05203a197c5d4803f17ea048c09081ad03922c7418f831306420c8c18e85a315c620d45578a9514d23db40b9813b0d66063406080bd0c8940765988c051752143401f8e8b0d02197c5fa831f063a048c1548be3060a2a8a598d0071752143401f8e8b0cfe1cd4340865f16621672803c577200e2f7a598c50d17ea0c8418e8b3115152fd607f80fd17ea40745ef4b31975200fc2628321063a166c09085bf0c3a053c16e856904520554598501d863e0c8480bc1130b220a72803c31f064215c42ba829d02262fd2286cb8b054e14341508bde8e8713cc80b8bda8a1b2ea48038c01091e))) (q (q (ReplayFast.packedGroup 6 0x31c21e3c0c3001e000c53c8ca0818719d40d1819701862e841e48c9317060fc464c83c702d92e0e65086d90cc231ac62880c3174201041e48c9f08050f266358c510082328436c866108920cf475f8b83185d0f1e6188c26818731e463d894309e231ac6288ca10d9e1b6c1b9848d0666309c1f383f3192632641e483c7080e030c6348007006e11845a884a500c23b1a650c94318d631442468340991703e47814c6b87de0ff41f18c930cea309c0d18197193205b4618c40718d22ffe224844b17612e0e07e812092872e0c650894319160ffc5d0803907ca30c464949439942250c09886748187112c2248c27080e31a41b48bff039631e463d83330185250e6518449174200e4635833d1d7e0f8c6178c5101fa250a635cca3174200e464980ff071a31aa64fc3db2072324a645c38d18a131e663c8c9319160f9c5d04c8b993e322c1978b830072112419d8c7919263afc61780fd14f20d1263ccb830cea31e40988ba09cdf112c72cc0a70a120de264fc3851941322e1c08c5098f3309c6458ca307e231e2645c03901fe322a63ccc791931322e1c08c6b9286314233ac67519320fcc1f783db07e22e846288c93194603fc020894394f20d2233ac421184e11242258c6b066e0ff41fd83e3071a0e045d08ca31286324c5c18ca118f6322c19a83c9080e00e404c84f1091631a41b4836106c62ffc252804b039619d2645c449078e15dc6498ebf185d31ae6288c6b0ea7328c24883410db21a0c3a98bcc98d731ac62840c38c72012c1b140bf817e030c31c49458e9a17224a1c943184e180c3078c990bb6251263cc40718f1321e2248bfc98f331a4224844b06c20d8c236801f06f131c6224844b1932101c1b08c68928b108c4a24c6b87fe0f945d08c93008230c607f86cd14f329e436c4c27984e184c3018c3118cf0e2c2b34c319862309a62fc3c10ad930c630986030ad9309e613844915e60b3c6184c5b9da63e8c59b4c3188920b4c6188279139d30c62248ac2984f112449b4c23826205b260fc5bf089210a47f04c1780be022a607cb7b16d22ff619e8ebe97af0abc1464bb996e20da45b14bb180c20d8a2fcc6210bf12eb6278863f891a18fa2bec57d0bc20a3a5d1c0fd0aee0484764828e9717121c1e1854706822e067d084d2817b121405e4b7780b207ba5b9c4e309ca14dc7624b6f896e2b425b3c57b0afe0b9a58ecf2b013213c458e4b65879a0d6e006835a96c3060c73b4b5d830639bc7454b59848611b41024b539f1a076a5a7c255168f093c129830d048d2d0e0708b37813202b259ac4ad009e07ba593c099164d2cb6255805106b12c9e278837095a30ad41034a798cc20482052c0a5014e0bea36ec5bd1fa10bd611b817b05e91a1e182859c88af0a3407b867883db1b7433c81db08ae114c146868703d91b7634280f70db9026e04d8c0a91b712543a9c0431d151ca65f3871e8cef2d742868b6a83d302c40e5831f064607a40f386770c7213ac04882468dc3125402183468d971b2c3a9409b84ae02c2029c1cb0136014c00946dd83da116c14646698d0a07ba31fc34708033a2428741098cd2056206dc2d3010d02c620086dd09122b4406d8035021202c40ee86810dae2cb45b540b18212100406d803500de2b4436e848901622d840ee86810c9e1b5c5968b432049042656883870dc1036e05883210646036c31f8729021211bc104805f164d1ca6200803b007e2d6231fcad10dc20e1c5d840db95a2036c20086dd09121ca431f8f67183518fe39480db15a21b8420086dd09120e241bd81db1862308c33e854d09e218fa394c0db080200ec5b346e18e52100436e84890dc2322c0ec86790d0218ec36b8b4f071a0d1c62146e191b61ca420086dd09122cdc370803503b619e4340867b0c76193c31e8b3e8dc31ca420086dd091229e401f8b47169e2cd43704b4781b602c4190832318622d4c5d1805f021211bc1044a798dba1ca446d8b370802122453c81da966f100436e848901622d8463581d90cf21a0433d863b0caa18f45a78b37203a2e1a59bc0b116c22dbc071902091b7100436e848901622d8446d806f006a076c33c86810cf618ec32786550c7a2cdc59f8bad16dd2cfe255805109a601e41d88358966f100401a80b116c2317c028807901c22dda46dc0db01620c7c1908323166e2cfc5b28c27168e236c6084b3f966e036c0588b61063e0c841918c1f167e236c6074b3781b602c418f8321064611b423a82090042017c14e8b3696cb100436e848903b229e633d863d0df5236e123805f004e2ff2394c4010dba12240588b6115a2236c80d8a7916ca13cc3948c0e96cb1b742a5840109122d9253ccad111b6406c60884f314f1236e20086dd091202c45b088db18be316c2a584f116cb076458fce990a1d236e20086dd09122c7c394c8db0e522cd634181d8963f31c42788a798dba10042448e7d03b1036e5c084010dba12240588b6101b62b440ed8a790cfa3a1c80c84f309e2303c80d8c5a95a31b7410d840094f31b7425580db1702100424481db0cf618f474148db89560c4e2a584d281b70c4c0588b6118d6036c5c084010dba122410d81db0cf618f437d838719151bee2558b868627036c36e903b01622d8430a81a50c0a0654191831d07120e0c1d380f30ada0c4c5b78b7716e62e2c2aa839315a2) (ReplayFast.packedGroup 6 0xf7c37c8b97081e0f32590c2af056a308407e828c89932d7402084c90ac92c6e224844b16420da458d44c988a6116c2644b5d895612b41f48bf908a6116c26287430aca0fe40218b8309933c5c1a384c91ec90fa625584ad07d22e0c5ae8c31173e15925aec4c516ba0ff43a14b5d87c62d7425584ad07d22e0c2e2845308b6166c3a3865f172e159407f8bc296bb12ac25684a5177205545ae8b3317fe2fac111805f15a12ee625684ab098a0fa45c187430aca2e7c1fe8c30973f1714229845b173d2d7625584ad07d22e0c2e2845308b6166c39f80f7094a05545998bff17d6308457580fd17ad0fa625584ad08a6116c252844916ba2e5c19e8ebf07da0fa42c28c6918620f6402080f900420d1c7818ec70d9e05545f58b41184203dc5dc4bc3807e04825aec4ab095a114c22d84a505560a8c154856518d200fc07f8b5d0242196473580f70cfe076c10e8b3317fe2fac6108bb997ae2baa5aec03f02aa2ccc5ff8c3916ba2be25d2c00715f12e7e0218f16973330841b48be0972f11242258bf706d2318a5c8c4490b4610ca599c44908962d041b48b32971f11242258360962f08747c74af98892112c5dc4aeb84463bf24a1c211043a2cca2b2c449089615921adc63b06b5237615587428ebf122410d8b868e87001c5ad46a98912010c1a386d90d063a0222fcb9d17fa2e421c1c63b1d4d00260e684831cd9001e0038e6f0012117c1c187430d522eba3a1c03d176d1aa61bf8bc3070600445db8fab0db2195c2ccc0e52041117e22f8009000e00447378baf09e6120c1c08bb7007a0d1c3698e8706fa16645e1445f80122f52200c04f0ebd0c4e36c86572041002601d80110912001c22581df0d02195436b800909fa0dfc1c18379068e02443a18c44801300440ef867d1d0e12240038e6f00122e3c5d284f31cf5002600881df0d021b5c10d803b09120ff41ff83f3068e316462a8c4d0b8a404a003c313000e002400881c9091200ec0ef86810dae0ff41a38c4118aa13c41f383fd07fe2372004c01107fe0fcc1c6803b091200241a380318db21a0c0ef4009807612246188c59189a086c2e28bec800f0c4c200803d15d60044018803d07ce2f540038c7318922d2c5ff838718c61aa463f400787fa120c01e8009000e310461884f11cf61cac230857507fe3162200c31307ce0044200894308be32542ba83f3193a2be41fe8c5495f317142428f1688bf0e344a18bb7002212145df809907160d1c22f8bc28ea70e4c3a94943862610045ea894307fe31f24a1c94315d70e345db49438132004424383ff0716323c1a3845f81ca3e92200c313002210041fe83ff18fa2bac62c440180220c4c1fe83f30802120c22c845f09e2310463b854d068a1714433c9430da1100618983fd0022120c1f3886718e6310419a854d08020d12433c60f0b2a180c18983f30bb60ff4309850b0ace00441f3833315d6120c6248c31189a15d42e28e7b0a9a1cac433846095d715345d648dd866619e434086d7068e312462c8c310aea1182390c4ad009e085c0f746eb89fe09122b2c4ad09560dce5d5836917750c4e5cc831306e62e6c1c98b9b0022184c0d38603032e112c777437386e62e5401e8011090e0d1c3698e8707162e942788e7a879711240b5843286e70e1c00886130c06112c5cd8393071a2e942b2854b15d50c4e5cc8011172e0dcc3758b9506260e345d24313889611241b48b8d17fe2cac027821700620f8c5ce81cb01320ccc634848309e20f2c3908313070e2e6a1e5c63907961182375cb99007a004424383470db2195c5cb833f089611241b48b8d01321bac5d2838f015a2eb406c854707851bae368863d18d20e2c5cd8215170d0dce5cb8373172a2ffc59580110c26069c3018197070e0e345cd80ef174a1594071854b11b90dce00886eb0132121c01e83470d9e1b6c378837308ba2be45d383e5173a0f3c08182a317212be60088b9f0c06183c2ca85c50bb62be2375c44b08922e5c1b48b8d18d22c5c21f8bff165631445ca86eb07e22e9a628c38718a11bae242804f042e00c404c83470d9e1b6436886850db6194431e81f103de0dcc1b7807909aa134c2d480c50a5613d407185c30dd60e62634c449089612b42558b8d06d22e5a628c1a7032e2e6c6348b9717fe31445954c6988960e4c5734c5181de038c46746638cc605625b2c45d08b22d92618c449089612b42558c2f97d20da461e4c27842207725c5c0510956121c2258b8b01b23af25fcc44908962fec1b48c64979b01140b08ba18446305a5c1c4490896301c1b48c6e96a311240b28432960f13fc29241df8912077a4a1c63d099d0046008894318a1190e321834295e71d3438e4a7995e20eb4579401187f600424a1c50d17991d4e02c84af06b100463a98c5112860fbc64c860f0c06176c008838118f500465ff8c6900220f8c649840714f20e4c1c38c8894f311242258c1f160d250e5a8875318a200441f783fd193205545d047098372189c22687059e0e172233ac0550c710f262bb866109220cbc38580fd0b3a166c0d681750afa0a3c146843b060a04ec38287090d621af43398f6d00a63dea1e3c449084e2fe2061c5bf086500460088c9307ce0f245d0401198f231ec061801119421b3c4a18c6b18a212342788333184e0f1c5d083f307fe328c2ba8461094a)) (q (ReplayFast.packedGroup 6 0x182417b82f904ba028c1214ba586562e3c13d81c5174321e44488305113d2e7e10a8d5c973327a45cbc26f14512e3e4b08a0d148d2e2e2338463056a2b44010829c8a7700d429d4b838b1e3ea25b2ceeb1ff107ee22281fa96c718247e14b61891e3a3a5aec03d068d0e5e1d783968ec740143b14937926e1db205fc423017d2cfe01d81da964700fc0ed4b21890e3c8258dc03916c12be618d8be695eb189c75a43df8b7a0f7a578c3051fe12bae0d98f80868b0cbc1a246a7839a1a9a38bc1c90e2d1c1e3178706927f03347614939831e0664079493784da1eea46ec7df04d61eea3a4c4870e9121ae04b84f3045d218e248834690b716f47dd47a1896212cc30c479f83921e6631c875b8cf2075a158c5a905611bd630686090b2614d2280c50106f11946114808c8b8712e41b245c180ca06a22bdc57b01ce0394655457b99be038468b456584fa284a2a4c4ad03dd14ee1078e9f00ed132622580cd03510f7e7e8814d07be1072254c79f0f4211fa253c1b1037606dc435443f90b6109443144398a7611fa204c0bb076214a41cc43f5877a03341f6c1c501e50dce309860306db0f042b542a582ea0a920c2c1b303090a960d98186823b31f47378c18818715dc14640bf8c4e06e437a8fea80130fec262800911b901ee203900a80130a8c00480c3090e3c0c07c807b01fe03f4615407b889216141ec4009801201ec02f80c307e205442438041068e1b4431e8449017e16141ec8019023a053c60f808b0416403208ec48700820d1c36c8683023902fe06183f1090e01041a386d90d0602fc7408bc8823b2f240ef8b7e817f030c0a8848700820d1c368863d017e109c20382a5201902fe2248af1089210a42d18af480f70f9403d811707e2065c0d1816d02a2030c2438041068e1b4431e86d90ca21b3c378863b089204740aa8b4b080e03fc05f8af0823b18ec020848707e205445a6821f17162cfc64240bf83720d441b4843f0c1e3f940aa8425099e2d2c58a8357079a14a41d6862b0af215ec38d8fb080f7045c1f88197034605b40a880c3090e01041a386d90ca219843678449089624dc49c893512761e641b9807b01fe32442d1893e80f70d54198811d017e18e40d9817506da0fb45a6821f00f50fb621f8409080e2c8c734843886e711242c28c8b07b1030e1f88151034611240cb8c4d0186045c1b98b3d02da055449b840707ca31221b9c0c308920fb4624858507b22edc07c8019091200fc1b9800900be053c111808a87db030c07f8bb7007e12240a883f1189a101c22485a315ea307c1b9c21b201d0a9610d8bc48187131446e4009898a0fb42548c0302a20dcc5f483f5090e0d1c36780c317ee0a945fd83f1180e15d40048bef0db2198436d80f70c26069c1c58b6317e62d8404c839317ca0dc427584f717ba092425382670481129e25382df05d60a3c5f044a981862fdc0a8837317d20fd424383470d9e0a945fd83f1180e15d40048bef06620da4278846103922eaa004c15106620da4737838517ba00246014373854a0fbc5fd40c3854a2fec1ee8be9090e0fd41ee8be908920cf475f8be1094e0f7c603857701863c0a152c2a506e62fa21f6c00716c50a960a88369098a121c1fa83ed0e862eac0e482a507ce2fda152c331080e0d1c367863b0de22d9423085750afe301c1528be087db0fd4243833f02a2108408b83470d9e1b543788735094e0fb45fb8407079a15fc5f082a308050fb6224833d1d7e0f941f644a7889203fc07e8bf717fa2f821fac04317550fb65f08bdb180d0dce0a884210c06112430784c507f6176c1b98af507c6101c5fb43e983921c5c76686a686e7301c2e28bfa82a305441b940c3829e030c78b43738892112c1b94151894e2ccc01a84891d2a0fb45cb8151170615d419a84a7166600d410e848916360da421f84c50cf21a0433f867b0de2197c36b87350c7a1d6c26984d50b8615242e285c117f20fdc264874282a3131446e83f507da2e5c2538b33006a0874244856508420a8c1f48bdf03b6054433c80f70de212a22b2c4a7166608741fa803509122fe40aa900e87db129c5998035043a1124262833d1d7e0fa42b28b8307da0f7c3a18bdf02aa2fe22b2c449067a3afc1f48565094e2ccc10e8f8f0cfe1cd45ed8bf9006a15dc24484490b362f7c37cc5bf0d67053c21945c38892112c6174565898a2e92254c57f051a0f347f685ad1e390fd607f80fd07ea2e5c2c883e8894f2ffc5dd84a718c2131425480d915f2077c3408655000e00e459b837d18b912a65ff84a718c2112c1e18bff094e31843098603098a319a253cbff177615541b4848904363e240ec43f5889203e407f83d9172d0fa6224844b17310da625584ad094a13141f48bf906d230c45c78beb094e2ccc1fa83f70e85129e0b5804717410fd625584ad07ea2e0c1f48bf906d230c458d84a9094e114c22d843f0066159474a86790d0219fc378865f0e6a13241ee8b96899303fc1e68121079e166c2ce813d0b86177c7a243f586d230c425584ad07d20fd45fc436996ba12ac25683e90952114c22d8449089613245c186f906d22ffc59986b305462f8237ccb5d0082114c25584ad07d213245c183470d9e03dc254845b094a2fac5908aeb16661acc1518c208d6701041a386cf0de203dc5fc80fd1e060a340a882b30d66) (ReplayFast.packedGroup 6 0x9bc479469b8d3607ba4ccc88104ea266232dcba10aa2196a5d0cdbb0aaa36c25c7c16b02b610723b1c1bf0ca51cde36286b11fd91b7e2b288948cb715346d7464b802e2fb22abc9a10aa709ec44a449f9eda3ffc19341538aca240c0428894814b09cc4f84077814a0aa403b82cd05a20afc27386090c26180425181530ec6154c24f8e851ac9054e25181530aa715442a68c2e82a7127c5f58cc280ef029436f8c51041608a411282c105a6240c293848105fe0aa4153829f0aa61b7c24d8ba100ee15445098b8f145501de6ca8d2f1af2330c6b2804101fa013c39b8153147a048406c865b0c9601da0a9c15502a6155a39bc0e71d79155e39b862d0aad1cde50e89f70c4a1cda628c0a50dbe2e8427346df85fe0aa42a98dbb18a2128a346c68d0dbe3a9a628c551185f0e1c6d74ba185aa2fe22a9c5550aa628ac26689a114260b4c4818b8f8e7a289a2a9c54d0aaa154c26286090c26180430685db05aa0b1416b8ba117d6330c5c78763133e08546b24beb843e268239ec1b70e792e96436827b11e52e86479827912012e3e21081b7064e194c3628e67027627fa596cf2508a128f6480827d10d928367db889c940f281c13982791331281e4cf826f13cd1cf621486528aaf155c39e832689931324398c19f01d91c1606685448d333c3c75887068ca718bc7c587068a9f284c13989e885c32874057c27d1139029605280af05c112863828450815f182430080af0932360c250854f14360cac0c78961148e2e3c506454f89322e946c144a18d320b3434c820b015e194c24c85511b5e12846c98d01007a153c11187311ac6367402c84af0aa236bc50f827304fa0df40f78da70d1a251632a8b368d331a64057468984f621e2264c46508c618545c580ed0992032c2a246538d320b3434c820b0932360c2a88daf0942364c240854f04461cc46b18d9d00b212bc680868901b2194c5094689895e01644a288930ca709cc18381ef0006194c3444945895e016413a81ef140e1a322a7c4990aa236bc2508d930902330401b837d1a02369c070854e8d33126430089450656070c0c781c51a021a640468cc08d33360c30480e111022e8410982fb0d32358a4a2c4990aa236bc2508d9309022fac1be8d011b4e00f42a7cb370cae1b645ae40af9452180451e8b2d0aa2153c4a282db05b20cac16381ab038a30bc52489111486281421480af08a130be2f98dbd0452331468280e11129251651e8c2f0be628b2059c5a90b9102be38885a91289000e0598003015d30be5968dbd045233141128d67009e39541058481142609f475e4b2d8c0230bc52389a70be62cb450d832b03860714486889b00ea02346624c2f8c12180461785f318a20cac0e1818f038a02346828cc501c222045d0821305f61a646b34c518c0230bc509830704f2252251ecd83147a361a61cc0611ded28f624d8d7b147a08a451485511afe32dc01b8c3906fa33dc62d8d7c9873038467b4a3d8c0228f45238c2f93562f7413c8ed5143d28f624d86010bde17ac61789a7147a286c19581c3038a243444d8075011a32da518c3af146128f613b826b113627bc0658a3d075628fc38381bf1e7d28f61c780f306d606ac19389610d921afc21e8a3c98632fac4498279110130be5fc8c1985a2139a5fcca1304f226825f5c27b04fa267a5eec9ab04f6227a170c0a505c212646dd4af395e617225d2cb2d148d0b8617082cd14262e9451647378b52155c2e4874d0e6d2e966c28b81860e256239cc9f3060627922f8c0cb04c10b8630080a51b0a36fc1708a471702269c19581c3038a243444d8075011a330a170cd850c121804170832504f22f745fc82f905422faa170cdbb1b0a180429382e11aca284c19581c3038a17c41098651198517c64d589a5110217c476b83b30e271c4c39c855685c3182430086991ade284c195818f05f62e941704c0384e227ba5fcc99f13560c0c4ce4bed803e021a5c5c18f033203b2170cb8b133a0b846bc4beb9a063614697818312912f9e02085771d752f760c7832b17b92f960308364814b02945f0c55514512f5e07b828e977317842fd4b8f85460be21cec6850e4102961ce80a48a03150c2e1439d8a022e3c1ce854d148e0b345c0ca1b165b0c1c4b04749807a2e041a3439d841613142408d0306fa0e1c6d48d95013200f41ce8d65045612b43988d9f00b20d1c36786d90da21a1432b863d0a923a6c056439d88ca118c1118cc30e921b3c372863b177215141c8839d165a367a5dcc25504ba1a9c6b74b8f9b0a2b462a68a288e630e74748469988ca118c5eb45018d3214044d0821519e635942a68481148e17cc6b384a106fa355c6ad84f120321cc4503c6d716b9140628086998d32119430486130c022f8410f8a070a9a291c5c785f317720ad43b182a31989281e23284630c02330c02f8f4d15a209745dc8d791ade2e3c5d282e104f2281a5f0c46508c6269c2a68d0317c2330c0708881077a15147568bdc97c31194231805f1e9a2b4412e8bb91af235bc170899c8d33118c6c28cf70a9a269c10f8cb71e9a095412e8d6909e621ac34c901897bf03f40614bdd93562524183899e8a0336146aa854d042a269a17bc277143502966d8854d1afe11945238b8f0be636cc250838f0546182405282f70486150c2804bd784ba081400f82429773)))) (q (q (ReplayFast.packedGroup 6 0x11fa5fcc5ad027e182430686f70d623e02326c1b908523c5c75a87108bdb3c5c388874d0e1a10a422085a71f163f542e4871b0c9a12142f68e7e8aaf14e4514855717f134d669a820d1a593e3610c8db48aaf18cc2ab4dd583a607442f84c6b9baa31aa7c5c1b91e2e1c4437b86650852169c09e840f1f96055c1aa803300f13e260a4841c9bab086c6ea4f81881a3bcc1e282890b2537561068dd48aaf14e42ab4f6787a23b822abc55714513c9e7b389a49e3b227413889f09d973c7444c49d99f0227a2039c9d900e614e476680731d963c9c4d04f8184e22252793c4dd0a3a33124ecc2cf13b13b0e76189a4913f227c4a440f581ea26aa764c0a1048533161e08106943f27cc4d5826b143d27667648a2c937704f466242e58bc20b920b7c31b13b2277c223861d057e0c244a789bb02de270a777cf9f1ff53b260398f271d9228ac26d8eee9ef704ec15f8a029ecf27b41358a189997086c1068cca9ecb18847b94f63860e35ba7a2c3dd083d3cfe183895e9d933b2403984dd1e4e3bba764c0730a723b2479dc9a11d9b284c6e9c26b13d12e7e5cf8dd28bf7078c2f085fa9d93240c76480731e4e041c262861d0a72289c21489a1057e27a476689f893370afc4cd4f279d960f040394dd39b5e08346e94f259e9a3c9a0b7c0c5035a05ba5cfc21b173d358e10f82130432358a765c89500e614e476589e904e2284a4f5ca1504e227aa790c8fb04e2240278eca1904e227b2765c2cd1d953c5e214862708a13bbe28e81069db33b64777889304d62232777c8811db3409c13b826d13cd3b5e0a682bc9d9b078c2b44ecb93422254039853904da27a2764c51d00e53b1e75a81730cdd3b0e44c826d13d917e67cf85f89d7f21b413688fa9d2b26a444e826d13e1227e43c826d12a103d644f826d13e501ce03982cf01e901ce74a807312193ad609d86650e9a056410f80b29d633dbc7e74ba587660eb444b4889837206d4444407381ea0b345d28e95029e01cc24b8999011a150c1e18ffd19c2274a74ace950aae2e965d280f49d3f01841d14e9b934209bc4f44e97827618947e78fd90aaa199c3a880b29d2b0b3407a45fb863216b42fd8fec81eb03d45144a479d2e05624b0ca4712c23a46183869881eb03d45fc4e8f875a06e42d040f581ea289c742c3ad0a9e150c51040f585aa03d20a9c13b1ee503d651580f51426256451381b102a628b421483070ca503d607a8a2899c3338410f821b19793a0e09d82b099c336bc10c8ce081eb03d45fc4e698c5e3cfc3834c018c4e281a57ec5a7081d281e0dc8a068acb18ac22840f5945203d42b2827d1129159607a8565112503d651480f5071601ca12fca19120206e457e40f585aa39b403984970456097c07a81ab1e3207d40f08c0098070c1c5024afd920228644fb8a15143a18ac1d68afc9803284c513890313f239a4515862d140f3db42148c0093df300c50d471d8e3a281c50d826b13dd39b62a78a289cbb240447d8273121930c60a582088e2710a456545a18c561c4c22844c988a21c4438686b10dce0e6472e8a32869733942a68ce6859716941a540739452132461880731cda09cc31689e90a86288451383ad010a240c114806f0c0218347418a2b059627e409d8f73084216842ed4e83810a240c0378fcf058227e2736ce6d00e539f61d68fce899328a46188e7d075613240d581c514262564513862d145a0c1c5758eb1064d3a0613989ec9cfb03c46184e69944e0eb45108543019a27a407a82731cd139ee20284329cdb0b345094e69838a284a733c035162e01447504e5d9eda27ea72ac04303b519a6334867899ef285413e8896986301cc1668bec8e6713cc287872b0e661b943418e5d03b52dde2578b7697db1b7c514408f811e3fb25f5c9f704fa223a039c073174a268a5eecbed17d52e960e28cf7077a119423186330a8928360d883070c45268e5fc8a288e071c0c361471d940e269a344c03b03864082322c03b0006070e80a81da82e3176427340778bbe1c72039c07702e201cc106821b05ee0b3c16882bf121a29145008af5147d05c603982f704f6083410d82cf05a20afc5d28a0d111e2bd444c4073890201cc17b82cf05a20afc18489a71332150c29386891102268c5ee899d11e626a44cd81af088e02ec30f831702df05cc2f08c7080e726642a182f70c020cac0e189a712920b4415f81c91102268c3de8c31134a23cc0ec89a9133602ec315868108520c6409d8fcf0ece01cc038816f02e21912618c8810762268a344c689129126664cc89a7113609b44f742f79862269c17b889a8d1b0d9406982608a0332d4035850083df12bc02c868d03dd1c1676c87049b3b10cc1ed841e9b0b05e47274d7d8d0a15226b7c629198935a6033820699ef11942318f2d0e0b1c140794cc5836e3cea660c0590a910d2e1a584a287bf0f7c2194cb7859e023265ac06b0409328e65a82151981328665f82131ac1327e49e8c99960210a457d4c939b6a15346db449f8c5206dc24f46cb864e1b2c2e44c91859a139a645c04f1d793226034841506cd31ee2a68e1c98f3039467f4c718b5204ec7654c6b9b6a08546b04c698116316e02f805d0579314667e80e1197930be31381b90852114203bc07714512fb62148427146d2fae4878a41084a28e24ccc99904de09ec4464ba191f6) (q (ReplayFast.packedGroup 6 0x23fe7eb8fe291f704f409d8a96913f02fc7c4489780862eb2448c64f0d451f7649681ad130510de2c384368f5b074c12745458a8a1eb43ee488d8f7a2b2a3f8c759158d1fbe424883f084620ea3acc75915f51fae4c6827312d51fa62118a6c8fcf094417c82468fc3108c56147dd897608aa3edc5a715391f5e539827316011ef61398a728f73125c26547af92e209cc4ca47ad8c2a182430986010f42132c23285448f1709cc5294789891a3af21eac6090c1a11ec2c983d500591dbe5878adb04e629fa3acc27314dd1c8603283648dcf0b3c76c46df8a06090a355c0cb0e391a2e5f28b8e8cdf0f0478c418f831e3e7221bc437080517ee1e88432872f06441cb45ed8eb23fea2a7c1750ecd0566037815880ef0eb449a404d80ee0b5402645358fca1f8c23f404d809a3cec16880768a5f331c10c8d5c873312c4271429980460d9203bc07705320b4c1cc44c993b2284a1ccc04d1e750e5626280b2856306f41d7845085330b3c03b416f8432332203bc90300ee28aa07ac4290d3101de07a84c9009a01dc51f8f270a6e28bc50c81b70c52290c4f6895f060e0c9c36482c113fe04ec57c8175147501de1ca842901ea1324039816f145a10a431384410a4e0e6418a8e9112a61ebc3d6813b0b5214d403b828905320ac45dc895480ef1eb43d785350b3e149c171895b17f201dc4ae43998852189c0dc852f07310e5621480f5099201340b783950582287a1cac42900e60e54204ce9112b10e5621486270372182430687df0fc214d414a859f089a0b8c2c98711142e0f1437b8fea82df258450d40f582de243c4858627088201cc3c584c9121a1e2429a804d11f6180407a81c50656149c48882bf11fa0b341ca829f05c623cc47f85fb120d05be0b78a4902de0afc5018a41088201cc3f884c9148a1fbc29a804d13e2180407a81c50656149c31082cd072a0a7c17189a9141e17ec51c416f81ea13240268073081228fc15f89ff0a6e28bc22387eb0fd214d44f68601038a0cac2938a430c3a0b341ca829f05c605bc50585fb146d102630080f5038a0cac264804d00e611040dc862708520afc2048537059a0e5414f854f140a25944f98a351356284418c813b018a3b1a2a7c4290c4e06e4220804d00e6149c2f6844d0b521c443868eb50a9d17b629b895313c627ec4fa85ed063603140b982e31fa61d9a2f6c7dd0fb614d2204c4290c4e06e450082cd134e3ad41ccc71108990e5e0cf80f283df0f0407840f5809a03d41cb81ef1e4221b21cbcf1d143907be44a804d01ea3b2c214862703723b6410584c900e6149c4f7853713d602ec1d78f170e221c343738399072e07bc138852e83df06e478b87110852189c3ec87d713c614d4503840903dd14be35887df0fc227dc29a813b08120ac450b828905c50e5e02682c11db103d602680f5059a3a5207ac04d01ea0b3476142c787a2106a07ac04d058e0b3444f84290372189c220804d00e6266429b82bf072a03d4446888f1122225c297831b027605cc062866e81eb01cc0268999072a13241cb80f4872b18041848395031e0caa297c8811d6a223a1cbc4290c4e06e422687110a5e267418283968a5f09b475a89e2872f1ee44ce87bd0a5d0e56299860905f20bec0ea8299048600a429a42c78c4e1104264804d00e6243443688fb0f121e2c47485ed0a6e06f405c8535058e24141d7839707a23ec418d85270c1a1b9c7b0839506a2191c09a841e8c930afc44745ed9d7e23ca2c8cf23089915f60668557877a03ca264c557099115ce4f1827313ed155e02682cd1d35153e800899c8a7b13e429244f585220be2265c4b109c11326026854e887314fc21c44c7885e3d9a207c29905f101360268539145110263a68bf90b2a3f521cac1751211097e216825e85c7182430683d10b3e164a170c33d06721f9c36e87dc809b289c7c0804d0dbe032c2ab8f5d1205097e1e8814b8836105c0a58364809b155c16a804c817f0cf419c8416809b053c3158f810a8616441ca8bdd009a15541d68a15146627ec05987510e2a3c3a026c14f072a2f742c88fd31f0206e431584410aae082c29e85410a8601cc2938565165a1c4438686b1017e287451c8a031cfe0c5413e87630b5a3bcc2b8804d0e3603f41718bd70c9102fe0a7839517ba06e42b287110e9a16447e9862b1f023dcc2ab820b0a7a15042a1825500e6149c05f80d91baa013412f8649062a1d8c34282e1140e1c8405942e183721f744fd89fd099211fa05fc1b90aca1c443a686b10dee1c343158b2d08822fac1708319140e16a405982b1017e3f54207871b0996330407e85750d161cd4355857d0b390e562028591037218ac7c085570416150c12a852705c203644fc8e85145604ec5038fcf0b5210a478b8b2d009e1c44019874d00f217246be864884bf053c315827f13ee097c34e8e9701661a1459a42e1837218ac22082e119ee2fac2d48e7d08520eb418c813b0aca281c59687110e1a072c0f7804f00661d34373871b08120e5403c80b30b8e15cc27a876f0c92132c26384608b230b042ab44c98ae217b221bc1d5067a164423f404d97ba06e47e98f73165a00cc03c804d00a2013c26443978882149c48288fd10da241c18c813f0b5206f405d842308a20e5c386871b0c8e10dc4844f8b944e0eb45104f81859a155a73fc7ef0fe2) (ReplayFast.packedGroup 6 0x112c5b94139827604e2280c041175912ee25d850091c7156447148598c4e11323d3ce8906810c4e01e8313068d1e8e00c8021011510fe3d1843f0f4d1e8e4fe87a3084e21624fec429084612a24fdcf231fb126ce030808a932712c424d84e293131a4c36249818036008c04549799bde25b47b58d8092ef1434710497180c2170a4b7c9df13b6109c47b496d9bfa37141088d80917b22f44b68a7104d62b224b6c26f04f229821cfc4b9073e2f92102c05f04090e0e1c186ce92c3032c07642038976080a4aac13d15192386470826b04f229f2460c8c1138d24ce7c58a2892630a8c15e492b837e06cc4a5407780ee24f248fc09f180924766b18ccb1945246e2488dbc923303fc7814915856a0ab2489c48d090e36ea478c489091e1254713420589760812476c0371d7523ae2ba859c8fc31f8456548e38962125c27148e195b209bc53148c193ba09cc4d9453b809e14ea45ec9b1138a09cc4e948b993aa274421189ce916b0b7414f8ed6914b27544e8842911e9227e0208eba90fb123476047dd90fa284a3cac7950fb921f64ac8301141121ee7a284328fbb25843ee4833836e169c064480d8c1a12e40a58730901705d40c24803958e200c5644805883a23fa401c3ad15811fde2148ac68feb262c21488ee8f2f289c21489028f2b25840db81b111e11e3e1e984328f1b0a74156476f84620c34126475195d639c47bc46af884221ea311c91d04fa255207ac2d301e915161d78ac0856314843d641f183a6092a07ac2cd01e904de02c81f081eb03d409b891b01ea04dc2a2876f0a6e247c40187af009a24cc29381b505622aa44c18acf062e05cc2f0844718e20b0447042b1836a247c18a827112de296c53b830702e6111c31186c9031a04ec1608a4e826f01343b7880301ea24cc29b85470c4e258409b88bd056209c449588ed12461e5c3ca83af1f090ac6475878d0f1e244c48c8f83075e113a09bc9611006189c026876f01ea24cc29b84290ea204dc3b7854712c21fd429b852705820c6c214862708821abc4bc8975130217842d48ee505611abe214862711be1c44386874d0fee1abc0598aa5098a0ebc4fd47f7901a202c7c18a888feb25a43fa87f711c6295a09bc4410a6e2b4c557898901760ac418b81730e1a191c09d82c1026d1d462148271100a3a444b3896d06061d42402c97314be29ec1808751875e1cf22a2cadd04e22a0209bca9504e2295207ac8030ede14dc2a28527100a03d443a82c1116903d640288030ede14dc2a2896110e6189c2a3820b0852235c3a880f510fa229414388c11172237c18d869d018a05cc2f0870d0ece03dc77686b70d5e04dc0618af09063401c1274805809a24cc3b748038ede151c2a2889f12c225dc48a8971132618844fe880312621132401c83104e220144018f8314b920c641888331f062ab24fec04d12670c34490c52104a51ba607386e891c73e0c46fc61d085211323a8c75110fa0c1445c46af8d5e1adc7b682571ef117b62f68f7891b316a406484c5027635bc7b7849e9143237c45048bd924209c449948b58f5e230c46c88e3116a22f40db84470b520c0c80086c10ab51ebe31487ae923f02ec05c8a7691c32a3c1388a4e913f247c470487b913e23fa3a8c303060e21ea333c13b0ad202cc0f087510cce08aa48ec95504e22a12457c8af1191237e48e827d11bd27ee3138eb1140d25c64c3827112e1264e543827115c524c649887128943189c2d384230941247648e8a9092ef151446a495595c209d453448b78b520322333c66702b1228645888a1116d247613a8a4a91cf16a445948df84e22942450c27311411dbe166876e915f22bc13988e6918f09c449448ad84ae0fa23b7c76f0a8a22b23dcc5590f7122a645488c704fa2472454c8a911bd246e4968271123524c61388a72923f29fc1388ada922b24c4138891e91cb22b43b7d0410edd231e56c827114f922b646988bf04e6229a43bc877115a2b7c1388a82915b22b45334877918e2392437c877122a21c4139886e923b09d45314877925e21dc138891c920b0f6420148a9915209cc46148c7915a231a446c9051119241e537827111a11ef62aa8af48edf29c41388ac88a3f137428f81068a8b1dbc02685210a8a1dbc1148cc48f5f187456e478b87820e3a3b7c76f0a8a021449e8545010a1dbc166890680ef01dc49d476f859a1e2c2a2876f193201bc16086cb12ee04ec3d78ad913263d8c58847af827606e42c88fd88f170b343d7876f8a8a0214166876f120a01bc16087f11d2e25523b7c2cd0a8a0214037876f0f7a258431582c1089a1c443328fd902761e2c54949ef846e02a24f5c17b1b0924263168326920b1fc421489068f7b24243b787bd0e251ebe64c87ae8ab718a41934545920a03c42ad84f90a892766181897a933b37e42a68df692ef2a4455089771d222a7a1d1c0cd07451ebe3d78ade8d97189c3148ad8819318a4365406d819201b24cac0351d45259601a8ea103ad241648280f08f5f1dbc3d78e91162525860df81b3037223b2482c04d03de24124aec76f0ec62b2a4adc503048d251e42d88fe8997126c265473189720d820c8c1910e61242648489468eb31d8c3ac4955951609cc526490f95c226141828aaa8f5f1ebc4c34909926209cc48f4907925209cc48b4905849e140c2a2c3bd0a89))) (q (q (ReplayFast.packedGroup 6 0x10a409d8fd894cb29941954b3585ee2afe02685269463148c28d847e935731e46d648a38462228a4cfceeb08fe13fc7304997854e092a4bec5fd0b250fa67208d4f1c6a36b41f48dde929313e427f8f4291e723cc4d2899f129226a44d584291d21243e487891312fa0c1c55f49138602265a44dc89b146228fa14bd007061a0a5a478c8f1122636542418d92965b2cb42aa8c7a965b386c2a88e26815f28740578a44933b38044ce4b1d87a6100a4b7cfdd12dd2c6e0a3841a96232c4410a821b1ac92c466dd820d1bb114f62d9841a80e701cc29e4599807a1662050c4ff01412bf657e8d57042a364a57ec21b041a373a57ccaf9043608346e84af99b4e08546ad48c5842a3402455c755118a22aa532c19304cd2316136826b118922ae455827714c9291e2bb828e939314e407a471b8bfe18342b640a18dd6090405082668b5b109c09e8a471391149e0658266886b033429b83bf1cad10361b585ad1c9a10341a884350752149c38d4431828616cc218841a828305046b4411f9e3e047a57bc5bd1dad2bc60d480eb02ce0232570c25510d5136e26d85b0952311bc23384e093cf081c77a80631cc107d60fa8266830f05cc182818686bf14dc1af83a6935b005c7a94975843a399a399c48f041a095c2a8873292e725cc04d8b7d178e0e341c08387193631d40f68c8292e714345e34969807a12347bf8f2a92cf095c435494588923e5248dc46f08ce1392458c751075603ca451c30d0495220e18c813b0ce506860ca81a102d9172610b85c88eb70ebc575440f8bca103a39cca8110b51a9e1018ef50ad915fe187864083db123c0f6436d820615fa145c47308d6138213fc48d090e1244725422f890e246a0f6c03b163902ae236846509c1008e0e980228137026c5da8b6b03da038459d827f045e0c8c18f9007187e02ac62984f10162284410786790a9a1a1436d8c4f16ee2c9c61d8391187107b60f6827f816208345da422f815602c430a860506420c74117826d04d609bc0f18a9106da22c2117c323063e401c61f80ab18a62dac27881ed04ea2ed4107c48f163e28420f6cb6b06460c7c8038c3f0156314c5da81e9942200ec0f3c9450d01026e0558c0b0136314c5da8ecf0ced02ae18f8323063a08bc0558f7701361ce44f340ab845e07b45b58bb50076026c058820d03ae19e434086830cbe19541078c1b015603dc191831f200e30fc19982ab07ce315c62384930aee040c0f4857e81570c8c18f809b200e30fc04c83330162072c190831d1726060c07e80ab0c7209c40f38974841f0c7c19090170542311c58d8b9283db2ed4117831f06461a9c605900709fe30fc1238b6b066602640f6831f06460c745c9818312d2259c181897283db2dac01d80b1041a0a8460d820f03ae07b433c800d0d0a07aa107cb6b007602c410681d70cf21a1407b820f0eb60aac2bb8c56841f02c4106803b03ae0a2c1078b3b02c209fc06c864a84ff19f435086810caa09fc18080aa8eb72dac058831f034a065419189ad051e00342a48c4f04522cec07680e111451a9e17f839b845a092a117c0b1045e2cec109804f186e0e6c04d8c0b176a00d42298676845f30dc441839b0136302c0588b6b176a08bc01d820d187e1a9c372875a910730dc6278b6b0736026c6058bb503be19e437286a7187e220c19188a701ca0dfc6214883834a06541bf80f2873709247bb422fa0362ed401d9031016206940ca8323013608341178059187630e41cd8c4301e608a40728882845f302c058809b041a08ba56cc6310ad5173e2e78f3c95a7069c0cb844b01e63ff2552c0f315492abe07288ca954b15ac7fe469b839a025c31c45f98892112c54f44558c4217e21e7c575079d114e04b822f954a1154229869b045d2a960ed86690cf21164372822e8cd319a40ed45678c6a159a550ca0701ae2a0254fc4b506c12a76221844115ed2a5e54b83a68b4b169423f4a97833e107a54ac5371cad2a4e06683a6951f12cc2da847e8aff15fc1464a89837e39a228cc5191ebd2a1e1df80cb0ade2a060358a80950b136c26b847e950701cc7294209995a0822540c4c106c929fe2dc841c94fb0bbc7de4a5d8a7215bc52e826294f711b423284e494ef124c8044a7384c63984069820694cf007c06782070add16262c685890c31297e2da86190b1a107a52ec0cf0489296e1068b768ca305ac3284a579dee12d4390806b0add160e25b82068b03160c2c0861894ab05ac111808c94a708947844a518c623a72405c307101516c62d885af08fd293e16b82d309cd272609e842715f926d631581bd07661142445c5b30839221644289b5111609c44e44a4d897a18624d7c7a109c12216442827d04e6220a442c9af04ea2212398cfa704ce150c39842698b1e00b4789805f04cd008e0e882688037006c0118088853311cc14c47e38fc61f940164a4b88de1c8251dc46308da149251cc2c3040d28de044805b00c20e9a032c36700ca395a3ccc0610111049630485fd0ad500260048010823f0494002811e841f0724107804f0f3128d61128170942f08645084a1589e2406214bc0a7200e0a5c01649978606265a102c25d04092386315862115c1230647088c092271254489487d8a1621f23d7c6270f5d0b1e2da82c68d9718943654a11891e2cfa263c5b5098d281e2608cb493fb) (ReplayFast.packedGroup 6 0x1c5435b87450d8e0c9c142869d01ee0404556892311be2aa2172c2e50f2a088434a86c7064e2b32172ce8b0a1a1a0433e86ef1d0e14441db8e1c8203178417282e90bea0404061457f8036026c2e18aa10b1a3d5c2be832300c2023404481670afe396a0ebc01b0136170c5508f370afa12ec2a3825500c21f04046808b01b2011402382830d3a1a8c34f86f10dae19ec490802f1502229412489df1e1212640eb8481080a24ac20883471a4a365c5fa8d8e925736446db834519fd1f06030833917fe006c04d858d0b862a842be8e511e6e155c044814d1eae0c8c2bf816703511b9e1dd81068b87026c00d8fb31e1a30e473a82310b8618d430d822d0a8e1484083825307560bfc37387c10f8b2a244bf8acd0ea22a8a3e0c8d10f3309dc56346e785fe1b9c4e189c713c2253c7bc87558d722832373c92b089e2a243e287c1137e272c7c1894a8b87148478d457d9f4e3ecc5d844bb89760b5c04644bb950e1484528423d97fe0ce400b8fcd0aae1e6204dc01b013630e47d98f33058a139a04dc01b06462ffc0308339013615f4046808b1f9a1e8c4c080cb0c6601140238731058e2a0426084bb1ca23cd40a682c5114a08f47ab85c304a60bfc0be8af1138a1a643aa89dc8b87092448a859f0fa508f6030801b0afa023406582c71ca20b1475c88f715023cd425d84c10116011431989811f9a2ffc19c83bd047a0e922bec01b0b8615f47d945c38036026c0308a81058e032c16785a593a6271413e88868aff006400b817c8aaf0534373816b1ce50b1e7d985c304cd026e4c2809b1f4e39440a688f70aae106c540857f011a0184045804700363cd425d84c11542169472b83e509460b1c780498581362a042bf808d09762a84497497792ee36d2497c3bd121f0e1472b45858b0a1f4e24e899e8b4b0ef4540455780c215fc045804701362a0404685a509762a842ab80eb1cae0e143aacb2d0a1a196a329c2c51ca1169604d8e51058a026c540857f011a018404580451f9a394447b801b1e6a12ec26081d106462ffc19c86531eb224bc11e82f10ea908f611e83230c6e186453e85e50b4a0ab23aac6370c31194e04d8a810afe023400d84bb1542194c55e87d3161e108456f869906062c4a329ca81084224bc36586530756395c1b58afb0eaa243c34c47559556261456b85e31e0a3e6421e465395f610843aa8ab31592244c329492f95021f4e1de8f2c8eab06e40df892e86a30d44469827715911b9e19181c1010206a408680a304d115fe04d857d8586394204dc01b00c23ecc2e1826701960f0c04d44fd9b0608546aa435184f209ec45f409b9ffa2e7a00dc351011a13f400d809a886309bc453409b859e22aa00dc351011a0b3c503835100c2022427e801b1db224842a3809b0a42011c4628b1111e2093c4d6900709d611b457c850f17ca026459f872a81370d441868ed8803712d4060858d01360d4400d808d17fe0ce42be8f0b0abe15745b984311d8a2d8c27c85890bd115f61a88c3901360184044857d1f8a3b622bec4b51872005c129824f16d627f42328b76813713f403083510112011c017801b011a0ce418e80b101363b643aa88ab042a08345e584b50182131c28c824f17a2406c5d68bbc89fb0d4404686e706a213f42bf857d0f7d15fe1a884fd00c2022444280470afa093c4d6900708da0e3c1dd8be48afb148444245618ad615b425a8f0a89fb32dc1a8c9db07ea15f44ed835100c215840458047005e3f343e984fd01b2281c037836508da15fc5eb8bb5118a2bf45358b9f06fe2be404c8bdd815a195c36c834294d72f7413783ad14d52f765768627193e24f458181b911be1c4415f8eb515352ed65da8bdd061e40b25eec1c506160cac30d82bf114a26e40a988f497af094c18589ac93b7276c2be8bc78a4222f25ccce911299276e2b084fd0afa1f4c4ed88bd13bf0efc08349db80c2022c1278fcd04a62dac5ff83650b8611b425e89ad063e186466286368afb268402687d3140e15f44ed85671731276e6628b348afb1f4c026857d1d9923de25e85bd018115f60e289db11ee118c2be49db838a11b42bec57d17c923de2d6852486a30d4451345ad87823dd21a8c5611f9a13f4503806f06a22f745eb89df138e23dc0db85ad178e276a5eec9d114de09bc2bf8afa97af15847e687d309fa281c5e3843311fe31aa5e3c2dd0b7a2bdc45a829120592ee60b58c6a93df05ec4f74bb593a60eb44e645618ac20b3c45e4561878216343e98f75020e15844e285211d9915861928561117a1f4c2c68c5e8ac30c942b084fd0c6d15860e0856105322e4e06683bf01e515863e98cc50bfe02040e083390ac203cc0668ff517620f4c5c947d389fa018427384b5187229ec785858d09ca0efc72986350fa52e4e0b58ee08fa7033407981c101161f4c76688f2971f1e5c74844fd85a213f25bec1b31df113f627e88bc96ef0c344d64b73897a16cc0604b6b8a0e0bbc1234b3f8db60e441b844fd878213f2462cb3f041a231259fcd070a7b086c67944fd89fa14f4318858d0bb215b227ec4fd0a7b0b4445e44fd867218c42c6856d0ad612d461c80c1019a10d427e853d038203ca2c6c53712e114f63188981072e03cc542853d032a16344a247d3935a1efe186825289f71f4c3df82730f8513e627c84fb0c312cd659a871c9677)) (q (ReplayFast.packedGroup 6 0x1fca09ac0bf0c4206cc22687110cca1c642208339067a0c6c1cd8767110604d409e83f51daa17fc20f82bf10250fd619c833d09750e6e05f877b02b3062c05a81591d55031619280dd100e0c6c1cd80c5017221541fa8784873702fc0d9844d0e32110419c833d0ece220c09e839b1031088605f86210366113438886650a62188405f81b3089a1c3c335880b04410b8605f81b3089a1c6422087d9063602e43b38883027a0b820bbc7d9063614ac38f85a70b520b8200ec7870f6e06e44258621017e16444258339067a05dc36e80bf0f6a04f47ec806f086600720bbc1b90c4202fc22687110e9a05dc59d87b082ef06e43108441017e0cb435881770ace1ec409d85a91d0602cc7b681570b8e073c07e8485042e12b402780331cee196434280f708c211342a485570e1a14b480045678af2165c2e341778d6202fc0dc81770a63055c09d880e82ef02fc0dc862100661134386853101f6048c32c80f7107a05dc40785578b523a0c52385c68a631c04797883c88d302fc74842858a621ca205fc0bf107611a4142883e88d302fc3f7842108d10a16212879a817f108414280bf0f3620fc214884888d30cdc19e85a308d1153e167882c89530b44416428586720cf4142419d833a186223dc4951ca911de1c98b5d0dc62c9a234c1310805114e04e867485b3072401d80991f0d05be310854e805700ec2294029806a123c58f81da803b00ac00e84c50052212416982cd0582212c3cd882d101e06dc45b83070f65007619b801d19ae0ce47038e211b22343c070897480570b54014c337003a335c3e682191b2100760158025005200743f1816f105a0c3c0b780dd0ffe20b416c877b0c82211c137846885b305bc4168355059a1f320b7c16f04163dac65f82d901c233fa16cc33902de082c7b582d91b3511a67b58339197e366c67f805101c21e242348db682df0cdc19d87cd02de09dc13c8f110ef6211c3f28f411e7220743d9830108ee09243c544779b020864667435584ee09b406e87fe85b30ce419e877b0322106441d80f106760ef441c835505b232ac23b809919b911de01e8bdc85b31dec07883c1108e0ef441c8529107e0eac10587891d7a121c2d08e8f037e1e6c16c882c88d30ce46cd833b1b4a0e2c6d68cff0726038c41c83a30ef50ede7d0872c82df3284106816e826f12bc09b439b8dba2172128c31906361fca06ec0dd0c6620b206ec0dd0f65088615f882c827f0aec10340dd905a1dec3f280dd027e0afc40d413f844204fc15f8810827f04fc1878251057e205a128c3050bc20ebc5be87510a1608b4128413f9efa0afc40440dd827e1f947be877b035e088418c813b061e11a406e881f1046111c05d83af15d61c3432381751041037609d8319035e08840b983050736214431083b70ece037475b43b78852109442a83b710990e6e0b9813b063206bc22380bb031a1aec1cd8f7888d306bc42b882510ca111c05d8173075e220c38c8c2f05a221a209fc77b044204fc05d82cf0f3904fe3f2877b027e0b3c15f8790827f08842348f7d027e05cc167879288d311042238850827f088409f8719059e1e743d4875b0f4904fe18c82af1efa06bc23d802508d211dc2388339067a1af43398135027e0b341038557059e1e4c2548f79083e08b430682628aaf0b3c3d444bb8eea1b743bf43b7885a02fa17ccf8315d50a160a18418817f16cc05f423d860a3fea110c54306720cec06b83a883af14dc1d041ab81ae397a080c1b911be1ad4741409b9ca23eca00dc01b0202268200dc01b0afa075c25d809b0b1a2a040d5832317fe394447b8101047a1864318863504423c242408aa1076e159c030833905f2155c045802f0a8e0954745867d0d420a145158a27145a2e3c4ac456785860232110c3b713be22520d5c09b0b1a12ec5508a810ace006c1918bff1ca223dc080823d0c3218c426286350c3615f417c81e100de0ce42bf8557172606ac11045858e2624a2110c58512be28645218a0d131208822c2ca2b0f2e11343888693044115fe04682c9085508f62c682f90a0e08f22b3c09b09762a040eb86e68977075c080801b013616347d98f0d1872159c215c895076f09dc509423d8b1a0be42be858f06462ffc19c823c85f339d45508e60847b2a842608e51029a08f41228b6305e62bc20ebc101003615f4202809b0b1a163c030833903ae118c236846f096a13043b28a5d058e3c340c9808d011205840a78bb9005e011c4628afd05f2085410d84871a420d1c36a86fd085617146b382a31e2a354a17cc50d1a5a0be47c88d830306255c13b887885f30b7c1758d7705522e8c6de42e5890a0d1a0ebc09b17fe163400d8be51f6639440808f3509fe15f406b823d048a053419181d705da2bc448741d78202006c5f28f3509fe3ecc72888f70afa035c04d858d0b1e08f4122814d06722f340eb841b0b0a24520ebcbe51f663ae42c6858f06722954543893916c60be2080c09b0a42075c00d809b0b862a8479b822d1ca215f42c682af15020e447ab81e10976151c12a8bff00c201bc19c857f01b22a1c2ab843513be158439d808b06d613147988f090f2a186c017825309020bfc17283b704423a2c33c867d01ee1a8414283270d921b0436187150d7e1adc3a2810112f63aa44938ab91d52237c55b43b78f2a1a5c34786910d2a) (ReplayFast.packedGroup 6 0x16fc0b6471f965e165410b8b3d00863f9c36a87350d9e03dc36c8b151656100c1e2871f0aee1d943ad83c9078d085e597849307fa0f8c5958b4b007e15d407f86a3079a101c5a08b330bf200441b485c5042e2fc2351c0ff0aea1bcc37886610e7e1a8c090464196ae0fec59e850d165d117e224845e83470f9c1508c2a81df2f141f38b88806f180c307803717c605b201bc1a7032e05b401b80ed01de234416b82d5127601d44e840ef81c21124466842505ae21ca01bc16d034603bc01b864107262db41c08b748c832db41c38b78834711242258ae905ae190201bc16d0ba216fc01b81fb17b21afc75d416d834611240cb8c2311fd03be2fc8bbb01de07ec61e40ef8bf20e1c63081a7034611240cb8b7101de038c46888cd084a21cc1fe816c8ecb124478a475b967a3aec5ab4729990e302238fc44916722ff45a54719983a1bf45f4471587e20fec626470380be1bf61128b6e8def321c61a469789121a5a37acbc520722e22373c2190051185e5fe8c628c1712dc27145f583c2185c30586030bea002424c85d11f8d07ee10c8f6a823f010408f41f383f607ca321c0410c851b8e2038ea687072eac5ea8bbb176e2d7c5e28bc9068a101c1c146c7807629da361cc411cde303235fc5750aee1a7e34f8bc48d7b13c42798bbf1cde2eba35ac449184a2ff463946a3983e166a289c44918662ff464a41d983b219fc33e87351d0e167422e85128d3f321c5d9469784223da234acffd07863212339c6731321140662c8ca50a0231f2349c5d109cd085e0f08943042e2cba348cc2518520e4c610468f809e01440a84675836e2362339c9d912fd19be18186988a3b145c28e847e8c9b281c42d464195ca109449a439b81fe0f3219dc39b004609b41cd820b06750e6e3e480230ef209c41cd80230ef209c40f8830f105111f621389ba86771dac011833b04d611f22e0c4970a4901a603485c08c5f0c243204509814e142412145f583c23bec25b80088bcf035401645c782ea3cbc3818a0c8b8701840ac41e781c200d40f38a1680030004006812088d711cc23584e48b7b0f040c745b19b2216c465f42f385e605f22d8c0371b6e2eb46d2429789722932009c013052d16be009899e8b43004c3e94597802628c22c8c0131f69136e00984da8b1b004c5474269802609a22bfc0130b6115e60098a848a33004c28c4567802627aa21cc0130871155e00986f48a9f004c7f9454980262e0a29ac0131fe914c60098b648253004c094452d80263baa295c0130ec9051600981448293004c0a444fb8026393a016c013005911fe009847e89ab32746428c4d18ee154444b40a9927202a225dc25d049e0132254c57714ed115e07e857708ad11f60f8830f0eed0676304856c8337066c0ce443f836610fa21bc467086d11e6313864c88ef123423b40cd819a24ba12fc5af04bd0d7e06a835e845f125411744718c5e2382221c01304aa008c78943c988860f22234c31918e110fe3108eee87ab11f41ea443788de10da0e7c4291d2d04e60e7813884bf11bc12f41fb863207ea206c1ad11bd0fd60668e56875b10a461782510e210e6e16687de86732ea458b41f183e20ce21aac355105209ac01143558046095427d433d91ba008a19dc93700471fec0e881d30be2008a195c47d03aa11ac23c81d108e62bdc16182c5087d008e3fd802306560d541e1432b8ff60e6c1958dd506760eb41d783550f050cae1cd833d0ff60cac6ea876b059a1db43bb8a8905fe07c2195c3f5067a1fec0e881d30b1e09843008193081a1f0c195830f0f7510361fa82cd10510fd63fd827d06aa210a1d6c02303a2074c73a885287371fec19e87d106aa21846ea878104fa0b34417435583a2074c73a433d8ff607440e98e750ff6008c6ea833d06aa0cec3c183af10a50d562358473041607442718b9e867b1fec6ea886104f61e0219dc7fb00460cf419d8780867b1fec01183b30762213a19dc3ad0ef9008e06b854300450ce623e846b08f211cc29a4337923a08ac3e4432d802607040788f9b1fe50b8631380b284a316a409d86650d621d340ab8e830b8e045c7f44221896e089c77e41f5885a222a0c5c4ad0912084426a41778c1a18042ed4159808e022209ac0130bca179c54240bf91562212012c14d0b7a367442d4013907e0094009827902ee20b2009c013095202fc09a87ab1d221f52012c025026b0b5400941018c623c6a012c101026a1f34423877b004a11c41038f0d02ee0564416417785a2004a0acc26b0ffd04d6162801282030d543e640dd8462092a062c5a90b8d02e63138f04816f3c8c42c409d819607d200ec0cb0cdd004e42587b3002620fc05f8e910a9d004e41f879b109600740098469105a217c05f862103661134388874d0d62199415f88151eda2cec0598217059a1f3a009c0bf00263a44416401382ea188419280dd00260bfc18782e10c4202fc0d9844d0e1e1d142ef85f70a1605d419280dd0e2a110419b833b018a1dc40bb878b0fd9004e19280dd0442046c08c85df017e18840d9844d0e1a1c040ba843b1d521c4437b8441065a031409a82bf04a2056405a818b013a02e405d80b70ed21fcc400801302021034379900a82b306cc05f8621089a1c642208883101d04d619280dd017e18840d9844d0e22199438c8441026a1dcc0ac8883057e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b42488041068e1b4c74386d90cae112c01880970cba151c05680d91ff90026038816d008200447d586d31d0e00347378385001208440b6848700622ebc05e8bd4801300341c2836b006205b402080111f561b4c74384870012015c652811d017b152c32e40578022002400683851cde05b40208fab0da63a1c243807100ae068c08484cd0b8a327432e8c1480af108400683851cde05b402080111f561b4c743807100ae02f4084c00d070a00c40b6804100223eac368863d090e0da4267889f0a9615dc28940bd82da121c26683db1826197464a4057801a0dac0b6804100223eac36a87350db2198436786f1090e00dc03780ff0aea39dc1e788eb12320e6c0d68ea9027a0422006c2d9039600440388215163200c40b6804100223eac36886ed0daa1cd436786db0c76121c1b4807102a200241c98bd906b21afc005800d00ae015405e889f0b3a0dbc32184cd02de0ed216ccbbf03970044018816d00823eac368863d06d21d7a0e4cca5070a31f2038c0710d9a05b2038c1c9039616fc03886d10c7a00c40b6801106d2121c5c341cb8da218f40b681cb00220da477841cb8392072c038c6d90cc21b3c31d807102da010408b8bd907ca2f1437a814f05b20fc45e442d9889600dc61c8bbb089225bc37182271755072e0e480710ba22f620e4c33500e2134c0e4816d09221b3c19780370d7e0ce45ea86bd06a6089c5d581cb05b10d4e03886bf02da1244367832f0892112c4e689cf0f8e0d4c230433980e218ec018803708960e145df83930ea62eac11389cc866b1b4431e84d3039205b424880310df600420e4c0711775065e1058f6a80e33dac0b6403180e200c401b83cb032d068e0b68117067e0f14201419782da14345e4407185ae01c40188b910bea17445fd8bc906b60042038c0370c06183c0cb85db045201c20cbc5bf02da17641f980110e860da42438041068e1b4431e8ef1099e0b44162819704f22b1a0cbc031006e01bc13c862b1252054c54540718c06183c2ed8031006e32140468613034e0b4416281c904ce22f42af8372806305b419f80370892112c19a8197080e00c403881a307ca0ce41ff85bf0452117c7e687a307b211bc2b8847508ce138c44f83790a8e157c280445f80620cd40cb840700e2068c19c82d707ff05b41f2803708923b9c11484e71236157c1ec80f91e0612342488ca4867305b40d183e507ce00dc30981a708922d6c5d3845f007a15dc75d85bf08460ce41148221153222e45c681e304ce29ba0d1c16d16f600f42fc8b9d02da0ffc64b86390b7e3aec2bb81a28c73112409888fe8bf300dc22485f90b4608a42fa88b917ee08345e245f982da0cfc08b8421080501c619a8197080e31fc19a819702da0f941f38c87191e30a45cd85770eca109c44f4031866a065c20380310e86001c1f38b7a806305b419a8197080e18e40088b210daa1cd42fc803117b21714038403182da00c4590463980220f94004835b178917e65bd83e5190e2e145ed8b6889a72ffc01b4335866a00dc5ff801102a22eec1adc69702d90cd60b68037089630e46308b71071631b41a28037089630e436c86831e562eea0cbc449032e23fc1ad80370452184c0d384490672273c1678221158609ac19a435b829e00dc008835b02c21d0a1adc16d090e0da45908f0306b61b3a23dc05f044e3d2a0e4c0370c06183c0f082210012176a0cbc2d7084200dc30981a70c06183c2d185db04520b441628221032e02341e082671179065e0b68c8f17e612447538e93068105b60b6838d02da0e1c30986030ad605b40cb838715a5065e0b6847b070e07246478c8d190a122c0cb83e318fd11ee1f7816c832f07240b68387191e15d45bc803717fe318420383fd173603fc01c86a3079905b65db819716da072462c844b092605b41e1837d0716151c6208c551e563a64746416d96da00ec0e48c59092605b406c901f1d15065e23d8c41188a2db401b8bff187a0e4c0d38197089603cc557447b870a311430981a70c06065c2258aa487ef00ec80f433988920b1416188fe866b099c53642d9895e11820e4c3fb16da168c224871511fe0f941fd8c4907fe2e5407f803902da0cd40a781210cb239ac5db86f10cfe072431c82d90022309c00442d980961c541f283fb189200dc2258c39187a01ec02c871882db026404b86c280e31afc44f403780e200dc0b683ef176d05b60388b2f006e05b42df85d317b21afc476416d80e200dc5a88b8908920fc41ed8bd9178a1244359891880e3143401b807102da001c3a183f716d905b62ec83ef16a22e52038c16d006a072401b8071070a0e345b68c41066602641f883db18b2312424980ff05b20044347833885b30e1462083330bf230f402882d880e301c41f78b6c80e301c41f78c5480e30fbc79586810caa197c247803507b6312419a80ff08f6310416c8b3700e2048223dce6f06fa30347688c4482db2ca42868b3d07022d141c68b5503da0e1c5a44037806e05b210bc67b0c7a1cb20b6cb4d179205b41c381fb189905b65e48b4d02da1a0410b8c4d071a2dfc7958c9c842f086423d416d990a2f245a6864f043205b400885f918ca014401a807901c62dfa0b6c44b06d21a3c10e8b170912265433d80d90c7a134c2a38694806f00dc59786410b2a085c59e80430e3e0f9c5a585750eb6) (q (ReplayFast.packedGroup 6 0x4b6114817501aa016c0f2812d1db208a465b416f851e2882096c3ef09360354114817500ba01f402d838701e607140f2801f041230e4096838d02de1c742ea838705cf01342b5416f82de139a16cc5d109ca0b74259893082df139447f84b109661cec16e82bd05220a7c3ee816e854b11b45a34297885a107c2ff86070c1a18442b5810c851f0ebc513428989262c8a06ac05f096e089c06a41c38076070c135c03b166d0846278820e811f16a40474209848629ec7d682430dbe11b456c84e283db14840f68b470c620822096c49b03ea04b427283dd0966107a104c5330ad507b653d84e70a422d1a0f2c56f1326099a0f1c9cf13a2109447a41d5914e22fc1358886839b14141bc41cb8a8a22fa09ac31f026a00420e4c31d0c6a03ba0bac3fb02e906a60798939022a14d20bac0470116293c06a84b7096211cc2368047011605641e08f0d02ea1484196856b1272009c2fe81a70fce0c347a941a7853e094a0bac159008e022c0b580d5096630e47dc82cf02b612dc78683c109ae11cc098846d038203cc0cc8ec90a6a0e341f18381022a0a7c0ba81859456288c2118a2682eb287c0b781751c7637846eb8d511c9222b46db41758be638f468f8e4103da36e20b7cddb1bea36046e287331bfd04e60bd817900590356023808b05ae05ba04cc49b0272011c04c837b077a0ea406a8088827314dc1cc412d94fe222c0b74127877e1d2a047c1e3011d046e093812d088504660e080cb001d02665498a3680a7178c0d9842910b21c34380843d066605d421d870f0cd61adc38886b1062e189c152818505d20b9c5b380990236046409c900b0ece1bcc02986ad1eda0db20d1cf0109fe0e3a0b7c49b09c9019e0338063001d0156248803d0aee0cc407e83490eca05bc36786d5035a3aec0bf80f70e6a2f7c147859d0276178430e85f70bda1d1434d80550ce105be3858edd10c505b62cf85a082a3028c0be40b38852189c0598e651675001e00382968247001c27c411d800e297a086c007135d04260038588820b001c2c040fb800e0822077c0070f41030e003858a817b001c0864097800e3e4a03dc0071dbd01c60038efa80d3001c7624057800e39e201bc0071d5d00c600381048023001c30c400f800e06a2006c00700d20d92002c00f000a02b2004c0fb02fe048a003c44b006e05b419f80310012004401e80071872003402b850b17122eec1f383f308ee3b4c5df83830d9e39bc23d86e515c22eba02bc00d17aa015c1f9800d089600dc0048011000e30e40b68031007a0e145dd8bc901de2efc1a1840701320e4c367863b0db60d5c22c837080af00340048b8880232d7c006c50d02d900260b6850d001a0fc40b680110082015c1a186cf0dca0e1473783c5089600dc0048c39067e2ebc1c18bd516be21ac12a847a801b05b4020805706861b64341836b001a07245c28f2b17b1015e00880ff02da00342258037001230e40208031065e112402b8c7d164a31bc1c980710686190c3678ae715ca2ba441b840b08a605bc577405787e205b4008844b006e002461c804106861b3c31d86f100ae31dc62e86e300f62fbc3818c2480af05b402083430db21a0c2258037001230e402b807111b62eea038c16d002201041a186cf0de21b6c31d8031080e0e4c05e839a80af05b4008804106861b3c07b863b07e2002424c844b006e30e401883ab067e069c632875317f6074411084b708f60abc1b68c2d0b0e16bc26a8bc88023112c01b8009187205b4020803100223b4c367863b0db6015c03883e518c631cc1c98753017a2fdc04b8221056a30aa038c05702da01040088ed30d9e003463e8c9700e21bda02bc16d008200c40088ed30db2195c006836b00ae04742cc8b8480af39bc0b680410062004476986d90cae0f94609859916f5004600680110392015c1f2838519290046006816d0022325c6438c3500e21b3c3708bd880e303f4018800d089600dc0048c3918de0e4c31d80f70db61d4c05e8c0700e20a32008c44b006e002461c803107ca318c1c980c30d9e18ec36d80bd0022025c61540bd88ba116c05e40c387ca05b43708bc4812f03f42258037001230e463180310c7603dc3a9828d17ee01c6157822080af07241f28c72801b00340b684910b2a11240d1857512321be444f400d801a05b42488041068e1b6434186cf0022015c46d8bb280af05b42488041068e1b5439a86d90cc21b3c07b8009098a00dc03784490aee1d9407e80c30e160a3c44f859d06321a1c0d6861d07921d741e3843f1611004636d863b089600dc0048c39006211240ea828917fa144c6318385092e1ad4084875300222fdc27f8221096e0a5423f400d8892003402b8097039a13cc0388c0e821300c41d584490d6a247c34883930c2d01c60b6849100820d1c36a87350d9e03dc36c8009098a01c419785770eca03f4061889f0b3a118418c861d03ca0f241e38568812f00340b6849100820d1c36a87350db2198436780f7012e15dc3b280fd0e160a3c2ce81ad09d102f61b8800b06b1025e02b816d092201041a386d90d0605b446d869e80af05b42488041068e1b5439a86d90cc21b3c3788009098a00dc03785751cee23ac48c839b113e06b42f7875c801b05b42488041068e1b643418717001a142c01883ab02da0cfc5d78e6f071d00463948c12801b) (ReplayFast.packedGroup 6 0xd9c09684fb07ae11222ccc1090835158621088048a9f0b5409345138476093a280c10f001d13e64e88a891389049e09381ee89ef007411a8f40824f0074093833d04a5004e009878a89eb2cdc7cb8e8c88d70c344184127867a0b84235807b09a618c4093446b803a0cf412782e104423c34235449f929a275c18389c4848f031c12344918116018428042858bc20a1223dcaff13162b1c3aa898b1ef22ac2235c30d200e1e2a22fc08503dd114e17882ac8893052420d443f92822494337892888132a243398307080f0c0455a400d9dee0034010817c875f08a40f742b18562007219ec52100390b861e082e082a72b3449486211eca054c4aa42e18b56007216ccf0705c1068607580e9001d06761d78010811f300450240258b5e127a00ec025003a0b4c4d040258782023c012822901e106160c2890a831f0c1421f41859202244474888e8811f0f04026808f0b163dd40a0ca2d14261024513408f85aa00964d0801d84160094047801d030a12dc0a083c103c202c40e0818f09ed06167868025059e3b320a3c5b71431007600e82c300490076012808f003a051c10581e1016200940e0808f0b7a101a0a3c91d011f0094047815b0586082c8028025010201f4103820108da3d0423d8118811f00941678025033a0b640a381850586023a0c2c02502d6082c0e08b9302b60c7c3458f0b078204b2047c4c51e1a023a0a3c02502d6067416c81610416070403e8b9303423bdc0ad8a7b08d6246c0408185054a051c42d858d0a6a00b424c800f09f2153a16cc04d004a05ac0ce8c6b030a0b64105801b08910b6601281c1033a05ac635818517261a2c1e0871a833b0b5c012c04d03de067416c820b0a26114c3d1891b1e12305c022833d0036009219ec49909a6117c48242fd9b0214346f742d98782144c16c812d0416067448d87a309a6114c1cb82bd05460a8400d82fc85b3082c0ce851308a615742b082bf092e114c10589810a2629ec1b7891b0f46134c1cb82bd05b20a8417ec02508a6216c482419d8782067210fc21f043632fa0cec0f10782082c2298513020e067438d8f75067a0bf47e680d9072e24e424881fd09823eb417d8d9d04161f742cc449184161c6c19e801b09850bf67e6839712720fb40fe8fad05f90cf67ba820b020e06742298fcd09220cf47a68f411292091449c84f4867b144c2c5833d020e114c635843315ee0a5428e449184163f342898f75067a15b430d871b033a041c037845305fe0e5c1f68f4d1e82252412282eb055214742c985fb0b5a12445118a13120611f451545ad803624fa2d0c5a112010cf6105833c8a270b14229c5ad0416144c2298a13078218bc31a8a8309ca3b6c0e445ad88a601342d68a128a27114c1688a1288a7082c19282dd0782082c2298f0d1ba5114e31881d10d4e3d0429c8a5112923ca4729851308a516e64b1830714910a160b982848b6f3cfc52145af8606282a2d0c911060e23a22cecb811459023e5158a1313d227e40478a228b33162c7e68dfd12da34246c081df00be00ec3408b590caa40846ed454f855a05ec14e417982f2153a152c4210549162e3cb8a2a80e302c403841a18c2206844b98c39054916265098763144d161e3268af68b0311bc2c0802d02f23b6a2c0c17b0bd106a61cb81a88aef188477f4569823a29fc23f4545890e219c1a04515808e26ca224c5b90985051e0a3844889f3020472d82cf09f1144e2bf81348a0b00c405e840285fb0c4414882fc804b009421945019f9a1aba0a2cc17028913e603e815d82720c42051c0a302ba3f3227bc1191e4913a66b08d9b013e369226ac4290e11027e27b809f0726410c3a941459f9a05141f644d389a601ea047c629011d134e798809889231ce457b448d99ce391c6db89751c6511ee0518245048605e429c82688483299c1204477925a1fdc56d44738296067c72b437381860dca230c19f0a2a099a22fc01b10b60882229c24514ba12dc533444b81460912224c3d3083110f67848fee876b124424a887d1b7d0416082810908050c7e25a8a7e806f0c7c0088037076904ae095802c88771e3c08a4425953a37ac7178d171902386472080551a9d102e1bb8e56832b06540d280ec833b17f40ce440780ce08020c9c04d0c6e004207dc83503263b2423680fa80e728ec0398a7287ff018c1034359803e0d621f6c29f05790bb6176831087b322e44e289d7173227421e7c9c50ec627421e5c25500460c8c008826706de12fc10343c999fa3dac68643c78842251a1dac5e508fd0d6600a8358875f25142dc847e873722fc3b188d0870706e44384373821204521b8c00706c90dbe2dd85b708fd0286050826286d70e2c07843698f7a30021adc5cd0bae004209fc4bf027d0d66010826886af039c4654353827606f421486e91ed90d2608280c30559035603d80d51f650ce624e8524866b01ec00d80988667088c7a64169890e1d220aec15d02d2003a196c48d0f4e143a02dc05b1d3d0a967dc818483db06540d280f283cb136428e416f82de22520bac05d072e021a096c5ff0c1a15aa03dc0d5045205d41c3805b03ca04b403d83ed178e08a41c3817500b604b406a81e5003e126c0f682a509c501ee114808d02ce0e1c09681750042007c24d838d05ae139427384b10ad6181403d828f82fa082612782ed04a5))) (q (q (ReplayFast.packedGroup 6 0xbfc7e687a3182e09a40a281ed075610b40a94099882a00541688055011a001c051824f058a005c129830d02ee08144ad80cb1f6608b404c415382a623020bbc415011a22f4191852706b63b6c77e40a38ba60b44026871d05ee0c8c7a180cb06b6028c2838a7d08a6091202ac0150b4600541688007082a015402282a704a601340e641458022149c5b5409981e6051423d4055802a0b4402a801b013205dc20a8fc906b222f20e6c71d06b2022a0c9c03b007e33ba02ac01505a20b1400384150326069c129824f05fe0c34116808d1f9a1e8c45e80cb046a11ec02a82211f660b840a2c3ab01d610240a28acc80ab006c2df817711e209a40178055039a07d42868d2d1b7a2f9c6bb41f59b2637a42548e28839b006c2a681cd08b2129425684ab065a3bf46e441cd87f215142678d971b2235c4172872480ab01542868e091c4e12ac1fc40559b2a2f3c6cf8d7917a636fc68180551a5d064e16889a2828b25fc4588aa2802b001c00a82530326011c0a24193809a1e8c7e6841504d20aea0a2c08d082a0bbc026801b0f463f340468415000e0b7438e8b35064204bc7a1813f057205140d082f3032505367e080f2828b013438e82f71f8207d200ac415002a051418788bc828b105415d8015853e0aa4003841509ce02347e687a30c660b740a28015008e128c00d81cd052a093c11a814d00360b7442d841509ce128c3d18fcd011a0f1c31b82ed09760ada176c0cb0646149c1e582b905e6068214ac323166a013415c8f4305da06820e6c4e70552128c31982dd01960af41cb8fc1052a093c11a863706de0fb425d83cb039a0e3a0a2c7a31f9a0af4134860d0289053615e836f18b6032c19184330c6e2bdc0a6820503420bcc1e54295809a07d67a180f39cb20e3a003c0070b460e3400382d10f463f3420a81f5008a03cc24b839904d222f2079c0f303ea02344c08bcd000e105415082d1117a149c306860902ee15041f085930b2d07d61c580f3052a001c00d808d072e07d414f824b045a0b4416287a3082a01bc45e8231053a1e541d7842108f611c421f844d11f63dc214ac00705a20b1404680f3082a099415641538ec6054a0e2c3071545044e0e98113202e08dc01640f3800e1054026808d05a21c7429382c514763bf2063c59d1425001e20a84e7000e0afc00d83110716001c046863320060c3c76a85ff0c02130c0f881c5127203cc063829520590c4620a8007011a0bbe31982bb93d22e5c4d04295881e165a148ce190a1a36b2132c24904c901c60978548800f001c14a80710a46092c27f801b05ba105427383df052101c616e8007053e01c457b843280e30a54186801b05ba001c20a851b03a218dc21986dd07a217a40388596852b0b74190808d000e105459a871d009a017c15d89491e860ce414a82ef03250a560b18914852718a423e426582da17c445e416da00a017c80180cb04c9048e1de83f4800f105427381230622001c16e829504960aac151829302da0ade63583d882db0b7412582ab082a22f40f8816c852b0c44091851b05ba148c00d829183e20dbc7e687a3052201141508c5b00590a460f8836f122a0ab41488295205a11fc2a084c2800f0c4409182dd000e0a8c155824b11fe0a4e0f88af702da161a003c2dd06560c440f881230a36148c1b78007008a1242003c52305ba146c20a863703e20c841568291056e0a54149847f120a29fc2f480068623048c16e82a9053e0a9c188851b0a460e8c023898106de05121d1c41505ba023417f806f0036216c1c2838b0746142c1c5842500ee2bb440183d90f5e09e423e869916150c461888122865714541e3431191fe0b7419585230a360dbc14f824910b622d42c38f351501048e20a8311086a127416e83210c6e149409188f3057631aa21ac43705ba105421a82dd082a10f402282a118d110f648a8b34886f0b7420a808d166a0aec190804d03261c741778f42862323fc16e801b10b50bbe1778310886b0aec59a4415802602321fcc21b17e10f5e2438867068d0f0628c8ff685cb1cd45ed425b861e0b7209ac631026903ee12d80fa8563010417241e585620792004c0390011031631480c4877f163c2c843af88ea10da1b3c2bd0a610cf615e852a863706cc7524099813201ea08cc32302310bae28e82b185620cea15ecdd5067501c60f08070852f11147d741fd80261c120b6c91504b607f40b642858b72287204fcddd1c223734703809f1c3107566b684e91b59068e23a81a2803b0754136827714c1004e00e82c50025049e56e8adb0c3a049a0f7c21919bd04f67c68ce4815300b429a80a8824f1e544968ad514c62b6c5548acf13062b742d3813d06360a1200ec3c1003a16ac09381ee847710f4272412787820cf411d8397002604b409382bd096e00747a68f41046613dc269829705c30de41c74297824e16b211dc33d034e0072093c01d0a420ebc6624013824e117c0f7812705c2137426c854f003a0cf43d6824f002610cc1758be504760f041cb8296847710cc3c783d109f608ec23f42eb8866007412782530f5a089c78684dd09b210d449f83bf1e02401c053841508261044092893905d613ec2c983f90875004e00e8127049e1eb41138f0d010601fc1b3807b0782007412787ad024a24e40094367810601fc26e84d9086a24fc1df8f01014e) (ReplayFast.packedGroup 6 0x18c15681f10716146c29182d3059a0b040608061049604ac041807f072e044c2198637033a107a095c0630496011415682d3059a0b04060864b206e23940958637018505160228063055a0b041258145010601fc0a6c11308050516031824b008a0ab416982cd058223941d7812b86b208c40438019053901161f982a703e20a84031804505a60b34060822300c2051403f838b02ea04ac1f382f50832071447f8978828b018c1698045010e0d640ea40cd828a22a44378a8903723f6c77c85e1154d030616a832c80c3018c0a6816b000e018411180c1085a0732030c14d07e20534030806302d6001c16a843308260b3431b838b03da00441f980cd17ca3b6c186845304950186031814d02d6001c16a814d07e20534031816b00c2021c00c804508660e2c003822300de0b041668261084218dc1c282c71ffa22a443b886f1f9e2282163c7950676142c1ae8e570b2e06941a4894505fe1774454857702890536194814d0972018c4b885430666001c16a81cc85330f44201414d80c60b1c0a680850035053603182c70716001c0418299093a05d428d82a903e2167c23f84bd067a053214cc063000e0b1c041806105aa0b341c585230a3607b41b184030c6e03341c28be505322ec41b883d31db613ec29a89ee829b0e140a64363800e020c0ba82cd05aa018415381f1049604ac31b80a7029a0f9c1fa4337805a034420542c7858e0ca61948062858f018c003822300c20b0416680870032011419b88e500c215f41638fb3033e1c8425e833d87ca106a19bc8e504c30b1c7d98a4b04c10ca6169801a84c301b411882490f19075616688e4818312e406040238046210c1398828839b006c4b88fb301e906ae4468c9e832b0ca431b41458c4622ba036cf3500d9043639880d301ae0d8a036c3371502118c346406380da018c1688c908173084c1068cbc80db018c24b80b90bb218dc0a2819501e2064451a80ab09c20a2c086837f08de12d4259806d149e10cc20f878f07c217a402485350399051603180b90bb2125c2738a3509c22394105846f096a3ecc19e823103563ff4124811b838a0f7a05cc0630172046c0a288e30a4e22f20a2c0b906a1046e03180b90289033e133811b1e9d02e605c82a906d602e41248063044a125c153829f11ca01241318261067a033c06983d481730dac16a82d300c607c424b8385071613843dc846f096a12cc0ea8ffd052202e4230856081730b04454887710de228436582ee80c7018c187806301720e2c75940b980c60b3c03182d100c60e9c1668409075a0f0c05c83b3193d0eb61d688d081730f0c1d982bf16022a6c49e898d017204ec03a89fa8787234c43988d5099a0afc47384d4875b274413d8afa874f018c15f82cd07160e9a1d4c1f700590e9e67088f513a627544e889b9111218ac1d6439b9a563dac6a5435186a21692031c36b11ca018c1cd83a7058a017420a43a78786194c0d5439b85aa018e0318233064609240e9863707520f0c12e83a700d613041cd43c39f6610521d3c1ab1f823ff41d341ab87860dfc0d543a98c6e018c11983230492074c11581f703f209741cd43a799c216921cdc12b0692165a101c203140d018e1b580628673046445e43379e6a2a0419e8a4b04c1018e031842104960bfc19b8f3511c90cde1e184151ffa082c1d4839b01c20f22101c2c11661018e1b5820305aa018c4cb8203066e2394115824b04aa3cd40fc82a90806165c1c5838507a223fc7fe83e884070dac20e80be80c70b4c4cb8f4f1eb60b0c19c841d1ca2080c20a806306fe0e9a20ecf35082b16941e18ffd19c10cde0e88336867324742d242df8a6a3d6a0e2c6730672071416f83050ce5103e6c1850d1be10ea665e850d19a5018e50382010406018c1d44409910e274c1d989d0880f35247b58d2881a303442f343f987c20a842c943f5833a106a1efcded1ed635fa1e5c22f0926122471443a3959a29d41398b02873335fc2868dec86df361c7b58df28673101c56640a383c23944058841d0bfe028a196c2d7000d0cae01e8cfc833b181c306861103390c8600f86ea85e3127c27c426985e209a218fc959060a2822188c4f10dcd0bce2bd889485df06e41d642ed8b521352172c4f30c7d072e0e58ac6857706bc43a4295853a405c58d401d803a0a5215cc31f08fe16342cc42b789363c2214ad03f110d0a3e29c83be80cb019454f40678042019a134c5070bd1050e0a1885b14fe081a12bcf83063505f625b89e680cf007c0be80668267126c305412b826604aa110ce731ca2105c20c84bf1ad107d62c2847683ab10e41d0418399e6060c690409f813e14340ea41cd93de00b20d1c6b91ea9062e3a387410dae18f41a08d7b1be2062c6e1419380262afc38e410b821614020bbc54d1c45058e079824e82a70394462414d9762030429f83f48057095c0154145892e182a051cf470ad1026e5118903084e28aa04cc0430325023627e821b041a371a02ec09b1f8101562368465034500561878252800f01541f78055002a0b44003841500ba0a9c129804d0e3a0d640b1408b95922c0c57d866f156501760038415002a0154051824f011a02640a286150a063f34045805d029a06843d18fcd000e0a3a0a6c24f003605345a34145882a00541688055011a001c12785d70b9a1084162806f04a6)) (q (ReplayFast.packedGroup 6 0xb042c580c980fa1e54009804d030a149c0648471089a1c443328fd90276278c4fb82731401062e009802304a5055e00380f0816f10a40dc80b702ad05e616689a082ef01f4003416d80fa08a40034089800e01f4044414182ea0b54169858b059a05020b5c31d0991057e00c80210111057648b88c710e5056e18c8315151505464c6887f04fa25fa093c62705dd047645f830711ad02ae3fa898e80a70b5402980f0811717fc4be405387160eac02982c1054e0b34129808b00a602ac1538253044a2afa061ca7915c902ae07880ab0026062c08e40ab845607840ae8053054e094a052c5070485014e16a836b0156014c11280f104a60eac16082cd009a149c045c013019211c400980c902b606e4045844f0e22030c21480a48187022c05282510ae502960528a1c81570b3416a80ab00fa162c05580c2819328647408a3e81870bfc06140ab80a6004c078818b049e032416d8eab1d5a0c2c05582468193004c078818b05aa014c18682c100260654078819105fe089426280c90262093c116807d01e20eac093815103ea2a2423d4151841603640a8412780fa1e5416083ab00261084093847b0ec624a41768a8a824f049c3b18ae3155a1d444c3412795b62c3c55d8b0d03462422064c01301560a2c1de83ab098a01f424d84cb09c2149c25984b50ac221ec15c895d03361e543d781fd0192049a029c05301e10576160811282a305447b58dcd0802335a0a8cd911ac2322c65f40c3944e1a64509405385aa0b0406180530026062a029c2cd00a5047616080c384560784089408b940229141778a3e80a7014c16a82c10456094c0f083ab00fa022c2c580c2822701f400989f91456289c48183691451030e0c28285028e30044a98c0313ed014e11581e107560bfc16082d500a6022e03e858b00fa05445138763143a27dc1b4890080a7014c11581f903ee3f7c04540a98a9a0a0a045c05305aa004c31b824f01960a7c0c88b8b045601f4061822b046a1dbc0c881d100fa022c2b088ff0596046a045c20b00260364054808a8187097416a81d1086610ec08e811306ce0d3c024409b884229fc04d405380a60b5417f83ab00fa162c2c440a9891a0d2c649854d12ca0144718405385fe0c34115820305aa0eac03e801300a602a40fa8a890fe102a610580d9091a0e1c4bb854d0151014e16a807d08661014210801312ba01f400987f10eb225fc5518ac500a624a2008c0c304d200420adc07d002639720a8c07d0026243451f8a450e7a286a05cc0b90a5d04c61da8ec08233046c20f411184fe0444714848b1c4d044624184851c5502160bb8e2081030c7c516407d8262004c03e802304a60b3c154813102be05ac0b08403002601f4011808502b60ce412782090222054203ec2cf0586057c042815b0026046403e81f102be02140ad817902d901f60af8085010201f40ad801306aa057408c417b8046093a0afc1c100260b4c1678961117904f610f813c826304c40bd816b01e2064c0bd83dd02d6057c5c5834d0712069c3d6811505bd064e0bd816b05a6004c16786ab1eb505ee0e0817b1e9e03b20bdc17b07f602140ad838d070e0ab41678013034e24e408cc1190e3905ee167817b002602141aa417b87c60a7c04081c1070e06a20b6c193010a400c77e816d023211b4225417982f605e2064c8b70fb603220e6c4a7039907f6250876308a20b6454641ed894e07b40da88c2835b06b415d41d584720932054c1d5015107b625381cd1259076601383d3089102a605489770736381c7128d91042e0a220eacf6b015225dc1cd8d9b1b720edc15841cd837a0e0a0d5cf3707fe098a0d2c161000d06760b58006831f27cc4a889e5031e27b20cdc441088a111c582418b8712008a0bac5210045059e6578d41043a348a0a6c5f3029903ee0cc80fa82b30a942c5414d891607620a2c319052d04fe44d8ba511320ec4517412b913228fc13e8a18823717fc0ce411384660ea207ac1a50c2a395a066c2d506a1017e02f8158813f37d46fb85c51bf5018e1c6802280c3018401c803f19f90186694803b19e101160fb85488047018c0118229149e001a011c0630046001c16780630046001c0b380c10586018415481f1008a146c125809f117a146c2938541071607f204fc00700fa02040ad813f04023bf410281190c6e16040cd406180c6008c00382c3008a09940318023008a001c03e8081058605ac0b082ad029a092a022c35100470b3401182a905460aac03180c1008a092c11681f1010a1654285838b12720e5c0308233046e071423d8795035611541d1406189f60f9408a404580c6008c154838b044623941258fb3046207147fe83988047018c060802301ea0114291829f0492008c16980630182088c03082bd0a5a0e2c30686090b260e1417183db11fe027a054c3cb045e365c2428d92808b008c166806301820e2c291804501ea0ab412581f10416150c296823104660a6c27d8ffd0235011616680c10446082c07a82a103e21824306852d07f207c4304852d0eae15c40e2836f12f2103c24285c50316166a011c04505a60b3403180c1044601841c5811304920a7c131812b019a020c03f839712720e1421d802301510336030806304460b34169838b02260bfc124830d04c6142c1c283a11ffa0332095c3850356027a089c145008a) (ReplayFast.packedGroup 6 0x121c08f402381c6085410d820b123a0694690803900460aa46b340238436085448e820b003635642558007177201f42e2816715fa0f5c2a3827b004622520b3c20b123a001c5dc85c504360854242801b1ab212ac0a783891aba155426787270dfe3ba41f18d5e81c7085410d820b123a006c0038b11177235642a6848309560aa46b385c5099e1c9439a8bdb053e354a005c1671a82348c0fd8d39042e350c676800b195e01ec19a839104a6082c11380d5142234c433c86e50db6259c593821c8017348c10b8d43142e1a0432a82171a86087c69f8d230e5e002c24780e3132a08646914167842234fc26281e702ce085c6a1854b0441084610b8d430a9a13140f381671a46085c6a1821103f60dec69c42219a4607ec69c82171a860e04108cd3d042233b20f3cd2303f634e40f382171a86087c69f854b070234f467684f116c2083c395820b0db6170c1108b26843f07ec1c38d3883f7085c6a18ced12d2348a0f3c20103ce34e4691821f1a8205b40fd8cae843f348c0f386a91a71087669b85091a79079e0098a29043a34fc10b8d430a9a35040b68caf19da0dec69e81e71a45087600982171a8615445144217843e0e2c69f822f0026087410b422f99da0e2c69f80e5043e2252110c3931a75087e1c68174843b05b4078421797c235020ebc53700ca075a102c323063a00720f6c3190b522bca0f2c0e109e907560ea8d0883b3333c67485f319cd075668f85f31a39074653489cb04da23220e6c2cd003905ae0b58d29006632f20d9c42b134106b62378a38803300640ec40c1864a03020c8c1cd03d905760d981ac823b05b43284073802601ca051c1d10145019625a8064803b0074009811d040239b208ec0c1159a00740098e6d01822b2430f807d125225fc08e8acb0fe21034386870f061a1adc3a28aa31ef2079411e4159861a2a8a060c01d00260e8c03e80c1023a1f5c3f884291d221faa08ec01d00260b5445e40c1922e09cc49e401d803a0b5447284c90a420644060827110fe047446b85ff120e3b8c748842102b210a40ae8ee1078a171c46740c18992030417f8252818325ac2648191120e081452c830d003a07544728a751dc60cec7488a8908521fa41d5815d098e0302102c8e514ea064448387f90ffa3b8c00e85471f06103410b411d832204741388a75003a23944e48191023a09c44b582090756241c101c307151106a60d4875103cb142c7a8411d91ca00744e48209075621fc0c88907023a2a220dec2030635064645f88e5003a07941028ac70322041c0de80e7098a3b8c1608a8b0166085e169815c837b064445f88e503ca2b1c0de8ee309922b3430e882b104e151c227897f1f061efc55142098ada00342b54205959a2b1c264897f105623942a38827117e0eac5758f8315460c3438881bd03ca3b8c30e801d05a60b040ae81f504a22a2a101cf83154507f6633856c83cb0b5400e419184062392060c1070a3e136423f407380c601cc060817680e7018c7bb819100a601ca0dbc1f904cd046e08d857f0865064624e8063160d0306060819080ef01dc0db40cb81960d9a03bc07703ca0eac1f1807d000e01fc1cb83ef0836106425e836483cb0eac0b1c17502c506de00989328187082c003407780fa004c03b81fd100606dc06186650d8a24cc0f282ff0403094c1c6818a83cb242410040c380fa07f40098077100606dc061806f01820792100c70715f507f603e82cd000d07967738f4882d700d401f8cb281eb03d46d784871b1903d624484951c3502c64698a7104da274a04bcfb309823f02040c2c9200500de1ac8088805700741478350803f2d1c121400d80ae0fcc02b838d002600343288048801b07941c285590abe1574009833b001a395c07a8199033e0dcc068400d83ca14841c685590abe157410580130102012c00680b11eee19dc0b78bc100563042006c01300ae15742ac84d909be14840f28081003e145c24b833b02120b4c21985b5023200dc00682cd038d0206285816f12b205ac17f8097010105ae5168a250bbe2df4513413985a610ca08cc149023103be56689d704ee235a050c1831aa9025e0f88139012d015e29080a100ae08a426f855f00260bcc16988fe8143015c102855f0aba156424b80130676079428b8385021216d4100841680af14840508517071a05ac10280ef00ad056646a88cd08462342077c60700260cec28b85790abe0e140eb815902de0a42050c2050a2e015c2ac891b0bca03bc10480a081df246c00981fc80af157424b80130676015c07784db09c908261628583064205f2102c323063a004c101c5210991080625a806508e60ae20b5c16b096a0baa0b5c4b5092e13942ac80130a421574100820302d611d42ac80130676172c2af855d092e042415c814b033e243a101c559096a157c1c2806484030c8c0cd810d021208820fec2d11db107e611180068267089409941f7893240ca0e0c0e7132901ce0e0899905ee07dc15f807283ef070417b8999071628ec02684ff0b8207dc003801b06b23f044d082c9040e04fc5cf41f789fe17040e0838b1342338417b8999027e0afc02e41c18716055e03e8156835317841828b7c834f07143e2847a834723fc0948f4e83373ecc52b4195844e3eca0c9c6270c422922064c2cd044601bc16080c88323088c037807d059a)))) (q (q (ReplayFast.packedGroup 6 0x173a01cc04105a2268401c855300fa00e40208633174201940f0807504de27b44f88369012901d6020863300ca078403e8039174226a44d28369133501964d080390a8e139c0154039934201945148041059e240c02082cf00260b4403c889d148209b403a82bf13e2280c01c813b0b16064c7b9407980820b3c0098099008218d4026826d00ea01e44f682bf13c602cc26281fc80f3010416880790073010431a8013009a0eac173856d00723c2a03cc04105a2010415f804d0c6a0c2453281e1059e07ea032c95900820b3c4818065145201e402080930c6a025c13683bb1cc60e94285818e812f010416882cf0132227203cc065145201041678079012e026644c80a10c91025e03c826d008218d402681fd057e0104168804d02de29ec04b8a5d13da11e44f14097896e00340be407980820b3c0ae809305a222745078a3300ea02ec0b983171ef601e204ac2bf13c5024e02082cf05a2162a03cc0b70cc501960098a3f002601f4486804105a2001c07883ab057e269c5008479148901060d98013134500e604b816e805307bc6d6401f81c214ea00cc0030455003e12f8578801b0904122400591fe0f1c61885608007000c26f82d3000a003415380d680070064001800d000a0b4c26f801304520a9c16082ab145a07640ea80e1001d00660068253054e0016002834d09be00a4006812d05a61364001801900ca23fa00cc4d90416003400184df139200a4002801f007204b41a68381003100e6096801300f6329c020838100720f8c0a5836080830d340968547091e076c33e8e871d1a0e04020806587c601e201cce3f1c7638cc673839306ad0066009833b1cae075c00c80d0803f000c6958029000a0cfc0068547135633fc01c80e719fe36dc6d283fb09ea122c6dc400589be00a40c1861b05a6137426c8003001a151c105838f00ca03fc00289ab19fe36441a2803d0c7e1b6417284eb0d4a35b414180a704aa007a002c0130676151c04c8f6b091e38646878c4b1a9603e4072820f0d1219e4340864508ba13ac6ee80f70caa1bbc0bf847f1cb2001405683af0722024c6f383b90ece404409d828c80cb0e3c47f80951e02167c14c402989ba1364009833b09be27242b18003070e041423f82d3001a151c105822906fa019402488ff0b16035c28982a9163a00b410580650b160b3401440ff9b6e3dac71140f99a1e28446c840e78702364206bc2530b150256127858a80f3004c19d814b08920ddc0a5841b033e2a52032c5b11ed63844711831119ad010671a81d700ca01ec71681a119b900a601080410039005e19783311c0d003e44e888f01422262001c3ef0452137c006820b0a8e13141f983db07e2003c0018029026210841be8ca703b619e4340867d0de219543508e87002e01e404a8d131c26038413540958a1e3a34288845d1c1e385468585f301fe1d3c07086c7079a20cc14340799a9a3a346a34029832e000e007837d001a0fbc1f8813107b60fcc114820b0a8e329c0f38029068e1b3c36c86d30d0a1bc432b86a51d0e000c6818da91686330a001cca7175a18fc2888cbb1b4636ac6938cfb1ab6116427784ed0bde2fd407080ad012a024c0018fbf050e06c40a24029997236546c581e519f1005e6588cd5040a336a007c4df030618d400e84d9002e322426f81830c6a27241f883db07e60fbc11484dd00260cec52b810d01ae10bc1af81c7001d005e26f81830c6a00341f783f102620f6c1f9822909ba082c2a3810f003a095400b83411ed61b64352828318a2039c0728ca8802f060c31a820b0262007412a85470052005c70f8e0b0342336a014ccb91a4a36246c680e700660144141889100f1005e0c18635041600744e480130a8e005c19880f9080e05ac6698e1d1c2e014401480ff0f3e13ac278809106f2383207cc01d0262082c0b781cb0092010407c81a1196233540f6803f164640442ba814d0cf229dc37882930799005e10580130676151c7048e031c0a33446a2816f0e9e00a40248017029e13ac08c8432821f27240968a970271003e72b800f06ea012423f8337021e022a102c0ff0aea1d3c1e6814f1cf507ee4818a2b13f2300451341ed9ed633620f3c4df09ba294a0e0ca9d03d906e654e8468831b2a748004117953a063205bca9d0c8d02864368429037202843888858814302842d4813b0c4e10a433286b10e9a3f6415985c9059a2202050c893027610a434c8f0f016e0bfc38881170d621d3405041a180a207020c1c9c9041105d6262802a810f0d640434053840a014a008c2050021019e102806682cf0814282410b840a042a0a9c205034104161028104821308141ad40e3840a042205ec205017900c61028030801f081400740c593d2225413a8a2881632d4c2684069840a01a200bc017004e0102050ce831fd20312022c13b02e6111c05d818c808301141df402b804600ac57e4023841624740d28023008234d2046c20b0119010602083430db2195c19f820b123a001c03e88c501422e7c0a9889502ea2c44083855111a502861be838b15f22c445d6827b166d0236058827b086100ae105891d000e0b3c48e80470416001c03e815f0055008e10a853d0046085410d80e301420232071c20b034a2472046c08d0046094c4ac408d842a086c48e820b034a3484011808d0306001c0a7838d15fa) (q (ReplayFast.packedGroup 6 0x2a4470b829d2016379200fc00f044a00f400284b51f661c841338dcb0066334c01280751c8a363470c880d009a007c686404d82aa0f9c6a44043807a003c11280051f662a7a019c1951871003e01885ab006600f470d8025006200140368233046a003c1058d0d04aa36340ef867d0d420a0c0708cd304463ecc170403d804a00c41298025006211ac1c74033804a2cb2002c03100f200940028e1b0b562cb4007c9d304363632002c019009a01e40028c19017d0016026801d00663864012812d024a01e4026801906761cec16781c90a6614dc0038cd3001e084c16880051b95003e0f1800f114900ce03a8e1f004a387403c804d006204742ec8cd300660b3c01e825b1dea37b46e585f3042623e44de89e1024e275201ec2bf0067047466985d9004a01d47228e1f00f200cc16e8d8d055e086439186790d0a03dc021806f056a35246f283e1007900ce161811d19a605946a48033029e380c02885d90842009403a8e451c3e131470e8079009a006477a8dcb042612bc6c689d50cd214ec12c827103a226dc2f785eb038101e602681cc80df0abc15a8bdf1bc901367e08163006100f61b68e16803303c400c8d8d02ae082c0b68e1b03ba19f4350801301b200c4012817b1c3a0e3c02a80a7169e02a2018c0310072089401c820b009a372c0188d8d007a09547d9826701a6009403a82291c8a334c02780350cd212bc77b8e02807b00e4018803d0072000c062403d82da01d402940318062009470e40318a16386c0838ad0805b00b40378176805b0e1c016803102da05dc039807d00260274514803d010a026c2c5403d884200c403c402d811600c40b6817701060254039811103a601f406c803d009a027401683470db2195c0568091047e02942b3815302920424219402d811605b407580e902ee020c03f809500e6044401e81d301b20d1c36c8657015a02440b3802c81370b6c00e408b806201cc0bb820b02da004c0458a28806305dc01881cc8117022c7b5809a811734042a68d02806305dc04a807302da128c0e9807f010603a4075807d046a08cc065802d0062042c05e808b013e164c306811b0209027e074807d0c1206da04dcd110a9a344a04ac2a9011f080401d4075811e293c03a408f8552022203ac08f055201d434982cd07f6174424c804107e2025425884b50136118400e4095818e0bf2047c2a9004a094a02ac055049d018e39b8a0c804b00941c68140804b00940318038811301d4290825300e9021e293808680f7119c23a846f1ad2028a011c02315f901e6064803880ef10840d1406f844601dc2f8801c8087372c09b8e02807f0024080403b807e027400e40258a4200e200cc019008600ec686401986563632005ca2b007201ec0018547013a095402682cd058207f40c8861b00160bfc2c580250032242c3b18900804b27fc3b189f6803300e410586750cce2864140809f18020e7434e400b944e00e4160807b001615bc0f08019180227e200cc03903c201ec160809511f9002e03d804d0072000c0fe85fd059a0b04005819903c203ec17d801912162404488820312b1006600c806f13fe009450c406f980227dc4fa83030e7900660478a42801701ec01c82c1003201bc044800b140a3f3c488400b80f6022401c801900de0b34160800b0b423f3c5c089f6801701ec0448039003201bc16082cd0416002c04f890100f20e2c1ef409f9f9e1cf44fb408980720b044ff809f121501ee01c82cd013a00e403d82d5015d01ee058809d025600e416982c1032202cc214807b0142022417f867514360ecc2b28369039e1c440f0806f0e9a0e541154089813a022409381e11f6604fa03dc07b111d02ce51e890c813b02cc01c804d0a4e078404e8112806300c427d80ec81670b5401c40b18c52189450d409f80720b5416982cd143200e40a3858b0ce9025651382d500260b4c16680a10112162c0c2408986a6049a03dc9f704fa280203bc03f00b70c3c100403f859a00e2005c3fb07fa00fc1c6805b00f60fbc005805b00ed00fe1f7805b00f60e34044800b870e002c4ce8d7f1bf637dc04f803f012a116c53b40898756041c7fe405b870e0e04023838d00b60224129804d0246036a04cc0771ff9025e10581a519c1024e03586fc80d3176415b406791aa2c0413e8aca80b30fdc508405791ae234445f8e9110fd0106272800309c100be0998a530aae049403440098bb20032000c53900ae000c0068255000e058419a83590082019c0498549005e093c48d829f05860aa42c182671f66066c05a8131000200246928d451a660164257820d0cd10026098814f001236246b88d5701fa048432c863b1d4e101448240099d1619e434086850cbe2f0c07e8dc114b6378a000c131029e151c286800119ea33ac3b28d0480030d1c36c86610d9e1a1431d850d000234bc5d68d2706fa03ca000cf03023e000400480fd030235cc6a984af03e63a9a049c0030026057a033c04100ae094a020c003000e0b3c020401182e6045c35d82e8801b0b5c16880930c6214e4009833b08c201a426b8003058a06ac283857901c6172c09a800d0022015c5288253054e025c10381c700cd025e00382670332045422183870091024e29c8092812b086c24480b0812718c40fe40798006041c1d5893b040623ba03ac0030071019625a81f70006) (ReplayFast.packedGroup 5 0x5440b983010042003c469862d005e0d44060831505820b5448488b300ce1b24360813b0b521adc08b8189031900be0df88d080430c941698350803f0c945f6830d064a030406e8bec80172a8c13e8ab280070b3400e853900060b040ad802505a60b540fe81070322186c1d5800b0ede0eec01481c5004225fc563801f1599008619386c9151223445748a99156201144c5401f83522a8a007c929127a09f44394005805a03c4012816d005a00bc002800f01b2007c68d8db11c8612240e18020803f05b4016802f000a003c06c8381003e34646d781e91c6d007e016802f000a0e0400f806102da0364241803119fa368432d84f4806300b401780050702007c030800f03ba19f47438031142a3452018c02d005e003c00f806103ba19f474386a101b2016404880a9203209542758b46805f00bc03e80c3005e00b403e8007010605b419f801300620094111817b071e0154053839f010e2d1a018c02d067e03d406c8f6b19fa36bc6cc8313095635ac0b480730cb500be078802d811e00bc01d830f159a00c401d830f005a0eac0d4897e806300ec1878158805f0bfc01683ab151100b601d805b158e00b44e88279005d00b601d8387005a014c154818a805f004c57d4029928223bc4948203127500861c08e38803f0ff400240198936294a007c00f054e003c0028019012e07c41508075093600941f5802e8033003c002809704160cd405c400f801e082c002801919c202e424d8069096e00ca00cc20b001e001400380d500fa017c015400f8416001401c800f0032001c19a807d0b5600ac04088aa803308641058ce1017232cc03a8ef519c60abc15a871708ae3332007c20b1a52003c6d78335017232f40b5807500d23bd46d98029055e0ad40aa87611ae9003e1058039098a05d42d58ce103f2400c164807d11550016002801f0036334c01e8255001e12d4018806d021a08c401080330902119c24c8e1f1b1a00d410c87230cf21a1400c84e70b7e16cc0208a8106ca372c02581eb055e0a542548de48083007c007803d0032139c162805c8033001400f801b19a6003c25a803d004200cc2408d8d0e4619e407b82190932387c70c803100da08cc00c833b033600340358e51114a01bc0948d488067138c0068040804300f4002810d003e003c03284111c2e008402e8fb3055e363470f8005003e006c669800f006a086424981db0cf203dc0498e1f0aea3794081828c8043001401e801f001e295c0b8401f807a0954002800f096a00c410580030066334c0128075044a36347228dcb1f661c8c02786790d0a1bc40f582af008610141b2806d004208c400f85d90822))) (q (q (ReplayFast.packedGroup 4 0x694003801b02be0d6401b8001008e094c00685ab1fee0bfc1d58fb90062008c15481ad120900c645c83ce805f002c00188d10f322742015c00b0006151c01582770f8e253412b89c08057209c0de897e8043002c00180ee803f002c2a3805704ee209c4158ac712fe2a8c12b8acc8023002c0018011003e235c43f80631199007e13b81bb13aa127c4e787370ab5003e728800e8023002c00189b904ee22ca007c14300f63ee40ff83c08017002c010897f001600840158a8b06a20b4c0078025003a2fb43b78aa3005e019c0ad88bf003e2b340da801d0022037c0e78ac680230c142f081730276189400881b9045a14a479a8ac0805f0084066402b80420b041a84021857e0b44167801f059a00844ea89b90072221c13a89b11efa270418b88f5036a04ec45289d108123f2c4da80df0e1a02dc0b9894c80430b3400f82d104f6139c46a802b099a078415f88b3059e21cc57a88d0803f002c5148ac9003e0c3c012824c803f2c0c0058ac914520b344e9808d1efa2acc116884511a6210401086bb003e03944c682f915f500867bc898c803f234c0058ac914520b344e9808d1efa2acc336898d035e061a005c3250042007c005827d12260d4416982c105aa003c54d8067193219d2010c32517da030401088a31175008646b85e1064a) (ReplayFast.packedGroup 3 0xeac0fa8203015500460058003003a00842108039114600bc00f88870f9600aa006c025007d00260068421001e002c00e8009004a000c01c876f0842002c001801f085e0f62007c0250016007400180390b560eac178876f003d003600580170112002c00e8539000200340018039019e0784161833b001e00bc008801b07b1005e17f801d001600340008539000600e419d82c3019e0a9c0f08017003216ac00783ab005e00c4008801b8fc204f200bc01d0016000c01c80011e9e3cdc1198235045a0b0c012876f034e0eac02e82e0800f00bc010800b0006005c00f802b110d0006012800b003a14e40018039033a)) (q (ReplayFast.packedGroup 2 0x5400580030072007400680250a720cec000800911460b740978011038e003c03a846101120a9c14f823b0936005c1d5812d00920fb4038802702ce2c745508077000d005e00780090016000c01c801d001a022445182ff005e0bc40148a890e26007a007c02f0012002c0018039003a00342d58021001e) (ReplayFast.packedGroup 1 0x802d0006082c0ab4003800200b403e8003003a027400281f901e100167d98005005a004c04c80f08007000402d81788003009400580030072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24967 : (runProg 6 (evenMask 217) (s24967,get4 s24967 0) p24967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h88 h90 h92 h100 h102 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4340,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z964,(R Z5349 u22 22),Z964,Z964⟩,⟨(R u106 Z2182 106),Z6286,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3250 127),Z7730,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z178,(R Z4768 u22 22),Z178,Z178⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5505 u112 112) u126 126),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2541,Z6633,Z2541,Z2541⟩,Z3495⟩,⟨⟨(R u1 Z423 1),(R Z4941 u22 22),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1503,(R (R Z5786 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2738 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩,⟨⟨Z682,(R Z5140 u78 78),Z682,Z682⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6090 u70 70),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u113 Z2940 113),(R Z7243 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4496 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z994 u28 28),(R (R (R Z5374 u22 22) u36 36) u100 100),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨(R u63 Z3267 63),Z7760,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5651 u126 126),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u113 Z2575 113),Z6704,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3547⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4965 u126 126),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5918,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2795 102),(R Z7037 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3793⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5198 u22 22) u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2024,Z6160,Z2024,Z2024⟩,⟨(R u106 Z3005 106),(R Z7265 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4577 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1071,(R (R Z5413 u22 22) u112 112),Z1071,Z1071⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6540,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,Z7826,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z317 15),Z4851,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z5709 u36 36) u100 100),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2636 113),(R Z6761 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5020 u36 36) u100 100) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5996,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2850 127),Z7125,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3843⟩,⟨⟨(R u79 Z789 79),(R (R Z5248 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z2072 102),(R Z6206 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3073,Z7322,Z3073,Z3073⟩,Z4209⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4710 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2524 49),Z6576,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3420⟩,⟨⟨(R u24 Z365 24),(R Z4899 u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1452,(R Z5751 u126 126),Z1452,Z1452⟩,⟨(R Z2694 u100 100),Z6866,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3651⟩,⟨⟨(R u92 Z605 92),(R (R Z5085 u22 22) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1812 u100 100),(R Z6038 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2899,(R Z7183 u82 82),Z2899,Z2899⟩,Z3881⟩,⟨⟨Z917,(R (R Z5309 u112 112) u126 126),Z917,Z917⟩,⟨(R u106 Z2166 106),Z6244,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3128 63),Z7481,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4272 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4424,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R (R Z5353 u22 22) u36 36) u100 100),Z969,Z969⟩,⟨Z2198,Z6300,Z2198,Z2198⟩,⟨(R u127 Z3254 127),Z7739,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4780 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1235,Z5587,Z1235,Z1235⟩,⟨(R u49 Z2545 49),Z6644,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3501⟩,⟨⟨(R u65 Z440 65),(R (R Z4947 u22 22) u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1527 90),(R (R Z5853 u109 109) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2745 113),(R Z6987 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3741⟩,⟨⟨(R u15 Z732 15),(R (R Z5147 u78 78) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1962 102),(R Z6104 u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2952 113),(R Z7248 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4058 u22 22)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4514 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1016 92),(R (R (R Z5379 u22 22) u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2261,Z6424,Z2261,Z2261⟩,⟨(R u63 Z3271 63),Z7767,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4809 u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5659 u112 112),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u49 Z2596 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3555⟩,⟨⟨(R u106 Z489 106),(R (R Z5002 u36 36) u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u92 Z1645 92),(R Z5956 u70 70),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u63 Z2814 63),(R Z7046 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3800⟩,⟨⟨(R u79 Z757 79),(R Z5206 u22 22),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z6170 u82 82),Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z7270 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4120 u126 126)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4584 u36 36) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1111,(R (R Z5417 u22 22) u126 126),Z1111,Z1111⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,Z7848,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z331 79),(R Z4858 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 Z1426 92),(R (R Z5714 u36 36) u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2656,Z6774,Z2656,Z2656⟩,Z3618⟩,⟨⟨(R u79 Z555 79),(R (R Z5057 u22 22) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6004,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u24 Z2866 24),Z7130,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5265,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2096,(R Z6216 u82 82),Z2096,Z2096⟩,⟨(R Z3096 u28 28),Z7353,(R Z3096 u28 28),(R Z3096 u28 28)⟩,(R (R Z4214 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4732 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z5463 u126 126),Z1181,Z1181⟩,⟨(R u113 Z2528 113),Z6592,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3439⟩,⟨⟨Z386,(R (R Z4905 u22 22) u78 78),Z386,Z386⟩,⟨Z1471,(R (R (R Z5764 u36 36) u100 100) u112 112),Z1471,Z1471⟩,⟨(R Z2699 u100 100),Z6877,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3684⟩,⟨⟨Z609,(R Z5091 u78 78),Z609,Z609⟩,⟨Z1817,(R Z6052 u70 70),Z1817,Z1817⟩,⟨(R Z2908 u88 88),(R Z7191 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3914⟩,⟨⟨Z935,(R (R (R Z5317 u22 22) u36 36) u100 100),Z935,Z935⟩,⟨(R u106 Z2170 106),Z6256,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3175 u109 109) u126 126),Z7594,(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩,(R (R Z4298 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4440,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z974,(R (R Z5362 u22 22) u126 126),Z974,Z974⟩,⟨Z2217,Z6322,Z2217,Z2217⟩,⟨(R u127 Z3259 127),Z7743,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z194,(R Z4787 u22 22),Z194,Z194⟩,⟨(R u90 Z1262 90),Z5605,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2549 49),Z6656,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3509⟩,⟨⟨(R u65 Z450 65),(R (R Z4951 u22 22) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1550 u78 78) u126 126),(R (R Z5870 u112 112) u126 126),(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6998 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3760⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z7252 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,(R Z5394 u22 22),Z1051,Z1051⟩,⟨Z2278,Z6442,Z2278,Z2278⟩,⟨(R u127 Z3295 127),Z7788,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4827,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1364 u28 28),(R (R (R Z5668 u36 36) u100 100) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2621 113),Z6738,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z5010,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5966,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),Z7057,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3816⟩,⟨⟨(R u15 Z761 15),(R (R Z5212 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2040,(R Z6182 u82 82),Z2040,Z2040⟩,⟨(R u127 Z3049 127),(R Z7276 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4636 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1126 u70 70) u88 88),Z5440,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2479,Z6560,Z2479,Z2479⟩,Z3359⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5729,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2669,Z6839,Z2669,Z2669⟩,Z3633⟩,⟨⟨Z567,(R (R Z5073 u22 22) u78 78),Z567,Z567⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u24 Z2875 24),Z7165,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3863⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2112 106),(R Z6226 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u92 Z3112 92),Z7374,(R u92 Z3112 92),(R u92 Z3112 92)⟩,(R Z4238 u112 112)⟩⟩,⟨⟨⟨Z146,Z4740,Z146,Z146⟩,⟨(R u24 Z1190 24),(R (R Z5470 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u113 Z2532 113),Z6602,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3462⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4917 u78 78) u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1491,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2706 49),(R Z6894 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩,⟨⟨(R u15 Z620 15),(R Z5100 u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1894 u38 38),(R Z6068 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,(R Z7217 u82 82),Z2912,Z2912⟩,(R Z3988 u22 22)⟩,⟨⟨Z941,(R Z5325 u22 22),Z941,Z941⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6266,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3190,Z7694,Z3190,Z3190⟩,(R Z4308 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z982 24),(R (R Z5369 u22 22) u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2237,Z6348,Z2237,Z2237⟩,⟨(R u127 Z3263 127),Z7749,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4795 u22 22) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1268 90),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2569 113),Z6680,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3517⟩,⟨⟨Z460,Z4958,Z460,Z460⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5886 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2783,(R Z7019 u70 70),Z2783,Z2783⟩,Z3764⟩,⟨⟨(R u79 Z748 79),(R Z5193 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,Z6140,Z2002,Z2002⟩,⟨(R Z2987 u26 26),(R Z7258 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4081 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4560 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R Z5406 u22 22),Z1058,Z1058⟩,⟨(R Z2317 u46 46),Z6500,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3317,Z7801,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z308 15),Z4838,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 Z1375 92),(R Z5700 u109 109),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2632 113),(R Z6754 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5016 u36 36) u100 100) u109 109),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2841 127),Z7118,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3829⟩,⟨⟨(R u15 Z765 15),(R (R Z5237 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2054 u38 38),(R Z6198 u82 82),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3061 127),(R Z7286 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4189 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4678 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1136 24),(R (R Z5444 u36 36) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u49 Z2514 49),Z6568,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3412⟩,⟨⟨Z353,(R Z4879 u112 112),Z353,Z353⟩,⟨(R u92 Z1437 92),(R Z5747 u112 112),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2680,Z6846,Z2680,Z2680⟩,Z3641⟩,⟨⟨(R Z590 u28 28),(R (R (R (R Z5078 u22 22) u36 36) u78 78) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1788 u36 36),(R Z6030 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2886,(R Z7179 u82 82),Z2886,Z2886⟩,Z3873⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5288 u112 112),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2135 u109 109),(R Z6232 u82 82),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R u92 Z3117 92),Z7395,(R u92 Z3117 92),(R u92 Z3117 92)⟩,(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4752 u22 22) u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1200 24),Z5485,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u113 Z2536 113),Z6618,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3488⟩,⟨⟨Z406,(R Z4936 u126 126),Z406,Z406⟩,⟨Z1496,(R (R (R Z5781 u36 36) u100 100) u109 109),Z1496,Z1496⟩,⟨(R u113 Z2727 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3722⟩,⟨⟨(R u79 Z656 79),(R Z5127 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1923 u109 109),(R Z6076 u70 70),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u49 Z2926 49),(R Z7225 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨Z950,(R (R (R Z5342 u22 22) u36 36) u100 100),Z950,Z950⟩,⟨(R u106 Z2178 106),Z6274,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3203 u46 46),Z7716,(R Z3203 u46 46),(R Z3203 u46 46)⟩,(R (R Z4329 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4361,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z965,(R Z5350 u22 22),Z965,Z965⟩,⟨(R u106 Z2186 106),Z6288,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3251 127),Z7734,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z179,Z4769,Z179,Z179⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5506,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u49 Z2542 49),Z6634,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3496⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4942 u22 22) u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,(R (R (R Z5787 u36 36) u100 100) u126 126),Z1504,Z1504⟩,⟨(R u113 Z2739 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩,⟨⟨Z688,(R (R Z5144 u78 78) u112 112),Z688,Z688⟩,⟨(R u102 Z1956 102),(R Z6092 u70 70),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2943 113),(R Z7245 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4500 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1004 92),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2248,Z6418,Z2248,Z2248⟩,⟨(R u63 Z3268 63),Z7761,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4801,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5653 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2593 u82 82),Z6708,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3550⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4991,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5930,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2798 102),(R Z7042 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3794⟩,⟨⟨(R u79 Z753 79),(R Z5200 u22 22),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2025,Z6162,Z2025,Z2025⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7266 u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,(R Z4106 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4578 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R (R (R Z5414 u22 22) u112 112) u126 126),Z1072,Z1072⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6542,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z7830,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z318 15),(R Z4855 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5711 u36 36) u100 100),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2645,(R Z6762 u82 82),Z2645,Z2645⟩,Z3615⟩,⟨⟨(R u79 Z545 79),(R (R Z5047 u109 109) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5998,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2852 127),Z7126,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3845⟩,⟨⟨(R u79 Z790 79),(R Z5254 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6208 u82 82),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3082,Z7343,Z3082,Z3082⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4714 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5460 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2525 113),Z6580,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3432⟩,⟨⟨Z366,(R (R Z4900 u112 112) u126 126),Z366,Z366⟩,⟨Z1454,(R Z5752 u126 126),Z1454,Z1454⟩,⟨(R Z2696 u100 100),Z6868,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3661⟩,⟨⟨Z606,(R (R Z5086 u22 22) u78 78),Z606,Z606⟩,⟨(R Z1813 u100 100),(R Z6040 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2902,(R Z7185 u82 82),Z2902,Z2902⟩,Z3883⟩,⟨⟨Z922,(R Z5314 u22 22),Z922,Z922⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6250,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u63 Z3140 63),Z7588,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4274 u22 22) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4425,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R (R Z5359 u22 22) u112 112),Z970,Z970⟩,⟨Z2204,Z6310,Z2204,Z2204⟩,⟨(R u127 Z3255 127),Z7740,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z191 u100 100),Z4781,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1247,(R (R Z5598 u36 36) u100 100),Z1247,Z1247⟩,⟨(R u49 Z2546 49),Z6646,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3503⟩,⟨⟨(R u65 Z446 65),(R (R Z4948 u22 22) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1528,(R Z5857 u112 112),Z1528,Z1528⟩,⟨Z2753,(R Z6993 u70 70),Z2753,Z2753⟩,Z3756⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6106,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u113 Z2953 113),(R Z7249 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4060 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4515 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5380 u22 22) u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6428,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3272 63),Z7768,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4810,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5660,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u49 Z2597 49),(R Z6726 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3559⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5004,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R Z1656 u88 88),Z5960,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2815 63),(R Z7048 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3810⟩,⟨⟨Z758,(R (R Z5207 u22 22) u126 126),Z758,Z758⟩,⟨Z2030,(R Z6172 u82 82),Z2030,Z2030⟩,⟨(R u63 Z3036 63),(R Z7271 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4588 u36 36) u100 100) u126 126),Z88,Z88⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5432,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6549,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,Z7852,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4860 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 Z1429 92),(R (R Z5715 u36 36) u100 100),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2658,Z6776,Z2658,Z2658⟩,Z3619⟩,⟨⟨(R u79 Z556 79),(R Z5062 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6008,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2871,Z7132,Z2871,Z2871⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5267 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2102,(R Z6222 u82 82),Z2102,Z2102⟩,⟨(R u92 Z3106 92),Z7355,(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R (R Z4215 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4733 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1187 24),(R (R Z5465 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u113 Z2529 113),Z6594,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨Z397,(R Z4906 u78 78),Z397,Z397⟩,⟨Z1478,(R (R Z5765 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2700,(R (R Z6884 u70 70) u82 82),Z2700,Z2700⟩,Z3686⟩,⟨⟨(R u92 Z611 92),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1871,(R Z6062 u70 70),Z1871,Z1871⟩,⟨(R Z2909 u88 88),(R Z7195 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3982⟩,⟨⟨Z938,(R Z5319 u22 22),Z938,Z938⟩,⟨(R u106 Z2171 106),Z6260,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3182,Z7613,Z3182,Z3182⟩,(R (R Z4300 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4448,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z976 24),(R (R (R Z5363 u22 22) u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2223,Z6328,Z2223,Z2223⟩,⟨(R u127 Z3260 127),Z7746,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4788 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1264 90),Z5606,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2550 49),Z6664,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3510⟩,⟨⟨(R u65 Z452 65),Z4954,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,(R Z5872 u126 126),Z1553,Z1553⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6999 u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3761⟩,⟨⟨(R u79 Z744 79),(R (R Z5187 u78 78) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1978,Z6130,Z1978,Z1978⟩,⟨Z2961,(R Z7254 u82 82),Z2961,Z2961⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1052,(R Z5395 u22 22),Z1052,Z1052⟩,⟨(R (R Z2293 u100 100) u112 112),Z6444,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u127 Z3297 127),Z7789,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4828 u36 36) u100 100),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1366 u28 28),(R (R Z5669 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2622 113),Z6741,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3578⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z5011 u126 126),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5968,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2834 127),Z7058,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3817⟩,⟨⟨(R u15 Z762 15),(R Z5218 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2050,(R Z6184 u82 82),Z2050,Z2050⟩,⟨(R u127 Z3050 127),(R Z7277 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4152 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4638,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5441,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R u49 Z2509 49),Z6562,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3375⟩,⟨⟨(R u79 Z343 79),(R (R Z4865 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z5731 u126 126),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R Z2670 u36 36),Z6841,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3635⟩,⟨⟨Z576,(R (R Z5075 u22 22) u78 78),Z576,Z576⟩,⟨Z1782,Z6022,Z1782,Z1782⟩,⟨(R u24 Z2877 24),(R Z7175 u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3864⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5274 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2113 106),(R Z6227 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u92 Z3113 92),Z7380,(R u92 Z3113 92),(R u92 Z3113 92)⟩,Z4242⟩⟩,⟨⟨⟨Z152,(R (R Z4741 u36 36) u100 100),Z152,Z152⟩,⟨(R u24 Z1191 24),(R (R Z5471 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u113 Z2533 113),Z6608,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3463⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4921 u22 22),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1493,(R (R Z5776 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u49 Z2707 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3706⟩,⟨⟨(R u15 Z621 15),(R (R Z5101 u78 78) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1896 u38 38),(R Z6070 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2917 49),(R Z7218 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3992⟩,⟨⟨Z943,(R (R Z5326 u22 22) u126 126),Z943,Z943⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6268,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3195,Z7696,Z3195,Z3195⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4468 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z983 24),(R Z5370 u22 22),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2238,Z6410,Z2238,Z2238⟩,⟨Z3264,Z7751,Z3264,Z3264⟩⟩,⟨⟨(R u1 Z206 1),(R Z4796 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1271 90),(R (R Z5614 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2570 113),Z6682,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3519⟩,⟨⟨Z470,(R Z4962 u112 112),Z470,Z470⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5890,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2789 102),(R Z7020 u70 70),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3765⟩,⟨⟨(R u79 Z749 79),(R Z5195 u22 22),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2004,Z6144,Z2004,Z2004⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7260 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R Z4084 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4568 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1059,(R (R (R Z5408 u22 22) u109 109) u112 112),Z1059,Z1059⟩,⟨(R Z2318 u46 46),Z6534,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,Z7810,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4839 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 Z1376 92),(R Z5703 u112 112),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2633 113),(R Z6756 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3595⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5017 u36 36) u100 100) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2846 127),Z7119,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩,⟨⟨(R u15 Z766 15),(R Z5243 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2059 102),(R Z6200 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3062 127),(R Z7290 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4190 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4686,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z5450 u112 112),Z1167,Z1167⟩,⟨(R u49 Z2515 49),Z6570,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3413⟩,⟨⟨Z354,Z4880,Z354,Z354⟩,⟨(R u92 Z1438 92),(R Z5748 u112 112),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2684,Z6847,Z2684,Z2684⟩,Z3642⟩,⟨⟨(R u92 Z599 92),(R (R Z5082 u22 22) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1789 u36 36),(R Z6032 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2888,(R Z7180 u82 82),Z2888,Z2888⟩,Z3874⟩,⟨⟨(R Z887 u22 22),(R Z5299 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6234,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3118,Z7439,Z3118,Z3118⟩,(R Z4262 u22 22)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4756 u78 78),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1201 24),(R Z5487 u126 126),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 Z2537 113),Z6620,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3489⟩,⟨⟨(R u1 Z411 1),(R Z4937 u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1497,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2731 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3724⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5128 u36 36) u78 78) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1951 102),(R Z6080 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2929 49),(R Z7238 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z960,(R Z5344 u22 22),Z960,Z960⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6276,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3247 63),Z7717,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4330 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4363,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,(R (R Z5351 u22 22) u126 126),Z966,Z966⟩,⟨Z2189,Z6290,Z2189,Z2189⟩,⟨(R u127 Z3252 127),Z7735,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z184,Z4773,Z184,Z184⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z5507 u126 126),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R u49 Z2543 49),Z6636,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨(R u65 Z434 65),(R Z4944 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,(R Z5824 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2743 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3737⟩,⟨⟨(R Z694 u46 46),(R Z5145 u78 78),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z6100 u70 70),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u113 Z2946 113),(R Z7246 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4512 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1005 92),(R (R (R (R Z5377 u22 22) u36 36) u100 100) u109 109),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2249,Z6420,Z2249,Z2249⟩,⟨(R u63 Z3269 63),Z7762,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4802,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1324 90),Z5655,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2594,Z6712,Z2594,Z2594⟩,Z3551⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4992 u36 36) u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1606,Z5950,Z1606,Z1606⟩,⟨(R Z2801 u126 126),(R Z7043 u82 82),(R Z2801 u126 126),(R Z2801 u126 126)⟩,Z3797⟩,⟨⟨(R u79 Z754 79),(R (R Z5204 u22 22) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2027,Z6164,Z2027,Z2027⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z7267 u82 82),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4579 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1074,(R Z5415 u22 22),Z1074,Z1074⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6544,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z7832,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z320 15),Z4856,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R (R Z5712 u36 36) u100 100) u109 109),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2647,(R Z6763 u82 82),Z2647,Z2647⟩,Z3616⟩,⟨⟨(R u79 Z550 79),(R Z5049 u109 109),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6000,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2855,Z7128,Z2855,Z2855⟩,Z3847⟩,⟨⟨(R u79 Z792 79),(R (R Z5258 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2083,(R Z6212 u82 82),Z2083,Z2083⟩,⟨Z3085,Z7348,Z3085,Z3085⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4720 u112 112) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),Z5461,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2526 113),Z6584,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3434⟩,⟨⟨(R u24 Z369 24),Z4901,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1469,(R (R Z5762 u36 36) u100 100),Z1469,Z1469⟩,⟨(R Z2697 u100 100),Z6875,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3663⟩,⟨⟨(R u92 Z607 92),(R (R (R Z5087 u22 22) u78 78) u126 126),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1814 u100 100),(R Z6042 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2906,(R Z7186 u82 82),Z2906,Z2906⟩,Z3885⟩,⟨⟨Z926,(R Z5315 u22 22),Z926,Z926⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6252,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3163 127),Z7590,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R (R Z4276 u22 22) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4427,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z971 24),(R Z5360 u22 22),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2212,Z6312,Z2212,Z2212⟩,⟨(R u127 Z3257 127),Z7741,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4784 u22 22),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1259 u26 26),Z5602,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2547 49),Z6648,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u65 Z447 65),(R Z4949 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1531 90),(R (R Z5864 u109 109) u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2775 u22 22),(R Z6994 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3758⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6108,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u113 Z2955 113),(R Z7250 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4061⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4516 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R (R (R Z5381 u22 22) u36 36) u100 100) u126 126),Z1023,Z1023⟩,⟨(R u106 Z2271 106),Z6432,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3273 63),Z7771,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4811,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5661,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2598 49),(R Z6731 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3561⟩,⟨⟨(R u90 Z499 90),(R Z5008 u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1659,(R Z5962 u82 82),Z1659,Z1659⟩,⟨(R u63 Z2821 63),(R Z7050 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3811⟩,⟨⟨(R u15 Z759 15),Z5210,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2038,(R Z6174 u82 82),Z2038,Z2038⟩,⟨(R u63 Z3037 63),(R Z7273 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4126 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4628,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5433 u36 36) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2477 u46 46),Z6552,(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3355⟩,⟨⟨(R u79 Z335 79),(R (R Z4862 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R (R Z5716 u36 36) u100 100) u126 126),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2665,Z6811,Z2665,Z2665⟩,Z3620⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5063 u36 36) u78 78) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6012,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u24 Z2872 24),Z7135,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5269 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2107 u42 42),(R Z6224 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u92 Z3107 92),Z7357,(R u92 Z3107 92),(R u92 Z3107 92)⟩,(R (R Z4216 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,(R Z4735 u22 22),Z139,Z139⟩,⟨(R u24 Z1188 24),(R (R Z5467 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u113 Z2530 113),Z6596,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4910 u78 78),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1481,(R (R Z5766 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u49 Z2701 49),(R Z6890 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3690⟩,⟨⟨Z613,(R Z5094 u78 78),Z613,Z613⟩,⟨Z1886,(R Z6064 u70 70),Z1886,Z1886⟩,⟨(R Z2910 u88 88),(R Z7197 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z3986 u22 22)⟩,⟨⟨Z939,(R (R Z5323 u22 22) u112 112),Z939,Z939⟩,⟨(R u106 Z2172 106),Z6262,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3184,Z7690,Z3184,Z3184⟩,(R Z4304 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4452 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z977 24),(R Z5365 u22 22),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2224,Z6332,Z2224,Z2224⟩,⟨(R u127 Z3261 127),Z7747,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1265 90),(R Z5607 u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2551 49),Z6668,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3512⟩,⟨⟨Z455,Z4955,Z455,Z455⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5874,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7009 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3762⟩,⟨⟨(R u79 Z745 79),(R Z5190 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1998,Z6132,Z1998,Z1998⟩,⟨Z2965,(R Z7255 u82 82),Z2965,Z2965⟩,Z4077⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4551 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,(R (R Z5396 u22 22) u126 126),Z1053,Z1053⟩,⟨Z2312,Z6448,Z2312,Z2312⟩,⟨(R u127 Z3299 127),Z7798,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z300,(R Z4834 u112 112),Z300,Z300⟩,⟨(R u92 Z1369 92),(R (R (R Z5671 u36 36) u100 100) u126 126),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2623 113),(R Z6748 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3579⟩,⟨⟨Z512,(R (R Z5013 u36 36) u100 100),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5970,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2837 127),Z7065,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3823⟩,⟨⟨(R u15 Z763 15),Z5219,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6194 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R Z7284 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4644,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1129,(R Z5442 u126 126),Z1129,Z1129⟩,⟨(R u49 Z2510 49),Z6564,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3378⟩,⟨⟨(R u79 Z344 79),(R (R Z4866 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5739 u112 112),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R Z2671 u36 36),Z6842,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3637⟩,⟨⟨Z580,(R (R Z5076 u22 22) u78 78),Z580,Z580⟩,⟨Z1783,Z6024,Z1783,Z1783⟩,⟨(R u24 Z2878 24),(R Z7177 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5275 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2119 106),(R Z6228 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u92 Z3115 92),Z7389,(R u92 Z3115 92),(R u92 Z3115 92)⟩,(R Z4252 u126 126)⟩⟩,⟨⟨⟨Z158,(R Z4747 u112 112),Z158,Z158⟩,⟨(R u24 Z1192 24),(R (R (R Z5472 u36 36) u100 100) u126 126),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u113 Z2534 113),Z6610,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R Z404 u88 88),(R (R Z4927 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1494,(R (R Z5777 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2717 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3716⟩,⟨⟨(R u15 Z622 15),(R Z5116 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1900 102),(R Z6072 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2920 49),(R Z7220 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4000⟩,⟨⟨Z948,(R Z5340 u22 22),Z948,Z948⟩,⟨(R u106 Z2176 106),Z6270,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3200 u46 46),Z7713,(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4476 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R Z5371 u22 22),Z986,Z986⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨(R u63 Z3265 63),Z7752,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4797 u22 22),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R Z5639 u112 112),Z1287,Z1287⟩,⟨(R u113 Z2572 113),Z6684,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3545⟩,⟨⟨(R Z481 u42 42),Z4963,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5891,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2791 102),(R Z7029 u70 70),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3773⟩,⟨⟨(R u79 Z750 79),(R Z5196 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2009,Z6148,Z2009,Z2009⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7262 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4572 u36 36) u100 100) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R (R Z5409 u22 22) u109 109),Z1064,Z1064⟩,⟨(R Z2319 u46 46),Z6536,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3320,Z7811,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z314 15),(R Z4845 u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1393,Z5705,Z1393,Z1393⟩,⟨(R u113 Z2634 113),(R Z6757 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3596⟩,⟨⟨(R u15 Z519 15),(R (R Z5018 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5992,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2847 127),Z7120,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩,⟨⟨(R u15 Z767 15),(R Z5246 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z2060 102),(R Z6202 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3063 127),(R Z7291 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4191 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,Z5452,Z1168,Z1168⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3417⟩,⟨⟨(R u24 Z356 24),(R Z4895 u109 109),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u92 Z1445 92),(R (R Z5749 u112 112) u126 126),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2686,Z6858,Z2686,Z2686⟩,Z3644⟩,⟨⟨Z600,(R (R (R Z5083 u22 22) u78 78) u109 109),Z600,Z600⟩,⟨Z1808,(R (R Z6034 u70 70) u82 82),Z1808,Z1808⟩,⟨Z2896,(R Z7181 u82 82),Z2896,Z2896⟩,Z3875⟩,⟨⟨(R Z888 u26 26),(R Z5307 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u106 Z2164 106),Z6236,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3124,Z7448,Z3124,Z3124⟩,(R Z4264 u22 22)⟩⟩,⟨⟨⟨Z172,(R Z4757 u78 78),Z172,Z172⟩,⟨(R u24 Z1202 24),(R Z5503 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u113 Z2538 113),Z6628,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3491⟩,⟨⟨(R u1 Z414 1),(R Z4939 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R (R (R Z5784 u36 36) u100 100) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2732 113),(R (R Z6910 u70 70) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3729⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z5135 u78 78),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z6082 u70 70),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u49 Z2930 49),(R Z7240 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4018⟩,⟨⟨Z961,(R Z5346 u22 22),Z961,Z961⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6282,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u127 Z3248 127),Z7724,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4331 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R Z5352 u22 22),Z967,Z967⟩,⟨Z2191,Z6292,Z2191,Z2191⟩,⟨(R u127 Z3253 127),Z7736,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4774 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5508 u126 126),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u49 Z2544 49),Z6642,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3500⟩,⟨⟨(R u65 Z437 65),(R Z4946 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,Z5826,Z1516,Z1516⟩,⟨(R u113 Z2744 113),(R Z6929 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨(R Z695 u46 46),(R Z5146 u78 78),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z6102 u82 82),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u113 Z2947 113),(R Z7247 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4513 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,(R (R (R (R Z5378 u22 22) u36 36) u100 100) u112 112),Z1006,Z1006⟩,⟨Z2252,Z6422,Z2252,Z2252⟩,⟨(R u63 Z3270 63),Z7766,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4803 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5658 u109 109),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2595 49),(R Z6713 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3553⟩,⟨⟨(R u90 Z488 90),(R Z4997 u109 109),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1629 u28 28),(R Z5954 u70 70),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2806,(R Z7045 u82 82),Z2806,Z2806⟩,Z3799⟩,⟨⟨(R u79 Z755 79),(R Z5205 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2028,Z6168,Z2028,Z2028⟩,⟨(R u63 Z3024 63),(R Z7269 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4580 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R (R Z5416 u22 22) u126 126),Z1075,Z1075⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6546,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7846,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z328 79),Z4857,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 Z1425 92),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2652,Z6772,Z2652,Z2652⟩,Z3617⟩,⟨⟨(R u79 Z551 79),Z5054,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6002,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2859,Z7129,Z2859,Z2859⟩,Z3848⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R Z5264 u112 112),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z2095,(R Z6214 u82 82),Z2095,Z2095⟩,⟨(R Z3094 u28 28),Z7350,(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R (R Z4213 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4721,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),Z5462,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2527 113),Z6590,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3437⟩,⟨⟨(R u24 Z372 24),(R Z4902 u126 126),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1470,(R (R (R Z5763 u36 36) u100 100) u109 109),Z1470,Z1470⟩,⟨(R Z2698 u100 100),Z6876,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3680⟩,⟨⟨(R u92 Z608 92),(R Z5090 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1815 u100 100),(R Z6050 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2907 u88 88),(R Z7187 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3886⟩,⟨⟨Z934,(R Z5316 u22 22),Z934,Z934⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6254,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3165 127),Z7592,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4292 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4432 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R Z5361 u22 22),Z973,Z973⟩,⟨Z2214,Z6314,Z2214,Z2214⟩,⟨(R u127 Z3258 127),Z7742,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4786 u22 22),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1260 u26 26),(R Z5604 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2548 49),Z6652,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3508⟩,⟨⟨(R u65 Z449 65),(R Z4950 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1537 90),(R Z5869 u112 112),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6996 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3759⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6112,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u113 Z2956 113),(R Z7251 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4063⟩⟩,⟨⟨⟨Z35,(R Z4538 u112 112),Z35,Z35⟩,⟨(R Z1046 u22 22),(R (R Z5393 u22 22) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2272 106),Z6440,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u63 Z3274 63),Z7777,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4812 u126 126),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1341,(R Z5662 u126 126),Z1341,Z1341⟩,⟨(R u49 Z2610 49),Z6737,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨(R u106 Z500 106),Z5009,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7051 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3813⟩,⟨⟨(R u15 Z760 15),Z5211,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2039,(R Z6176 u82 82),Z2039,Z2039⟩,⟨(R u127 Z3045 127),(R Z7275 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4128 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4634 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5439 u112 112),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2478 u46 46),Z6558,(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3357⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4863 u36 36) u100 100) u109 109),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z5728 u112 112),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2668 u36 36),Z6834,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3632⟩,⟨⟨Z565,(R (R Z5069 u78 78) u112 112),Z565,Z565⟩,⟨(R u106 Z1758 106),Z6018,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u24 Z2874 24),Z7153,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5271 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2108 u42 42),(R Z6225 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3111,Z7359,Z3111,Z3111⟩,(R Z4236 u109 109)⟩⟩,⟨⟨⟨Z141,Z4736,Z141,Z141⟩,⟨(R u24 Z1189 24),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u113 Z2531 113),Z6600,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨(R Z401 u70 70),(R (R (R Z4911 u36 36) u78 78) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1482,(R (R (R Z5767 u36 36) u100 100) u126 126),Z1482,Z1482⟩,⟨(R u49 Z2705 49),(R Z6891 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3694⟩,⟨⟨(R u15 Z619 15),(R (R Z5098 u78 78) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1893 u38 38),(R Z6066 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2911 u88 88),(R Z7200 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩,(R Z3987 u22 22)⟩,⟨⟨Z940,(R Z5324 u22 22),Z940,Z940⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6264,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3188,Z7692,Z3188,Z3188⟩,(R Z4306 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4456 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R Z5367 u22 22),Z980,Z980⟩,⟨Z2236,Z6338,Z2236,Z2236⟩,⟨(R u127 Z3262 127),Z7748,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4791 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1267 90),(R (R Z5611 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2568 113),Z6672,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3514⟩,⟨⟨Z459,(R (R Z4956 u36 36) u100 100),Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5882,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2782 102),(R Z7017 u70 70),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3763⟩,⟨⟨(R u79 Z746 79),(R (R Z5191 u78 78) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2001,Z6136,Z2001,Z2001⟩,⟨Z2966,(R Z7256 u82 82),Z2966,Z2966⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4557 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1057,(R (R Z5404 u22 22) u112 112),Z1057,Z1057⟩,⟨Z2315,Z6494,Z2315,Z2315⟩,⟨(R (R Z3316 u112 112) u126 126),Z7800,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u15 Z305 15),Z4835,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 Z1370 92),(R (R Z5698 u109 109) u112 112),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2624 113),(R Z6753 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩,⟨⟨(R u15 Z513 15),(R (R Z5015 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2840 127),Z7071,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3828⟩,⟨⟨(R u15 Z764 15),Z5236,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6196 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),(R Z7285 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4648 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1130 24),Z5443,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u49 Z2511 49),Z6566,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3380⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5744 u109 109),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2678,Z6843,Z2678,Z2678⟩,Z3639⟩,⟨⟨(R Z588 u28 28),(R (R Z5077 u22 22) u78 78),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1786 u36 36),Z6028,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2880,(R Z7178 u82 82),Z2880,Z2880⟩,Z3868⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5276 u36 36) u100 100) u126 126),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2125,(R Z6230 u82 82),Z2125,Z2125⟩,⟨(R u92 Z3116 92),Z7390,(R u92 Z3116 92),(R u92 Z3116 92)⟩,(R Z4254 u22 22)⟩⟩,⟨⟨⟨Z162,Z4748,Z162,Z162⟩,⟨(R u24 Z1199 24),(R Z5484 u112 112),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u113 Z2535 113),Z6612,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4933 u112 112),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1495,(R (R (R (R Z5779 u36 36) u100 100) u109 109) u112 112),Z1495,Z1495⟩,⟨(R u49 Z2719 49),(R (R Z6906 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3719⟩,⟨⟨(R u15 Z634 15),(R Z5124 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1901 102),(R Z6074 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),(R Z7224 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4006⟩,⟨⟨Z949,(R Z5341 u22 22),Z949,Z949⟩,⟨(R u106 Z2177 106),Z6272,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3201 u46 46),Z7715,(R Z3201 u46 46),(R Z3201 u46 46)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4484,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z989 24),(R (R Z5372 u22 22) u126 126),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R u63 Z3266 63),Z7753,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4798 u22 22) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5647 u112 112),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u113 Z2573 113),Z6702,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3546⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4964,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5915,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2792,(R Z7030 u70 70),Z2792,Z2792⟩,Z3774⟩,⟨⟨(R u79 Z751 79),(R Z5197 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2015,Z6152,Z2015,Z2015⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7263 u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R (R Z5412 u22 22) u112 112),Z1070,Z1070⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨Z3322,Z7825,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4849 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5706 u126 126),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2635 113),(R Z6759 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨(R u15 Z531 15),(R (R Z5019 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R u127 Z2849 127),Z7121,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨(R u15 Z768 15),Z5247,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2066,(R Z6204 u82 82),Z2066,Z2066⟩,⟨Z3071,(R Z7292 u82 82),Z3071,Z3071⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4704 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R Z5453 u126 126),Z1174,Z1174⟩,⟨(R u49 Z2519 49),Z6574,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3418⟩,⟨⟨(R u24 Z359 24),(R Z4898 u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨Z2691,Z6864,Z2691,Z2691⟩,Z3649⟩,⟨⟨(R u92 Z601 92),(R (R (R Z5084 u22 22) u78 78) u112 112),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z1809,(R (R Z6036 u70 70) u82 82),Z1809,Z1809⟩,⟨Z2897,(R Z7182 u82 82),Z2897,Z2897⟩,Z3880⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5308 u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u106 Z2165 106),Z6242,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3127 63),Z7469,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4270 u22 22)⟩⟩,⟨⟨⟨Z173,(R (R (R Z4758 u36 36) u78 78) u100 100),Z173,Z173⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5504 u112 112),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u113 Z2540 113),Z6632,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3493⟩,⟨⟨(R u1 Z415 1),(R Z4940 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126),Z1500,Z1500⟩,⟨(R u113 Z2733 113),(R (R Z6912 u70 70) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3730⟩,⟨⟨Z676,(R (R (R Z5138 u36 36) u78 78) u100 100),Z676,Z676⟩,⟨(R u102 Z1953 102),(R Z6084 u70 70),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u49 Z2932 49),(R Z7241 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4028⟩,⟨⟨Z962,(R (R Z5348 u22 22) u112 112),Z962,Z962⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6284,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3249 127),Z7725,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4332 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24967 ok24967)
