import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 778273) (lf 8043645190834743672856) (lf 778273) (lf 778273)) (node (lf 47834057990151) (lf 1062968266563772504) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757368004648) (lf 7969939285930133831716) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9740061028098951421956) (lf 1116999920441557020) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3825541159) (lf 9150404808059149271080) (lf 3825541159) (lf 3825541159)) (node (lf 13893157006) (lf 7305577262904345001996) (lf 13893157006) (lf 13893157006)) (node (lf 66528306077785) (lf 7453331375972059414570) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 720655664502898824) (lf 138552693776508) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7583834159) (lf 7600923351756606799930) (lf 7583834159) (lf 7583834159)) (node (lf 118761685926086) (lf 9002857861673805905932) (lf 118761685926086) (lf 118761685926086)) (node (lf 3260685) (lf 134148203872312) (lf 3260685) (lf 3260685))) (node (node (lf 48932092911641) (lf 8264979093723850162192) (lf 48932092911641) (lf 48932092911641)) (node (lf 11511308769138242289688) (lf 9298276037806919712880) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14832803997) (lf 8117513229723985657876) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 1099008059235991632) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 119859854393379) (lf 1204359) (lf 1204359)) (node (lf 6509830173) (lf 9298140881439586730008) (lf 6509830173) (lf 6509830173)) (node (lf 118760544960648) (lf 630578721601978376) (lf 118760544960648) (lf 118760544960648)) (node (lf 16980484325) (lf 801731996895559718) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033271307) (lf 1116999921649516590) (lf 5033271307) (lf 5033271307)) (node (lf 11342758052) (lf 1080980470076669992) (lf 11342758052) (lf 11342758052)) (node (lf 102158438020456222074355730) (lf 738667310071709708) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329235005) (lf 1062942977796210730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 1135039058432458864) (lf 12013756563) (lf 12013756563)) (node (lf 11289920813158002606098) (lf 1135023667215827008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272279) (lf 972854492306014220) (lf 15101272279) (lf 15101272279)) (node (lf 3359007) (lf 7748515319844572790844) (lf 3359007) (lf 3359007))) (node (node (lf 972865490711117960) (lf 9150512881256066826256) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738222026781) (lf 846766894127480868) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 7231889378995314442276) (lf 876645) (lf 876645)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 1080953530431176720) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 954863187030097948) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314800843) (lf 7231889363602151653384) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 7748479278952925855782) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 1008913531397734458) (lf 10537246859) (lf 10537246859)) (node (lf 499755) (lf 8855274920576303972398) (lf 499755) (lf 499755)) (node (lf 121510599237843) (lf 765688907835981836) (lf 121510599237843) (lf 121510599237843)) (node (lf 1007735) (lf 7969876243231931924530) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670547) (lf 8043483056850111528976) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443138213) (lf 8855401038958056620110) (lf 16443138213) (lf 16443138213)) (node (lf 51133398212635) (lf 747678908983590932) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244337) (lf 8707809062073997606972) (lf 3244337) (lf 3244337))) (node (node (lf 33537051025429) (lf 9298275985030361579536) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091037) (lf 103360468844600) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 909817289648832548) (lf 1925283) (lf 1925283)) (lf 3277149))) (node (node (node (lf 2617319431) (lf 1116999920173121560) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 1135023664799907868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137682572) (lf 9002857859474782650376) (lf 129757137682572) (lf 129757137682572)) (node (lf 16712114419) (lf 1062940778773151782) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222795) (lf 116562058305614) (lf 11745222795) (lf 11745222795)) (node (lf 7315365901) (lf 7084387493895012302902) (lf 7315365901) (lf 7315365901)) (node (lf 9003002018649834406084) (lf 76971183112204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 1098981670956531768) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 9297915697060171284496) (lf 5838921751) (lf 5838921751)) (node (lf 100617260679318) (lf 1117015867118256224) (lf 100617260679318) (lf 100617260679318)) (node (lf 1567305453124927516) (lf 81370840236052) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3391803) (lf 9002983993249698086980) (lf 3391803) (lf 3391803))) (node (node (lf 121506840682645) (lf 9150341748868272947224) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 1098986069003329604) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 8707709969688055742500) (lf 15906676933) (lf 15906676933)) (lf 3309929)))) (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 86441664369572614215221262) (lf 9298023787849274884120) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430101703) (lf 1099008059235991647) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 972867686445547556) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122371432581) (lf 878307491728326696) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 7600923341861002149928) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 8117234002149041668108) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872496543863466033208) (lf 846770195413827626) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87970662154376) (lf 1008923977362178134) (lf 87970662154376) (lf 87970662154376)) (node (lf 925737) (lf 8855301948771138011194) (lf 925737) (lf 925737)) (node (lf 118211594469526) (lf 8707745985290935238668) (lf 118211594469526) (lf 118211594469526)) (node (lf 3195157) (lf 118754235842616) (lf 3195157) (lf 3195157))) (node (node (lf 84628054252200188107210772) (lf 954868683783012368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624059232307) (lf 909801897895477256) (lf 67624059232307) (lf 67624059232307)) (node (lf 794719) (lf 1062930883168501780) (lf 794719) (lf 794719)) (node (lf 3342663) (lf 1098997064119681112) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 878287698908119056) (lf 1597579) (lf 1597579)) (node (lf 6509830161) (lf 9150666008041444212760) (lf 6509830161) (lf 6509830161)) (node (lf 14497120392) (lf 6936642379230459625480) (lf 14497120392) (lf 14497120392)) (node (lf 7449960527) (lf 882796790993584166) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 116561320263734) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 8265105207707556298792) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 738667311682322444) (lf 133605361361107) (lf 133605361361107)) (node (lf 14020088513050138345532) (lf 9002983978956046925866) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 8855446067257749012544) (lf 16308953267) (lf 16308953267)) (node (lf 15101272277) (lf 1062926485121990668) (lf 15101272277) (lf 15101272277)) (node (lf 3178789) (lf 8707746011679214305340) (lf 3178789) (lf 3178789))) (node (node (lf 3959644171) (lf 1117009265485086736) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 972867685371600932) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 7969759141945038684196) (lf 942187) (lf 942187)) (lf 3277139))) (node (node (node (lf 11074084997) (lf 1135014318145765392) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 9150422815860589019164) (lf 1351843) (lf 1351843)) (node (lf 15906463941) (lf 9002776794681489833992) (lf 15906463941) (lf 15906463941)) (node (lf 8255332435) (lf 8707709970787567370278) (lf 8255332435) (lf 8255332435))) (node (node (lf 702640716170477700) (lf 927848738507571264) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2885984269) (lf 8265006131814288850990) (lf 2885984269) (lf 2885984269)) (node (lf 121510330785989) (lf 8707628891700623392780) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093861976347205419070) (lf 972875383026942002) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 10268876933) (lf 9297861653864642740240) (lf 10268876933) (lf 10268876933)) (node (lf 16443220117) (lf 8855419053356566134862) (lf 16443220117) (lf 16443220117)) (node (lf 120410684874907) (lf 7969759133148945661972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195187) (lf 990895279094595644) (lf 3195187) (lf 3195187))) (node (node (lf 51131384569877) (lf 8043483061248158040088) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 6980100152) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 990882084149461028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 878304192388087836) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 9298239962830412316700) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 74773770665992) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114405) (lf 846770192461004842) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 981897981551394894) (lf 13892968591) (lf 13892968591)) (node (lf 7449468967) (lf 954868686333149238) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 76972793724940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3285391) (lf 1062957271447273528) (lf 3285391) (lf 3285391))) (node (node (lf 14429659287) (lf 7895990169053459496976) (lf 14429659287) (lf 14429659287)) (node (lf 100617260679318) (lf 1135043459767304312) (lf 100617260679318) (lf 100617260679318)) (node (lf 139103322218715) (lf 7453331363877431509012) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375425) (lf 1098986069003403332) (lf 3375425) (lf 3375425))) (node (node (lf 103914386137229) (lf 8043564126041450856472) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1062958370959122502) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 882795693897973796) (lf 15369543845) (lf 15369543845)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 1269911) (lf 1008922874964869144) (lf 1269911) (lf 1269911)) (node (lf 14430036103) (lf 6567671468958578475016) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 8707854084876131860516) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268778629) (lf 1116999921246863400) (lf 10268778629) (lf 10268778629)) (node (lf 57728185999397) (lf 8265006128515753967656) (lf 57728185999397) (lf 57728185999397)) (node (lf 1513271052884099088) (lf 6125057699778824273932) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389615731) (lf 882798992432857130) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 1008926176385433690) (lf 5570207763) (lf 5570207763)) (node (lf 4362412049) (lf 8043708263219759530048) (lf 4362412049) (lf 4362412049)) (node (lf 66526426882073) (lf 9002902897670079692812) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375385) (lf 1062970465587003448) (lf 3375385) (lf 3375385))) (node (node (lf 119307280507017) (lf 8855301925681393827856) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916399583387) (lf 1098953083654496264) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 747687701855387684) (lf 1843297) (lf 1843297)) (lf 3260747))) (node (node (node (lf 872488965) (lf 837759150552727568) (lf 872488965) (lf 872488965)) (node (lf 12953329821) (lf 7084306414808068325404) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 738665109437841416) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 990883183661088806) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 1116999922186387510) (lf 11476885643) (lf 11476885643)) (node (lf 129204361715851) (lf 8855446054063609479208) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 6936723446222775697420) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980484317) (lf 9003074050948594499626) (lf 16980484317) (lf 16980484317))) (node (node (lf 1243008891927830546) (lf 8264825971336519286800) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 102816619585683) (lf 9298276011418640646208) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950553) (lf 738671706507608084) (lf 16711950553) (lf 16711950553)) (node (lf 3326245) (lf 7969903270327254335548) (lf 3326245) (lf 3326245))) (node (node (lf 12550643867) (lf 8855401004873196158992) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 1098968476817285156) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 9002776810074652622884) (lf 1990885) (lf 1990885)) (lf 3490135))) (node (node (node (lf 13221601413) (lf 878301993096364056) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 8855301932278463594524) (lf 1351717) (lf 1351717)) (node (lf 15906463885) (lf 74772159856648) (lf 15906463885) (lf 15906463885)) (node (lf 16443662515) (lf 8707745999584586399782) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 981891934036115520) (lf 5301739535) (lf 5301739535)) (node (lf 499749) (lf 8855364992568851546158) (lf 499749) (lf 499749)) (node (lf 134704470319253) (lf 7231925394598193938444) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072769) (lf 882808885621522488) (lf 2072769) (lf 2072769))) (node (node (lf 117108525670533) (lf 7084306408210998558736) (lf 117108525670533) (lf 117108525670533)) (node (lf 134153036513428) (lf 9150666037728258162766) (lf 134153036513428) (lf 134153036513428)) (node (lf 120960977551514) (lf 9002776801278559600660) (lf 120960977551514) (lf 120960977551514)) (node (lf 3506487) (lf 9003074060844199149628) (lf 3506487) (lf 3506487))) (node (node (lf 85837127663781805736280084) (lf 9297861658262689251352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 1062952873400983612) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 7231970443788607258660) (lf 7047258181) (lf 7047258181)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 116561320050716) (lf 11208351879) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 954858789788827688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197556295) (lf 9003001974662858768392) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298276040563618513108) (lf 93463857528874) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140957193) (lf 1117005970372755534) (lf 1140957193) (lf 1140957193)) (node (lf 11745444006) (lf 9150449851752004452406) (lf 11745444006) (lf 11745444006)) (node (lf 65426781003799) (lf 7305757406889440149516) (lf 65426781003799) (lf 65426781003799)) (node (lf 3383707) (lf 972888576092618808) (lf 3383707) (lf 3383707))) (node (node (lf 14429642887) (lf 9150368766067990708240) (lf 14429642887) (lf 14429642887)) (node (lf 31339772715033) (lf 8855446079352376918102) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 846758100785922068) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522881) (lf 1098989367538090058) (lf 3522881) (lf 3522881))) (node (node (lf 8117288054694580748428) (lf 6863008534118911098904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 990902975072010314) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 7969903257133114802212) (lf 7047274567) (lf 7047274567)) (lf 3195253)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 8855401009271242670104) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 7305541231908302716936) (lf 13356277897) (lf 13356277897)) (node (lf 13429788193594314408036) (lf 6936741474914936373286) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11342585993) (lf 116561320198190) (lf 11342585993) (lf 11342585993)) (node (lf 7046766601) (lf 8265069178910537269288) (lf 7046766601) (lf 7046766601)) (node (lf 63228026216531) (lf 6936714439023520940044) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255135803) (lf 8707755008982864412714) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 1080987068958376032) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161132302352) (lf 981901279884951616) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 123709622509781) (lf 76972793921548) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375389) (lf 1099008059235991608) (lf 3375389) (lf 3375389))) (node (node (lf 720660063086346376) (lf 7896134284241535614992) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103366643761306) (lf 76972794044428) (lf 103366643761306) (lf 103366643761306)) (node (lf 12986944728738600452128) (lf 747687705076613156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 927848735286345744) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 9297915703657241051164) (lf 15100813465) (lf 15100813465)) (node (lf 15772278987) (lf 6936723444023752441864) (lf 15772278987) (lf 15772278987)) (node (lf 7584194641) (lf 7231970444888118886438) (lf 7584194641) (lf 7584194641))) (node (node (lf 1946296333) (lf 116560716128314) (lf 1946296333) (lf 1946296333)) (node (lf 1053937981793255562) (lf 7084369475098456277038) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043744303020015894674) (lf 765688906225369100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664527037) (lf 97863514652722) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86321931657363) (lf 6198808649475800924176) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685041829) (lf 1080980472626806862) (lf 12685041829) (lf 12685041829)) (node (lf 1794139) (lf 738671709728833556) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 972880879511273532) (lf 3309863) (lf 3309863))) (node (node (lf 12550627467) (lf 8855446040869469945872) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 846770194809847850) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 801730900605157412) (lf 1990887) (lf 1990887)) (lf 3293529))) (node (node (node (lf 7231862348606289805445) (lf 116561320017944) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026913085091496068) (lf 7896134290838605381660) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611341) (lf 846751502105542664) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867123) (lf 8117540261217354580006) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 1080971125838446656) (lf 9731956875) (lf 9731956875)) (node (lf 892989) (lf 8855419035764380090414) (lf 892989) (lf 892989)) (node (lf 119311307415701) (lf 846753699786588172) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974497) (lf 972880879511109688) (lf 1974497) (lf 1974497))) (node (node (lf 1237015) (lf 8043537100045640073232) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 1117010369560117334) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 846758097833099284) (lf 53332555816989) (lf 53332555816989)) (node (lf 3277113) (lf 107759119499332) (lf 3277113) (lf 3277113))) (node (node (lf 121506572230805) (lf 954855490180153368) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 972885278027612228) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 7748479277853414228004) (lf 7315693605) (lf 7315693605)) (lf 3178857))) (node (node (node (lf 1122313) (lf 1008913529384468508) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 9150368779262130241576) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 6272559594774731063308) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 93465468141610) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 123159530987616) (lf 5436088337) (lf 5436088337)) (node (lf 532527) (lf 1135023666544738358) (lf 532527) (lf 532527)) (node (lf 119311441748167) (lf 7969840193544191967244) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 118753162035256) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846103) (lf 8264961079325340647440) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524816023593) (lf 9298239994716249522262) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218709) (lf 8707745989688981749780) (lf 139103322218709) (lf 139103322218709)) (node (lf 3227973) (lf 1062968266563715152) (lf 3227973) (lf 3227973))) (node (node (lf 8117414157133615890572) (lf 9150404799263056248856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613957) (lf 1062964968028889170) (lf 1613957) (lf 1613957)) (node (lf 15503769766) (lf 972867685371740196) (lf 15503769766) (lf 15503769766)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 221207) (lf 8265006119719660945432) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 129749620686943) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044840) (lf 945846088681275428) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 92918464454791) (lf 1135014318951071772) (lf 92918464454791) (lf 92918464454791)) (node (lf 2751782921) (lf 7084387486198430908456) (lf 2751782921) (lf 2751782921)) (node (lf 113813011087502) (lf 7453151215494289850380) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528306077753) (lf 846770193803214890) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724123619464) (lf 981902377450422358) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583686673) (lf 954868686601584698) (lf 7583686673) (lf 7583686673)) (node (lf 972895731106496662) (lf 7453367388276404027404) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326221) (lf 972892974139195448) (lf 3326221) (lf 3326221))) (node (node (lf 48932092846089) (lf 8855274904083629555728) (lf 48932092846089) (lf 48932092846089)) (node (lf 1531963) (lf 630578720997998600) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 972858890352525332) (lf 139103053717661) (lf 139103053717661)) (node (lf 3211591) (lf 1098993765584797778) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 123158389325859) (lf 1597575) (lf 1597575)) (node (lf 2214797329) (lf 8855446045267516456984) (lf 2214797329) (lf 2214797329)) (node (lf 13289160840) (lf 8707493781512778776584) (lf 13289160840) (lf 13289160840)) (node (lf 1135039063399416036) (lf 7969795171841569341478) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 1135014320159031342) (lf 5033517067) (lf 5033517067)) (node (lf 92919873962120) (lf 1117009267095699496) (lf 92919873962120) (lf 92919873962120)) (node (lf 120410953392339) (lf 7748371178268217606156) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020088513050675347548) (lf 8117540263416377835562) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161240211) (lf 1135043458626453624) (lf 14161240211) (lf 14161240211)) (node (lf 11289920815357025861650) (lf 8043744292016778559552) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709622509721) (lf 8707836057283482812428) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440927) (lf 7969876248729490063420) (lf 3440927) (lf 3440927))) (node (node (lf 1269787) (lf 981901276663726096) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 846766896274964516) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 7305676355290286866468) (lf 942181) (lf 942181)) (lf 3162451))) (node (node (node (lf 4630814725) (lf 1080971122617221136) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 8855256896282189807644) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 8117333079141820743688) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 7969840207837843128358) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940485) (lf 1080971125435793466) (lf 9731940485) (lf 9731940485)) (node (lf 352269) (lf 7600923345159537033262) (lf 352269) (lf 352269)) (node (lf 119311307530437) (lf 7969759128750899150860) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007727) (lf 882803390479368242) (lf 1007727) (lf 1007727))) (node (node (lf 14295408787) (lf 8264843985735028801552) (lf 14295408787) (lf 14295408787)) (node (lf 16443138197) (lf 9150548944137946316878) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961242) (lf 765693304271880212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309873) (lf 972880880585080892) (lf 3309873) (lf 3309873))) (node (node (lf 51129237069837) (lf 6420169582758764707864) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671898730652) (lf 6375997496) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 90165322645540) (lf 1990851) (lf 1990851)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 1135014318682636312) (lf 4764803079) (lf 4764803079)) (node (lf 100617059377319) (lf 8855401011470265925660) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970471896088716) (lf 7969876220142187741192) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980549875) (lf 1098969576328986662) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 116562058567758) (lf 13892706443) (lf 13892706443)) (node (lf 11068532865973654683660) (lf 954865387798216758) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8117540287063797563540) (lf 945832893065134092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3187075) (lf 107757508788280) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 6715398548333900709904) (lf 10268893331) (lf 10268893331)) (node (lf 12282380454) (lf 1135030265627770976) (lf 12282380454) (lf 12282380454)) (node (lf 1567320846489067548) (lf 1062930883168108564) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3506491) (lf 990899677141106756) (lf 3506491) (lf 3506491))) (node (node (lf 103914654638221) (lf 6715398552731947221016) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 909835982755938374) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 9002857874867945439268) (lf 15906676901) (lf 15906676901)) (lf 3342697)))) (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 1319067) (lf 7896134288639582126104) (lf 1319067) (lf 1319067)) (node (lf 15503843527) (lf 5460866824533992112136) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 8707836070477622345764) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454789) (lf 116561320149032) (lf 92918464454789) (lf 92918464454789)) (node (lf 3825541157) (lf 954868685393625128) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192721) (lf 666609717644263436) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872496543862660726840) (lf 8707709972986590625834) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1204243) (lf 1080981571400237142) (lf 1204243) (lf 1204243)) (node (lf 532497) (lf 9150449853951027707962) (lf 532497) (lf 532497)) (node (lf 1777753) (lf 9002893890470824935436) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 1062968266563715128) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252200188107210760) (lf 7896071233846752313360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 972852292678778888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1098959680724336660) (lf 778331) (lf 778331)) (node (lf 3162443) (lf 9003074076237361938520) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 756694357259911184) (lf 1335443) (lf 1335443)) (node (lf 6510092321) (lf 9298239960631389061144) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 8117233999950018412552) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 891803990382542886) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624254603) (lf 963877534855512118) (lf 13624254603) (lf 13624254603)) (node (lf 3959808043) (lf 8855401018067335692328) (lf 3959808043) (lf 3959808043)) (node (lf 120410819158163) (lf 8707601870102859120652) (lf 120410819158163) (lf 120410819158163)) (node (lf 14020088509751603462204) (lf 8707854088174666743850) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15944596496403) (lf 7084234350616960499728) (lf 15944596496403) (lf 15944596496403)) (node (lf 12550824083) (lf 9150593972437638709312) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493337) (lf 1098955282677825548) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195173) (lf 7969885255928744820796) (lf 3195173) (lf 3195173))) (node (node (lf 6107389979) (lf 1135023663994601488) (lf 6107389979) (lf 6107389979)) (node (lf 4362575901) (lf 972867685841567780) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 8117333094534983532580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293523))) (node (node (node (lf 13221568645) (lf 734172511369134104) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 7600923335263932383260) (lf 1368227) (lf 1368227)) (node (lf 13624713357) (lf 7969795155348894924808) (lf 13624713357) (lf 13624713357)) (node (lf 8255332403) (lf 9002857875967457067046) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 116561118781504) (lf 1171471) (lf 1171471)) (node (lf 7315218469) (lf 8855301942174068244526) (lf 7315218469) (lf 7315218469)) (node (lf 134705007206611) (lf 9002776796880513089548) (lf 134705007206611) (lf 134705007206611)) (node (lf 2072825) (lf 9002983983354093436978) (lf 2072825) (lf 2072825))) (node (node (lf 117108257235077) (lf 6420223621556246741008) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443023509) (lf 8855446074954330406990) (lf 16443023509) (lf 16443023509)) (node (lf 120960977617098) (lf 8117333085738890510356) (lf 120960977617098) (lf 120960977617098)) (node (lf 3309875) (lf 8707854098070271393852) (lf 3309875) (lf 3309875))) (node (node (lf 51131384569869) (lf 8264843990133075312664) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 129749620613176) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 90166933258276) (lf 1876069) (lf 1876069)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 864780749122306076) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 6862972514117985091624) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806795) (lf 1062924286098538504) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712114389) (lf 882798990016839722) (lf 16712114389) (lf 16712114389))) (node (node (lf 7600842263877932630150) (lf 1008919577168183374) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026049777679) (lf 8043645207327418089526) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 1062926485121597452) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 1098986069003108408) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 8043564121643404345360) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 8265123247394833252438) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 846758099175309332) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408193) (lf 9003074065242245660740) (lf 3408193) (lf 3408193))) (node (node (lf 121506572181645) (lf 8264925054926368129048) (lf 121506572181645) (lf 121506572181645)) (node (lf 178127595151426) (lf 1098987168514957382) (lf 178127595151426) (lf 178127595151426)) (node (lf 1099008066820014244) (lf 8707745998485074772004) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1080980469002928152) (lf 1269903) (lf 1269903)) (node (lf 15503777927) (lf 630578718380752904) (lf 15503777927) (lf 15503777927)) (node (lf 129758144315562) (lf 1062939679261524004) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 11342520453) (lf 878301994572759086) (lf 11342520453) (lf 11342520453)) (node (lf 57727112224777) (lf 8855301938875533361192) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078771728) (lf 6272631652368769122316) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389615707) (lf 8707746001783609655338) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 1080983770423492698) (lf 5570453523) (lf 5570453523)) (node (lf 7583834153) (lf 8855365002464456196160) (lf 7583834153) (lf 7583834153)) (node (lf 66526963769369) (lf 909804095912099852) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408153) (lf 1098999263142838328) (lf 3408153) (lf 3408153))) (node (node (lf 88520954912905) (lf 9150449830861283524624) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 882782499154460684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555800657) (lf 6936723459416915230756) (lf 53332555800657) (lf 53332555800657)) (lf 3408207))) (node (node (node (lf 1409359877) (lf 878304191582781456) (lf 1409359877) (lf 1409359877)) (node (lf 15100813469) (lf 954855490448588828) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 6936714436824497684488) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211025) (lf 91266444886054) (lf 7584211025) (lf 7584211025))) (node (node (lf 13624500363) (lf 1135014320695902262) (lf 13624500363) (lf 13624500363)) (node (lf 129205167022219) (lf 9150593959243499175976) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092909203) (lf 7969741114352389636108) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980484285) (lf 882803388063350834) (lf 16980484285) (lf 16980484285))) (node (node (lf 1243006692703223812) (lf 8855121781696298680336) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 133602945163411) (lf 963886882314960974) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101272217) (lf 6936714443421567451156) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 8117477222917199183932) (lf 3162407) (lf 3162407))) (node (node (lf 14698127515) (lf 9150548910053085855760) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 91263693422630) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 801730897383931940) (lf 1876163) (lf 1876163)) (lf 3211609))) (node (node (node (lf 11074183301) (lf 878304192119652376) (lf 11074183301) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 9150449837458353291292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611397) (lf 74773770469384) (lf 15906611397) (lf 15906611397)) (node (lf 16309182643) (lf 972868784883367974) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 1008911880586788928) (lf 5301723147) (lf 5301723147)) (node (lf 303117) (lf 1080980470479323182) (lf 303117) (lf 303117)) (node (lf 121510599237829) (lf 7969795157547918180364) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040049) (lf 891816085010481208) (lf 2040049) (lf 2040049))) (node (node (lf 14295474325) (lf 7600815242275805528080) (lf 14295474325) (lf 14295474325)) (node (lf 134152365310100) (lf 981902380738756694) (lf 134152365310100) (lf 134152365310100)) (node (lf 120410617757850) (lf 7969795161945964691476) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522871) (lf 891820483728162884) (lf 3522871) (lf 3522871))) (node (node (lf 85837127663781805736280076) (lf 6420223625954293252120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559201) (lf 891820484734795844) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 7305757420083579682852) (lf 7047258149) (lf 7047258149)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 963877533110681628) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 7895990182247599030312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197523471) (lf 1062924286098735112) (lf 61028197523471) (lf 61028197523471)) (node (lf 8121147495) (lf 945849385739550762) (lf 8121147495) (lf 8121147495))) (node (node (lf 44531361882121) (lf 1135020368882270286) (lf 44531361882121) (lf 44531361882121)) (node (lf 11745443982) (lf 9298023804341949300790) (lf 11745443982) (lf 11745443982)) (node (lf 103366625961301253300994070) (lf 7453331359479384997900) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3178761) (lf 111057654333496) (lf 3178761) (lf 3178761))) (node (node (lf 14429905047) (lf 9297942718657935556624) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 9150593984532266614870) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 8707709960891962720276) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 8707836091368343273546) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939732) (lf 7084369463003828371480) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 111057654505546) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 909817291662245924) (lf 7047274535) (lf 7047274535)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 8265123213309972791320) (lf 2214830105) (lf 2214830105)) (node (lf 14564253833) (lf 7453115184498247565320) (lf 14564253833) (lf 14564253833)) (node (lf 16175177963) (lf 7969759143044550311974) (lf 16175177963) (lf 16175177963))) (node (node (lf 11342651529) (lf 963877534318641198) (lf 11342651529) (lf 11342651529)) (node (lf 57728185999369) (lf 8855364989270316662824) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512453668972421186) (lf 7231862344203410636812) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2072701) (lf 9002902914162754109482) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 1117015865977405536) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1008922877649223744) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 1062926485121794060) (lf 14564384981) (lf 14564384981)) (node (lf 3391773) (lf 7305793462074738245692) (lf 3391773) (lf 3391773))) (node (node (lf 972865490711134356) (lf 8043708236831480463376) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 102816283967642) (lf 1098955282677751820) (lf 102816283967642) (lf 102816283967642)) (node (lf 12986944728738332016672) (lf 8707610890496253411364) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 116561319952400) (lf 2483134469) (lf 2483134469)) (node (lf 12953329809) (lf 7084333436405832597532) (lf 12953329809) (lf 12953329809)) (node (lf 13893197963) (lf 747672311913824264) (lf 13893197963) (lf 13893197963)) (node (lf 7584161873) (lf 7305757421183091310630) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887580933094851559428) (lf 116561320296506) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1053944578863022218) (lf 8855256906177794457646) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929188018558074372242) (lf 6936741460621285212172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664395965) (lf 7969840214434912895026) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268876947) (lf 6420169578360718196752) (lf 10268876947) (lf 10268876947)) (node (lf 12685041813) (lf 1117009269645836366) (lf 12685041813) (lf 12685041813)) (node (lf 51133398278219) (lf 8707601874500905631764) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326247) (lf 103361072988220) (lf 3326247) (lf 3326247))) (node (node (lf 14698111115) (lf 9150593946049359642640) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 882798991828877354) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 846766893926121508) (lf 1892547) (lf 1892547)) (lf 3359067))) (node (node (node (lf 1105927) (lf 981891931351760920) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 8855364982673246896156) (lf 1368103) (lf 1368103)) (node (lf 129757137682628) (lf 8117414143935113560072) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727597867109) (lf 972868785957175334) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956871) (lf 1116999922857476160) (lf 9731956871) (lf 9731956871)) (node (lf 892941) (lf 8855446057362144362542) (lf 892941) (lf 892941)) (node (lf 134704738771093) (lf 882782497342423052) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974465) (lf 990895278289027128) (lf 1974465) (lf 1974465))) (node (node (lf 1677910023) (lf 8264898028930557345808) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796951) (lf 1008926177526284378) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 882786895388934164) (lf 68725718605853) (lf 68725718605853)) (node (lf 3309881) (lf 1062957271447371844) (lf 3309881) (lf 3309881))) (node (node (lf 103914386186381) (lf 7895963151853741735960) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 990899676537126980) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 7969840206738331500580) (lf 7852564549) (lf 7852564549)) (lf 3211625))) (node (node (node (lf 9740061023700435124228) (lf 1080953531236483100) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 9297942731852075089960) (lf 2751782949) (lf 2751782949)) (node (lf 13893189830) (lf 666609714423037964) (lf 13893189830) (lf 13893189830)) (node (lf 66528440393817) (lf 1062942977796014122) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 82209907356971112272592904) (lf 131955623747696) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 385041) (lf 8265123229802647207990) (lf 385041) (lf 385041)) (node (lf 119311441748119) (lf 8117414146134136815628) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 120952453726264) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 8855256889685120040976) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 8855446081551400173658) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890928797) (lf 972858889278717972) (lf 123709890928797) (lf 123709890928797)) (node (lf 3260741) (lf 1098997064119550032) (lf 3260741) (lf 3260741))) (node (node (lf 270363) (lf 7084387477402337886232) (lf 270363) (lf 270363)) (node (lf 14295801989) (lf 1098993765584724050) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642341) (lf 90166933454884) (lf 66528037642341) (lf 66528037642341)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 778263) (lf 8855301930079440338968) (lf 778263) (lf 778263)) (node (lf 12027736546106338197510) (lf 134148204068927) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860028456) (lf 8707809048879858073636) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9731907719) (lf 783718705078321192) (lf 9731907719) (lf 9731907719)) (node (lf 7046766631) (lf 8043618178033072422952) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 666609716033650700) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528305946681) (lf 7969840210036866383914) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 87970662170764) (lf 981902379597906006) (lf 87970662170764) (lf 87970662170764)) (node (lf 532521) (lf 8043645209526441345082) (lf 532521) (lf 532521)) (node (lf 118761685926038) (lf 7969876222341210996748) (lf 118761685926038) (lf 118761685926038)) (node (lf 3457297) (lf 115455700910136) (lf 3457297) (lf 3457297))) (node (node (lf 84626873552489231146975240) (lf 9150422809263519252496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 882780300131205128) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 8707836061681529323540) (lf 16980353181) (lf 16980353181)) (node (lf 3227975) (lf 990910672257384536) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 138551552344099) (lf 1204363) (lf 1204363)) (node (lf 4362346521) (lf 9150593950447406153752) (lf 4362346521) (lf 4362346521)) (node (lf 118760544960648) (lf 9002641686692668473352) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584211023) (lf 801732000116785190) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 878307492667850806) (lf 9597722763) (lf 9597722763)) (node (lf 11342758024) (lf 1135023665605214248) (lf 11342758024) (lf 11342758024)) (node (lf 133605092925651) (lf 7969732107153134878732) (lf 133605092925651) (lf 133605092925651)) (node (lf 14020088513050675347516) (lf 972870984980430890) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161436819) (lf 6198790635077291409424) (lf 14161436819) (lf 14161436819)) (node (lf 12550856883) (lf 8855401031261475225664) (lf 12550856883) (lf 12550856883)) (node (lf 16711885015) (lf 9002983962463372509196) (lf 16711885015) (lf 16711885015)) (node (lf 3490079) (lf 8117450201319434911804) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 1008922874427998224) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 882795693293994020) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 7453250307880231714852) (lf 876647) (lf 876647)) (lf 3195219))) (node (node (node (lf 9463472261) (lf 1116999919636250640) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 8264979100320919928860) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 765686710423339016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 8117414160427787976742) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537279629) (lf 1116999922454822970) (lf 10537279629) (lf 10537279629)) (node (lf 892971) (lf 954868685796278318) (lf 892971) (lf 892971)) (node (lf 134704738771155) (lf 8117333081340843999244) (lf 134704738771155) (lf 134704738771155)) (node (lf 1007711) (lf 972875381953134642) (lf 1007711) (lf 1007711))) (node (node (lf 86321931657349) (lf 8855139796094808195088) (lf 86321931657349) (lf 86321931657349)) (node (lf 12684927125) (lf 9298122896727891165262) (lf 12684927125) (lf 12684927125)) (node (lf 104576584825608357357895706) (lf 6936741465019331723284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326257) (lf 8707836083671761879100) (lf 3326257) (lf 3326257))) (node (node (lf 33537050976269) (lf 6715317487938654404632) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 118753161895992) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 945846087204667428) (lf 1990819) (lf 1990819)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 878297595318222876) (lf 4764852231) (lf 4764852231)) (node (lf 96218610196615) (lf 8855446047466539712540) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137633420) (lf 891787498379329544) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662549) (lf 801734199140040746) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222791) (lf 963883580894396494) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 8855274924974350483510) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 972854491232010252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3219847) (lf 972885277557686328) (lf 3219847) (lf 3219847))) (node (node (lf 10268893319) (lf 6862972500923845558288) (lf 10268893319) (lf 10268893319)) (node (lf 12282380438) (lf 1117024663211278448) (lf 12282380438) (lf 12282380438)) (node (lf 123709890978005) (lf 1098959680723943444) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522875) (lf 9003002007648207601732) (lf 3522875) (lf 3522875))) (node (node (lf 121506840682637) (lf 7084333434206809341976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 972886377539240006) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 882795692287361060) (lf 16443547845) (lf 16443547845)) (lf 3178861)))) (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 1319063) (lf 8855364980474223640600) (lf 1319063) (lf 1319063)) (node (lf 13893165191) (lf 6051162634893771505672) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 9002983975657512042532) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907717) (lf 1080956280485314600) (lf 9731907717) (lf 9731907717)) (node (lf 2751766537) (lf 7896071247040891846696) (lf 2751766537) (lf 2751766537)) (node (lf 1513271053890756686) (lf 8707529812508821061644) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114393) (lf 9002857878166480322602) (lf 16712114393) (lf 16712114393))) (node (node (lf 1812111379) (lf 1117010368419266646) (lf 1812111379) (lf 1812111379)) (node (lf 925761) (lf 9298239979323086733370) (lf 925761) (lf 925761)) (node (lf 66526963769431) (lf 891789697402585100) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293461) (lf 1098997064119550008) (lf 3293461) (lf 3293461))) (node (node (lf 84122774184073) (lf 8043645186436697161744) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 74773770788872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 9003074038853966594068) (lf 778327) (lf 778327)) (node (lf 3195211) (lf 1098999263142936668) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 878294295977984016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 9298275989428408090648) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519692063694914) (lf 8707529810309797806088) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927759) (lf 91264834273318) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 981891933365026870) (lf 11476787339) (lf 11476787339)) (node (lf 102816082649227) (lf 9150548923247225389096) (lf 102816082649227) (lf 102816082649227)) (node (lf 133604958691475) (lf 9002749775282748817420) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980549869) (lf 1062942977796407338) (lf 16980549869) (lf 16980549869))) (node (node (lf 15944596496389) (lf 954846693550129168) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308986035) (lf 9150666030031676768320) (lf 16308986035) (lf 16308986035)) (node (lf 16711885013) (lf 9003074034455920082956) (lf 16711885013) (lf 16711885013)) (node (lf 3260709) (lf 891816087292264508) (lf 3260709) (lf 3260709))) (node (node (lf 10537361555) (lf 8043744265628499492880) (lf 10537361555) (lf 10537361555)) (node (lf 8389140541) (lf 90166933315620) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 765702103586127908) (lf 1892581) (lf 1892581)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 878287699444989976) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 954868684588318748) (lf 1400995) (lf 1400995)) (node (lf 15906611403) (lf 846751500763332616) (lf 15906611403) (lf 15906611403)) (node (lf 7718199347) (lf 7969876236634862157862) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973575) (lf 116561320345664) (lf 1140973575) (lf 1140973575)) (node (lf 7315365931) (lf 9150449847353957941294) (lf 7315365931) (lf 7315365931)) (node (lf 121510330785941) (lf 801717703244398604) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072817) (lf 1062947375842918450) (lf 2072817) (lf 2072817))) (node (node (lf 14295441557) (lf 6715371526736136437776) (lf 14295441557) (lf 14295441557)) (node (lf 103366039732372) (lf 9150593980134220103758) (lf 103366039732372) (lf 103366039732372)) (node (lf 990912328639266970) (lf 765693307493105684) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359031) (lf 1062952873401057340) (lf 3359031) (lf 3359031))) (node (node (lf 85835946946058649289785356) (lf 8855139800492854706200) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 134148203995192) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1062939679261130788) (lf 7315726437) (lf 7315726437)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 878307490923020316) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 7084333443002902364200) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139599) (lf 1098953083654373384) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980549845) (lf 891806189405798442) (lf 16980549845) (lf 16980549845))) (node (node (lf 1187857) (lf 1008919579315667022) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 8265006136212335362102) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 1098955282677432332) (lf 48934106587207) (lf 48934106587207)) (node (lf 3350935) (lf 972886377069330488) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 8264925050528321617936) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558553) (lf 8855419057754612645974) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853205) (lf 7969840197942238478356) (lf 14832853205) (lf 14832853205)) (node (lf 3440961) (lf 1098987168514834502) (lf 3440961) (lf 3440961))) (node (node (lf 121508719730829) (lf 8855220865286147522584) (lf 121508719730829) (lf 121508719730829)) (node (lf 178125514752004) (lf 945866978798223434) (lf 178125514752004) (lf 178125514752004)) (node (lf 1892455) (lf 9002893903664964468772) (lf 1892455) (lf 1892455)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1237135) (lf 1117009266021957656) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 6936606350433440595976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 1098968476817358884) (lf 1941613) (lf 1941613))) (node (node (lf 92919001391241) (lf 878307492130979886) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541129) (lf 9150449844055423057960) (lf 3825541129) (lf 3825541129)) (node (lf 1513271053890756624) (lf 6567779557548658819084) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389615675) (lf 9002893906963499352106) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 1117012567442522202) (lf 10134659219) (lf 10134659219)) (node (lf 7583637521) (lf 9150512907644345892928) (lf 7583637521) (lf 7583637521)) (node (lf 1549304248956297302) (lf 7969903243938975268876) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3424537) (lf 129749620686904) (lf 3424537) (lf 3424537))) (node (node (lf 119307817394325) (lf 9298023783451228373008) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366643826858) (lf 891789698409218060) (lf 103366643826858) (lf 103366643826858)) (node (lf 12986944728738600517712) (lf 747687703466000420) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 864780748316999696) (lf 2483101701) (lf 2483101701)) (node (lf 10805780625) (lf 8043537106642709839900) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 738665112659066888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722695761) (lf 1062940778772758566) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 864793393975787578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 9150666016837537234984) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361344659) (lf 747674510937079820) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980353213) (lf 97861904039986) (lf 16980353213) (lf 16980353213))) (node (node (lf 1243008891726479364) (lf 9150269686876188377104) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 133603213598867) (lf 981901280824475726) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711884953) (lf 7969732111551181389844) (lf 16711884953) (lf 16711884953)) (node (lf 3211559) (lf 909830485801779260) (lf 3211559) (lf 3211559))) (node (node (lf 12550627475) (lf 8265123208911926280208) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187741) (lf 91265840906278) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 6936777502612443775012) (lf 1876131) (lf 1876131)) (lf 3227993))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 13221666949) (lf 13221666949)) (node (lf 11342749829) (lf 9298023790048298139676) (lf 11342749829) (lf 11342749829)) (node (lf 14832672909) (lf 1062924286098341896) (lf 14832672909) (lf 14832672909)) (node (lf 134156727763122) (lf 91266445082662) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 5301723143) (lf 1008913531800387648) (lf 5301723143) (lf 5301723143)) (node (lf 892965) (lf 8265105211006091182126) (lf 892965) (lf 892965)) (node (lf 134705007239381) (lf 801717706465624076) (lf 134705007239381) (lf 134705007239381)) (node (lf 2040033) (lf 909830483788398648) (lf 2040033) (lf 2040033))) (node (node (lf 14295408773) (lf 954855489643282448) (lf 14295408773) (lf 14295408773)) (node (lf 134153036398740) (lf 1008923978503028822) (lf 134153036398740) (lf 134153036398740)) (node (lf 1810525) (lf 8117369114535909539860) (lf 1810525) (lf 1810525)) (node (lf 3178809) (lf 909834882237677636) (lf 3178809) (lf 3178809))) (node (node (lf 86322065875085) (lf 6715371531134182948888) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953551008) (lf 909834883244310596) (lf 12953551008) (lf 12953551008)) (node (lf 7852630117) (lf 7453331372673524531236) (lf 7852630117) (lf 7852630117)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 981891931620196380) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 8264925063722461151272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 9003074032256896827400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147479) (lf 972870983906426922) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 117661972848726) (lf 5435957261) (lf 5435957261)) (node (lf 11745411214) (lf 1008922876978135094) (lf 11745411214) (lf 11745411214)) (node (lf 103367511432038939215151126) (lf 846753701128798220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 1062960569982206008) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 7084369458605781860368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136281) (lf 9298167937122211463254) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 7969876226739257507860) (lf 14832853149) (lf 14832853149)) (node (lf 3178821) (lf 990910671452045392) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615939724) (lf 8043600154838469885976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1745093) (lf 1098989367538212938) (lf 1745093) (lf 1745093)) (node (lf 6912794663) (lf 8707773020082839044132) (lf 6912794663) (lf 6912794663)) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 107212852977692) (lf 1597573) (lf 1597573)) (node (lf 2214830097) (lf 8855419023669752184856) (lf 2214830097) (lf 2214830097)) (node (lf 14564237449) (lf 7969624018563054534664) (lf 14564237449) (lf 14564237449)) (node (lf 16175177957) (lf 765703203097755686) (lf 16175177957) (lf 16175177957))) (node (node (lf 6198790635083801870468) (lf 981891932828155950) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 963886879764824104) (lf 92919941079177) (lf 92919941079177)) (node (lf 12470512451469747699730) (lf 7305649320498383061004) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366109) (lf 972870983906623530) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 1135030264486920288) (lf 12013723795) (lf 12013723795)) (node (lf 11289668611578869858322) (lf 1080980471687282752) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136903762043093) (lf 1098955282677628940) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490077) (lf 7453367414664683094076) (lf 3490077) (lf 3490077))) (node (node (lf 972861642219094152) (lf 8265069165716397735952) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 882786897200971796) (lf 1548349) (lf 1548349)) (node (lf 123709823844512) (lf 765702100364902436) (lf 123709823844512) (lf 123709823844512)) (lf 3260753))) (node (node (node (lf 4630618117) (lf 981891930814890000) (lf 4630618117) (lf 4630618117)) (node (lf 15100813457) (lf 8855220867485170778140) (lf 15100813457) (lf 15100813457)) (node (lf 15772377291) (lf 765686707202113544) (lf 15772377291) (lf 15772377291)) (node (lf 13577312605488510992464) (lf 7453331373773036159014) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86321394720907) (lf 981891933633462330) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 9150404811357684154414) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 7231889365801174908940) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104127525053) (lf 846774593460338738) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 117108257235091) (lf 7084252365015470014480) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443220147) (lf 8043744299713359953998) (lf 16443220147) (lf 16443220147)) (node (lf 51133398278171) (lf 747678905762365460) (lf 51133398278171) (lf 51133398278171)) (node (lf 3391789) (lf 1062952873400860732) (lf 3391789) (lf 3391789))) (node (node (lf 14698373275) (lf 9150666003643397701648) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 1098976173398679602) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 882795691481956388) (lf 1990891) (lf 1990891)) (lf 3391835))) (node (node (node (lf 1006706695) (lf 1008913529116033048) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 1080980469271363612) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120959836651660) (lf 846751503716155400) (lf 120959836651660) (lf 120959836651660)) (node (lf 1675405039932162148) (lf 8707836071577133973542) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11745239183) (lf 1135012670153392192) (lf 11745239183) (lf 11745239183)) (node (lf 7315365925) (lf 9150666020136072118318) (lf 7315365925) (lf 7315365925)) (node (lf 134705007206597) (lf 891789696731381772) (lf 134705007206597) (lf 134705007206597)) (node (lf 1843393) (lf 103361072824376) (lf 1843393) (lf 1843393))) (node (node (lf 3691192343) (lf 8855193839290336739344) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 1080983771564343386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 81369229623316) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326265) (lf 972885278631592004) (lf 3326265) (lf 3326265))) (node (node (lf 88521223348365) (lf 8264898033328603856920) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 107759119622212) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 8117414159328276348964) (lf 6778560549) (lf 6778560549)) (lf 3228009))) (node (node (node (lf 9740061028098481635332) (lf 1080971123422527516) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 7084369471799921393704) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813011087502) (lf 6936642381429482881036) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528440295481) (lf 7231970447087142141994) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 79724190736521) (lf 131955624009840) (lf 79724190736521) (lf 79724190736521)) (node (lf 925743) (lf 9150666024534118629430) (lf 925743) (lf 925743)) (node (lf 119311441649815) (lf 846753702739410956) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 6979977272) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 9150404794865009737744) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279021593) (lf 9150593986731289870426) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101304989) (lf 81370840432660) (lf 15101304989) (lf 15101304989)) (node (lf 3293509) (lf 129749620686928) (lf 3293509) (lf 3293509))) (node (node (lf 270359) (lf 7600923333064909127704) (lf 270359) (lf 270359)) (node (lf 15369674949) (lf 990910671653404760) (lf 15369674949) (lf 15369674949)) (node (lf 13282196226605860044900) (lf 1062939679261327396) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 516111) (lf 9150449835259330035736) (lf 516111) (lf 516111)) (node (lf 12027736550504384708614) (lf 134148204068959) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 8117540260117842952228) (lf 1925227) (lf 1925227))) (node (node (lf 11342520455) (lf 864783498371137576) (lf 11342520455) (lf 11342520455)) (node (lf 57728185999399) (lf 8855274917277769089064) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 7969660049559096819724) (lf 53331750412305) (lf 53331750412305)) (node (lf 66527500640313) (lf 8117414162626811232298) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87970662170760) (lf 1008923975214694486) (lf 87970662170760) (lf 87970662170760)) (node (lf 335889) (lf 8265006138411358617658) (lf 335889) (lf 335889)) (node (lf 118761685827734) (lf 882782499758440460) (lf 118761685827734) (lf 118761685827734)) (node (lf 3178773) (lf 990910671452045368) (lf 3178773) (lf 3178773))) (node (node (lf 84628054144109948558278664) (lf 7600923328666862616592) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 33539064487963) (lf 891787499385962504) (lf 33539064487963) (lf 33539064487963)) (node (lf 9298167940976811344028) (lf 9002983966861419020308) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3260743) (lf 1062968266563846232) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 878285499884830736) (lf 1335435) (lf 1335435)) (node (lf 6509830169) (lf 9298167903037351002136) (lf 6509830169) (lf 6509830169)) (node (lf 14497136776) (lf 6567707497755597504520) (lf 14497136776) (lf 14497136776)) (node (lf 7584210991) (lf 846767993437749286) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 927848737836482614) (lf 10403029131) (lf 10403029131)) (node (lf 11342741640) (lf 8043744278822639026216) (lf 11342741640) (lf 11342741640)) (node (lf 118211795902611) (lf 8117306059743079727116) (lf 118211795902611) (lf 118211795902611)) (node (lf 14020088513050675216444) (lf 8707836073776157229098) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7748434236364146507923) (lf 6420151563962208682000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8855419045659984740416) (lf 12282388627) (lf 12282388627)) (node (lf 14564384921) (lf 8707854071681992327180) (lf 14564384921) (lf 14564384921)) (node (lf 3522847) (lf 882808888037507132) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 1080980468466057232) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 909817291058266148) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 765702101975515172) (lf 942183) (lf 942183)) (lf 3227987))) (node (node (node (lf 10000343173) (lf 1134996725959720976) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 8855274910680699322396) (lf 417827) (lf 417827)) (node (lf 14832722117) (lf 8707628889501600137224) (lf 14832722117) (lf 14832722117)) (node (lf 7986896979) (lf 846767996390572070) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246853) (lf 1135014320964337722) (lf 10537246853) (lf 10537246853)) (node (lf 4093992997) (lf 7896071250339426730030) (lf 4093992997) (lf 4093992997)) (node (lf 119311307530389) (lf 765688909446594572) (lf 119311307530389) (lf 119311307530389)) (node (lf 974943) (lf 97863514849330) (lf 974943) (lf 974943))) (node (node (lf 10537345173) (lf 9150287701274697891856) (lf 10537345173) (lf 10537345173)) (node (lf 16443220133) (lf 8265123242996786741326) (lf 16443220133) (lf 16443220133)) (node (lf 121510733439179) (lf 7231889370199221420052) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162419) (lf 9002983988851651575868) (lf 3162419) (lf 3162419))) (node (node (lf 51129237020685) (lf 7084252369413516525592) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 118753631862840) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 972867685371543588) (lf 1597603) (lf 1597603)) (lf 3408225))) (node (node (node (lf 4765048839) (lf 878301993364799516) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 9150666010240467468316) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 972852292208951304) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 8707664936990316838954) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 963883583041880142) (lf 13892706439) (lf 13892706439)) (node (lf 3154468903) (lf 7600923349557583544374) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 990868890009927692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 107759119401016) (lf 3252619) (lf 3252619))) (node (node (lf 12282175639) (lf 7084333429808762830864) (lf 12282175639) (lf 12282175639)) (node (lf 12282282134) (lf 1135039061720793200) (lf 12282282134) (lf 12282282134)) (node (lf 15101305051) (lf 7305757411287486660628) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 1062957271447568452) (lf 3350935) (lf 3350935))) (node (node (lf 121508719763613) (lf 954858788715085848) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 990900776048754758) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 7969876235535350530084) (lf 16443547813) (lf 16443547813)) (lf 3244397)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 1319055) (lf 963886878691082264) (lf 1319055) (lf 1319055)) (node (lf 15503909063) (lf 6272523563778688778248) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 990882084955062308) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001325701) (lf 1080971124227833896) (lf 92919001325701) (lf 92919001325701)) (node (lf 7046766629) (lf 8043645199630836695080) (lf 7046766629) (lf 7046766629)) (node (lf 1513262256791076880) (lf 9002677717688710758412) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712106200) (lf 7969876238833885413418) (lf 16712106200) (lf 16712106200))) (node (node (lf 3422724115) (lf 1135024766928781398) (lf 3422724115) (lf 3422724115)) (node (lf 925713) (lf 7896134310629814681664) (lf 925713) (lf 925713)) (node (lf 53332287348761) (lf 7969885229540465754124) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326229) (lf 120953259130936) (lf 3326229) (lf 3326229))) (node (node (lf 119307280507029) (lf 8265006115321614434320) (lf 119307280507029) (lf 119307280507029)) (node (lf 103916399648939) (lf 1062924286098661384) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 6272640672762163413028) (lf 778319) (lf 778319)) (node (lf 3244363) (lf 1099008059235991656) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 878301992559493136) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 6420223628153316507676) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 6125057697579801018376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 972868784883171366) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 1008913531129298998) (lf 13624270987) (lf 13624270987)) (node (lf 129205167055019) (lf 8855419032465845207080) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 747674507715854348) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549853) (lf 1098971775352242218) (lf 16980549853) (lf 16980549853))) (node (node (lf 10182728842672787832836) (lf 7895891089861657165840) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16308920467) (lf 9298239982621621616704) (lf 16308920467) (lf 16308920467)) (node (lf 14564368537) (lf 6272631656766815633428) (lf 14564368537) (lf 14564368537)) (node (lf 3309861) (lf 8707755018878469062716) (lf 3309861) (lf 3309861))) (node (node (lf 10537361547) (lf 8265105194513416765456) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 90166933577764) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 8707628904894762926116) (lf 1925349) (lf 1925349)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 878294296514854936) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 8265006121918684200988) (lf 1466531) (lf 1466531)) (node (lf 14832722061) (lf 882780298319167496) (lf 14832722061) (lf 14832722061)) (node (lf 16443662547) (lf 882796793409601574) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 963877535526600768) (lf 3154255887) (lf 3154255887)) (node (lf 7315218445) (lf 9298023799943902789678) (lf 7315218445) (lf 7315218445)) (node (lf 134704470319301) (lf 6936777489418304241676) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072801) (lf 1098976173398753330) (lf 2072801) (lf 2072801))) (node (node (lf 10537312389) (lf 6862945479326081286160) (lf 10537312389) (lf 10537312389)) (node (lf 134153036513444) (lf 9298167932724164952142) (lf 134153036513444) (lf 134153036513444)) (node (lf 120960977617050) (lf 8707628896098669903892) (lf 120960977617050) (lf 120960977617050)) (node (lf 3424567) (lf 1098981670956892220) (lf 3424567) (lf 3424567))) (node (node (lf 85837127537679366701088780) (lf 9150287705672744402968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362575929) (lf 1062952873400721468) (lf 4362575929) (lf 4362575929)) (node (lf 7852597349) (lf 1098968476816965668) (lf 7852597349) (lf 7852597349)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 927848736091652124) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 7600842277067709333544) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523106831) (lf 8707836055084459556872) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443547861) (lf 909820588183715882) (lf 16443547861) (lf 16443547861))) (node (node (lf 5435957263) (lf 1080977167783411747) (lf 5435957263) (lf 5435957263)) (node (lf 96218677297294) (lf 8855301946572114755638) (lf 96218677297294) (lf 96218677297294)) (node (lf 65426915254355) (lf 7231970430594467725324) (lf 65426915254355) (lf 65426915254355)) (node (lf 3416479) (lf 1062958370958917688) (lf 3416479) (lf 3416479))) (node (node (lf 12282159239) (lf 8855220860888101011472) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 9150566962934502342742) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 8117414150532183326740) (lf 139103053766869) (lf 139103053766869)) (node (lf 3506497) (lf 8707836089169320017990) (lf 3506497) (lf 3506497))) (node (node (lf 6936696433977169445004) (lf 9150368770466037219352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 972888576562495562) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449944167) (lf 8707755005684329529380) (lf 7449944167) (lf 7449944167)) (lf 3178869)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 87971266216078) (lf 8043744270026546003992) (lf 87971266216078) (lf 87971266216078)) (node (lf 14564253893) (lf 7231754255613330292744) (lf 14564253893) (lf 14564253893)) (node (lf 8389533805) (lf 9003074047650059616292) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268844169) (lf 927848737299611694) (lf 10268844169) (lf 10268844169)) (node (lf 7046897705) (lf 9298023796645367906344) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 738667308461096972) (lf 1728595) (lf 1728595)) (node (lf 8255266907) (lf 891806191687614506) (lf 8255266907) (lf 8255266907))) (node (node (lf 10403094675) (lf 1135026965952036954) (lf 10403094675) (lf 10403094675)) (node (lf 7583834129) (lf 9298086860234290741312) (lf 7583834129) (lf 7583834129)) (node (lf 1549291054346977304) (lf 972854491232206860) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3490073) (lf 134148204068920) (lf 3490073) (lf 3490073))) (node (node (lf 119307817394313) (lf 954876380364521488) (lf 119307817394313) (lf 119307817394313)) (node (lf 103366643826842) (lf 972854491702034444) (lf 103366643826842) (lf 103366643826842)) (node (lf 12986944728738600517664) (lf 7969741127546529169444) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 878307490117713936) (lf 4630585349) (lf 4630585349)) (node (lf 12953329817) (lf 8855193845887406506012) (lf 12953329817) (lf 12953329817)) (node (lf 14698537163) (lf 8707601867903835865096) (lf 14698537163) (lf 14698537163)) (node (lf 7584194665) (lf 1098969576328593446) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155085) (lf 878307492936286266) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 9298239969427482083368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056162730178) (lf 8707610877302113878028) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664527069) (lf 972875381952938034) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1243008891927830532) (lf 9297843639466133225488) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 8929061901273685835922) (lf 1008922878588747854) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9150593986187843240088) (lf 8117306064141126238228) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3227943) (lf 8707773033276978577468) (lf 3227943) (lf 3227943))) (node (node (lf 14698111123) (lf 8855419019271705673744) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 846770192662364202) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 7969795170742057713700) (lf 1925351) (lf 1925351)) (lf 3277145))) (node (node (node (lf 13221798021) (lf 927848735823216664) (lf 13221798021) (lf 13221798021)) (node (lf 15369314469) (lf 954876381169827868) (lf 15369314469) (lf 15369314469)) (node (lf 15906414733) (lf 7231970428395444469768) (lf 15906414733) (lf 15906414733)) (node (lf 2007157) (lf 1062940778772955174) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 1080969474624847936) (lf 5301985295) (lf 5301985295)) (node (lf 499725) (lf 8855401021365870575662) (lf 499725) (lf 499725)) (node (lf 121510599237781) (lf 9002812825677532119052) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040001) (lf 103359462211640) (lf 2040001) (lf 2040001))) (node (node (lf 7822122132367603810436) (lf 7895963147455695224848) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 1080981572541087830) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 801722104512135188) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211577) (lf 972885277557784644) (lf 3211577) (lf 3211577))) (node (node (lf 103914386186389) (lf 7084306412609045069848) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 945863680263340100) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 846766895268331556) (lf 7315693637) (lf 7315693637)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 1008895937198424092) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 8855220874082240544808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 6051198665889813790732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147447) (lf 990885382684344362) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 119860996104282) (lf 5435957257) (lf 5435957257)) (node (lf 385065) (lf 1080980471016194102) (lf 385065) (lf 385065)) (node (lf 103367511432038939215052822) (lf 7748479264659274694668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227913) (lf 115454224498744) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 954863186224791568) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 9150666042126304673878) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305045) (lf 882786897804951572) (lf 15101305045) (lf 15101305045)) (node (lf 3195205) (lf 118754235842640) (lf 3195205) (lf 3195205))) (node (node (lf 8117414155484147122316) (lf 8855256894083166552088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1876165) (lf 115455701016658) (lf 1876165) (lf 1876165)) (node (lf 15503777959) (lf 945846087204864036) (lf 15503777959) (lf 15503777959)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 14228676643) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 9150566928849641881624) (lf 4362346525) (lf 4362346525)) (node (lf 14497136836) (lf 8117197971152999383048) (lf 14497136836) (lf 14497136836)) (node (lf 16980517101) (lf 8707628905994274553894) (lf 16980517101) (lf 16980517101))) (node (node (lf 1138699) (lf 1008913530592428078) (lf 1138699) (lf 1138699)) (node (lf 92919873962120) (lf 1008922876038610984) (lf 92919873962120) (lf 92919873962120)) (node (lf 12470512453668770955282) (lf 7453223273088327909388) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329366077) (lf 93465468338218) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 1117024662070427760) (lf 14161207443) (lf 14161207443)) (node (lf 11289920815357227327522) (lf 1117009268706312256) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441764505) (lf 8117540246923703418892) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522845) (lf 882808886426894396) (lf 3522845) (lf 3522845))) (node (node (lf 972865490711134344) (lf 8855364976076177129488) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362575931) (lf 1098959680724262932) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 6936741473815424745508) (lf 843877) (lf 843877)) (lf 3293521))) (node (node (node (lf 2483200005) (lf 1008913528579162128) (lf 2483200005) (lf 2483200005)) (node (lf 15101075617) (lf 7084369465202851627036) (lf 15101075617) (lf 15101075617)) (node (lf 14698504331) (lf 6936741458422261956616) (lf 14698504331) (lf 14698504331)) (node (lf 1974508) (lf 846767994779959334) (lf 1974508) (lf 1974508))) (node (node (lf 9731940491) (lf 1008908582051905594) (lf 9731940491) (lf 9731940491)) (node (lf 352293) (lf 7084387489496965791790) (lf 352293) (lf 352293)) (node (lf 8929206034056095482002) (lf 7305676342096147333132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1139544861982818492) (lf 8707709977384637136946) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10537312403) (lf 954848892573417488) (lf 10537312403) (lf 10537312403)) (node (lf 12013838485) (lf 8265105228598277226574) (lf 12013838485) (lf 12013838485)) (node (lf 67626206978123) (lf 7969741118750436147220) (lf 67626206978123) (lf 67626206978123)) (node (lf 3178801) (lf 8117513251714218213436) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 9298239956233342550032) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 103358321360952) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 891802890870915108) (lf 1925315) (lf 1925315)) (lf 3490139))) (node (node (node (lf 1543577607) (lf 1080971123154092056) (lf 1543577607) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 1117009266290393116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129755929673868) (lf 8707709954294892953608) (lf 129755929673868) (lf 129755929673868)) (node (lf 1675407238955417700) (lf 9002983976757023670310) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13892722831) (lf 1135014321366990912) (lf 13892722831) (lf 13892722831)) (node (lf 7315169293) (lf 9298239972726016966702) (lf 7315169293) (lf 7315169293)) (node (lf 134705007206549) (lf 909804095509299212) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461647171776) (lf 1062952873400696888) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 5838675991) (lf 9150341744470226436112) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 1080987070099226720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846489067610) (lf 972858889278521364) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3359035) (lf 8707836088069808390212) (lf 3359035) (lf 3359035))) (node (node (lf 103914654638229) (lf 8855193843688383250456) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 1062957271447494724) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 846766896878944292) (lf 16443613413) (lf 16443613413)) (lf 3260777))) (node (node (node (lf 9740061028098951421958) (lf 1116982328255512604) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 8855256902879259574312) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893189774) (lf 7231790286609372577804) (lf 13893189774) (lf 13893189774)) (node (lf 66528440164409) (lf 7305757423382114566186) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 88520417976457) (lf 136353670520952) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362461201) (lf 9298239977124063477814) (lf 4362461201) (lf 4362461201)) (node (lf 118211661586583) (lf 8707709956493916209164) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 129749620490296) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846101) (lf 7084387473004291375120) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511056563710617518104) (lf 9150666047623862812768) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16980353237) (lf 1062930883168305172) (lf 16980353237) (lf 16980353237)) (node (lf 3342661) (lf 134148204068944) (lf 3342661) (lf 3342661))) (node (node (lf 516129) (lf 954868684319883288) (lf 516129) (lf 516129)) (node (lf 1630279) (lf 118754235899992) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 1098968476817162276) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p29325 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9c1f084e49493400c529839f1491224620785068977049425d43779122236c1bb88608b770f9430885c8804716ec011827495e3082c108819895030124036809c93f327e41bb836d150127e654a837115e10dae4fc89e106d6281a806c11b0979402e19b802d055a06e41cc500980da09d2190c2470641401e1168198a00b0c0c5665003874a0eac585500187ce046c25d4fff87ce12ea7fec7e10df71f0c37d4ffb8c2202cc15d4ff984620f527fbcff319760b1467f4ff385b20b046644fa385ae3e8a7f7c5d10c013fb67f6818302fa31ea7f6cce502f6321a7f4c24906ca09da7f1c0f501ee304a7efc1690a091df63e1877c8e1b1f0c3864fdb87b2071c3778fd98dce3eae3bf870f8ece1c3a02bc05704b11e2e2fb878a8f9b037408243ef87b2175c1f7474782121c1a0d0c23d0f9904264018746820704241078102833b067410681a086bb0f241ae4f0d8d3e1dda783c03707dd01ce1f1807301d21052199c02d1f5a0ccc1b24f03809e0962778c1711d6f00b40d68216978f16242cc81cf178b1f1c38dc80b0e35067e0b4819e8fcf08ec3e6c0dd020d0966124825884e7092c139478b84963eaa399c3e30476041c03980df08291cbe0d385448e2703a423f470b87c60bd423f807708291bd63b786eb8f9e1f32374c04d022a00b20fcc0dd047604020fbc1f7041607e2373c10f02691b8e2e982528d3f201437a403b9e1200ec6e3869f0bc23f6201dc03b0bd210a234fc03b0851056e3d688130e2100ee01d815b1dca178478585e90e26371a0adc03b02b633940548e751fbe178c15f8dc682b70fa47ed8f0d02b6191475b869f1e1617ac19c82e11db1056e0ad8f0b0d3f172c2f08ee507d61df4375872f0bc6371c1218fef1fd1056e01d815b1de202cc0558e75059e33921f5c3d907d5056e30487331b8e17a47728fdb1e1a172c77c86350dce186434f8ed90dd21b8c0ad841e8dd317a477283d91fb63c343ba86ef1fd9056e7ed8f0d0b96182431a803b0e66371c2f48ee50dce186434f8ed90d3a3c1c1ec809f004a007c2d985b10b5a2f145e386e10e8e1e2c3d18433086214e423384150fce12f426683eb1abe1dec02086e90e160ce475b8247021e0c8c16d81ab02b51f9e27585e91dca0f64781849d0226044475b833f1abd1b9e1ec85cb0fce1b9c3bc83ea8e671c4c01dcfdb1e1a00ec2da85b31fc6371c7f98ee5009600b47fb828f0e653fde32186451e06049475b47339fc6371c3998d5f007e3f6c78682430b96094c39686e90fe63fcc77285e11e163fdc34e865e8e673f8c6e3803b1fe63b942f08f0b0b6a16cc025802d05be339416e87331db13fde783845505be33927fac11900593fce7f18dc70086090c2e583f30efa1bac3978fe9851e094a7f1c03b0bd23b947ed85cb1fd2339401e8fe307e70f641f94fe38bc63c2c2da85b3009200b40858f0d0b5e1dd437187471fc60ce475b82470c8a0c8c1c182bb059e39d27f4cfe91fc53fc6116819a9fc73f8c76c4fe9809200ec2da85b3005a1ccc6af810b0bd23b941ec85e31e163f6c78685af0dde1dd4371874706723adc123864506460b141c182bb1ce91cce7ee81e9022a03f4064403b8e663fa476c803b0bd23b940208fed868a357a01dc7331fd23b642da85af1b8e00ec6728ff11cea3fb415d4ff18e663f7c7f7c5e30bc2371c0218ee49fd31ccc7f18dc700863b942f082dd1e153f8e2f182d91e153bb606481d503ba085a399c5b50b5e1ccc7768dc70bc63c2c7f18e751fd2339415d8fed05b23b627f6c06b00d200547ee8feb8722085a7f4c7331dda371c2f182db1e153f9e3bc8fe58fee1f9a7f1c7331dda371c2f18fdf858a3c2a7eec1e301fe0322776c06d1c5e09142e5827f04a51cce0378eed1fbe3b9439985e91b8d1cce02d806f1dda1ca4371873300da38bc12285f104fe097c7ee8fe185ce39d27efc72f0dd61df41ed85cb07e13f760378eed0be201b471787290dc61ccc02d824504fe097c17285b50b5e0ae27edc5e71b8e177c7ecc2d51e153f5e37487f30cbd1c660b983648e270b2c16f8e7501523392378c193031a085a377c5db00820fca0adc1350266004c10d815b03a61c6438d86f10dde1c84389820900ba062a7eac11102693f4e0b985049fa3088410485970e42204c3e24fcf8fd21c2a7e6c15f0cea062c3458fcb8e2e1f3c3ff4fc9841e0bd27e3cfc705aa0b4c6114fc7981a0b6c61b4fc5815203226b2cd59068e359274ace6b0d063a5208ac117022a085a7decfbd0e653ec61668daa801300240018fb08e77059c0cc46ed8dda1cea7e1c8030f151e0637187809f83001c00085f304bd3efe3c08fbd90061f627ddc4571bf93ee63c1878c9f6f05a410b475d8dda1d723d4c6e90f513ed600480011f6717c420247db8c021b9637287da8f071b943c14fb18c1210c23f2c78b10061f9239ac8050e693ebe40187328e0b1f2c3f6870482e305b40b8802c9f5b05bc0b5802c82c705940b1802c9f5701dc13a4fa98ebe204c403408b8106022c0164fa785aa0b4c15f8cc89f4b382c16d8ca49c2f385c16d8cac9f470b6c1618e8a9f4318ec31c8f149f3f0f8c1f2848283b307640f082169f3b083c10981f49f3706c41cb4f998c7218ec7a64f978c7218ec7664f9580e201d410b4f9386020c5c4b843ed87b20fb27c8c22b07a1) (q (ReplayFast.packedGroup 6 0x436630b86aaa1af05cc2845039844e40e24e8c55713a14356113818aa1a719d434450c982ba4322868c1ad03dd048e091811f042d433e5438ab720ea28da866c4a30a01432e80e81670676066a864c2270a2640e2863c55b086515ee11985290af61672862c1b1042d430e21e855096772cec24389a89f3b121c58a4b4d8b020544858802c8777084c2c283bb1f3a0e5a4d0c9a116fe26f42438b50934326842458489169926864dd848513413fd607484809f3b083c7ce81f3018e3fd2860c1df022942fe05490baa17b026408350bb8c1e0ae2843d0a5037a421c1cc509d834a1a642ac838d213a074a136c0e504da0bd20a5c13d029600b285cc045019142de25185049ddb1624287815f1dda166a85ac6930d5142ce84e81d08f2b1e543e550b1835a05040f850af8b2e3e4435350ada03e0bd2855c3e707ca1532854c0e905e9429e38985c72125429621f81bb0aa1428e2bb85290b39428621b909f8aa2084c23f5051a0a2074a84ec71d0ec5426e2e883f2a1330134064509782d220622d5c6e50b55425613182f0a12703a417950918dca1dda83ec07920f9423e0238bc7005942365e3809ca1173e442cb50898426041a843c2b9056a184481150858b8e116a841c07908454206136833100591ef60d287bca0ff06b40d7802ca0fb096c1525073836a085a3dec3a920e51e4e3de87928e571b94395507b8ede41e6375859aa0ef15742035075834a41ce34a838ca0e3183c15b506f85a63302836c7f30ed541ae0a28139005941a6131906786ce085417a5065818a413a81cc59b2072062a0a8c0c702a207c2831c5dd20c3010c1f5825320bf1cc43bf505d842a06627edc3d11fb6062a82dcfad06cd416604c87e6a0af058427b5055812a08d40805053836a0cd41cd50518e3e203a827c099020541360d586990719412e66182df1d4d41260b38366a08f025c816504580da09ca7d9cfb3080d410e0d98550a083069c2ad85458d26151281fc4370e2540ae0628104a04706f42a8501b978a074a805c1a703a53fce06e82f29fbb06940e94fdb8e2e1dba7e8c7a90ef53f3634985429f671aa47c8c7f30f8d3c1e3e987c49ddb1b843e24bc780d201ac10b484f84121f5a40dc5db2055206620485068dc71a4c37148178aba165a40acfc50192038417748138eca1f42405c7f30d552026127900a900b013477648038b123f423fec221178d1fde2888fcc8fdb092c81147cf85ae3fca3e1c30520350dde427837686d70dcc1b543d987b23c1a397c0411fb51b8e2c5872e87b70f6c7d9424384861b8a373c0451fb9166602086e6863b091c18e443587ba10d2203c5890b31100e1ed840286bf0f6c203426187920d7a122c24504c10976122825c84bf091412f443187ba10c2129c24304a50c8e1238322863f091c18f47bf878a3e421e8c3c507a11dce02083ec893b0f7c24e440587b6101224dc3df093512861ef84a08a8b162c2a247238ee61c8a3b8c7730ee11d963b987648ea71dcc3a942098f9e082238ec7cf0e391d9e3e787be8e2f1f3c38b47458ece1d12398c7670e611c0e3b387028dfb1d9c37e47b98f861ee23cfc7c30f3d1eae3e187aa8fd71fb43f547958fda1e523d7c7fd0f5d1fce40588088f7b202c3de476190161d8239ec80b0e791f4e40987d28dc3204c37047bb90261eea3d6c8130f591d7e409875e8e9b204c3a647e98fd21fca3e0c7e90f811ede3f487b68eb31fa43ac479b8fee1e6a3c7c7f70f1d1d063fb87408dff1fdc37f47b3900a1eca3ccc8050f311d5e40287568e4f200c39340139006004a3d1c8030f451b2640d86c89023205436447d790321b223eac8170d911f4e40886c88b571f542d547278fa616aa392c7d70b55082639282088e471c9c10447218e460822370c7210411004e370801287170f1c1c5438d878e0e322a1c58b0a8513d62c684f489e7163427944f78b1a13da23bc58f08ed11d62c78474885f0f74217443387ba10ca216c3dd0859127e1ef849e8b2b16242ca503d8456165a80ac29d20292a0614e8a80a013092c80445bb849a16ea806c3e720191f3611d87cc8ddf0f6437742b5849a0ad215cc24d05710ade12682b6888b0f9422244b787ce12da13ac24b04e909de12582768577093415d44bf87ce12fa25cc3e7097109c61258270866f093c19b42bd849a0af220ac3e3082912f61f384bca0430f8c81050178a4e405a7fdc5e31e05171e1268ffa8047171c011503b831240e63e487158ffa1c5281bc11b022a3f7c039503580820fca819c13520633eac1f947b18f9e1ec23a7c7fd0e9d40be814865ca05b08d4083502b8cba0fcc814c77d0fe9409e08783f0a04b1c343fa502380e2407c139502180ee17dc20a501f81ca0384016501d82ce0d922cbc5890b2d406e1838309132112ee1f384baa033037417a501782d2224280ac249009240242d68258a027087c1d09011834a074238fc7730e3d30ae11a81988b3716242cd4c299a7e390c0e28cb293ab1f243fdc7fd0ff50dce1b98c2913ae0dbc4ea4c2986f60dd453e437386fa0dcc1bc89f2909f30a4427837b111130a61be837910a9072e6148c2b0392072c6054c2b9856071460f4c29985230540e38c5a8bd301b4023809c80af17a402b500f864227e6084877487e30f6402081331f560fc225dc65309750dae4fc836aa007) (ReplayFast.packedGroup 6 0x275607b8dd68fd70c2c1838a928f9727542cd463d8f961fac31e52138c7637f2908c0dd045e041a907c03700c2467c8d3d1a700f54836322881aa41717cc2ff87d90fc23ebc3be92099f820fca903c109064548162e3845ea407480c1828b2f07622942901cab7075a2a4a900c03d22f745ec1f951ff8be617fa8fed1fd05b20b5c65551fd99320b6c6f051fb952e0ec451851f9845e04028fbc10f237947d6630869d18b547ce8f982d905823a828f9cf3d058a3a0a8f8c30f12a11c2e039870aa2b717448ad513d8a2244f2776c2271dd9420612790808667170c19951598b9e45628b2c28522c943ae01e83f2a1cb43ac87250f7844243da415c2fb1055474e11091d2a3df00fc129512b879644aa5b1c55916c5477e11b819882a316040a8416f82de477a1c5c3a9071540062639000a0ef088483b500d89a240328f6c0df090147ae74f82e71ca947a610582130209221e17c82f7110d20ae17b882aa3cf17441ec4c5398a60a2c14b8c3486bb19dc1ae4795815202941794475880e1e5423a51e58c7e115c0814233846616728f1c211041a07c28f0c1b3095e15d42a751df84d20d9a8eec29518a511de06b862f08ed319e63380f701ea3072633cc6701e2345a8edc22f01b6085a8ecc5f304bd475e06f8216a3ab08940c451d38ab2165a8e8c50d21a5473e1158225144947362b390a0a39702a415d51c981fa038484c51c7847a04128e2c32507720e5c10883608cd714b4335868ea387058c0cc51c1844207428dfc22103a546f63228320a377179c78151b987ea2cda8dbc5e7235d46d614e8258a26300cc89851b3807e1caa8d8c1e9213146be14e804904b145460889150a2ef042412387270646181c8bb472b8ba60a3c8a5872b04a546b61798276a35701041f987750212043c190826107e146a63bc8fe50c3144be149912ea34f3ebc37951a581520ae28aac2e504b9418614785d320c1452e2e9828f22a91c968a58724a3471f642fe51658be64592848c59316bd3fbe8488feea343107422f406788d2019a8cfc5f300c20a2412f519d8c1e0aea2a0c017057514fe2a0853f109d466e3078622a2c714ec8b1518387da460c3bf50e18a264382033c0670bea10123d4c51316851e9e4ea868a8f1f18243d387a90f1e1dec219800307dd46662d782baa32f175c1f5401380c2004a8c8d191026d465605b845ca32702cc3088444a3233f3c3bd83ec81ab3f3c3bd877281a7034c06a8012a31f41b43524a2786ca0d9c1948a2184d617224e4c9c9144e286c2ae8a20944f15642ad8a26a31b176c1f8516b8ee645ac3bf518b81362a9a8c4c7b30eed461e3188622a30b1dfc0e491838e1e04d28c0c7770dca1dfc37e85f100c617fc187807aa2ff192c34a8322a2fb092c12482a093a30ee41cb49c9939227444e5517ba12217fa8bcc687050e18024d9c9af136545de1c182baa2eb019c12f5173a2c61eac3a551718d0214528b7c5f100c610128b6c5f10c0145ae38781328e6f1d0439b51699fa20fca8b3c109063945961ac82e704b9458e089864d093d458689587d6a2bf177402183f2a2bb16f43384747821e010409987470641456e0bd83f093c70dbc1bd89e2a2b31a0c32e51578be2455631d85fea2a70a4c121515182fe04ca7dcc4570845002623480091f723ed28a7c5ff229b1f848a5c77d07d5452617d830b1595451e4c882f912dd45162f885fea2870c0c18b89e4a283193c7ff513f806e0fcc786807a9faf3f5c3c3511ba2361f82893c2b7224e0ad289ec15f21a644ee7e58188a273177c35b8670a26f1fa432e513580c601f2899c64f023613447ff513180c605ec03e42bd8c2202cc15e512f806a090a896c60b086141e683c8750935f144428989ae936726cc49a850f137544ae2c780d7041124a6494836f125544a62fb807704ed449e2db801f04ed44962f88402a247193c3385121824a194c19b511f965a0dd4577511d93260bec56650258c8a043c81283210e96042438687ef02660dec32e502586de0db409990250cb9446e3be83f286bf17c4031835ea00313e480051198c9a044c24e51178c8a1972806c64f201913d628884f4a22b0f1c34a87d2a2271d343b45111849a092c178510f8d2a1aa2886c32f024e442e3278352a213083c23f51078c2a117a057c0af014a117a0fac0c5045e07d2882c23707a9440e1fa852f0851440633a815f044e062438887ad09ee0ffc21150ff837a153a87ec0d901b600b21c5c1a50d2a0e2a87dc557080d43e61fa84e6a0eb0ec415590748047037401182f2a1ef15740e944f582be19d427a50f58ec22042877c2970516384a629cc5305320a346e54c5398a60a3c61847538ea61f42011c23b0f9a02a4126802304da0f541d982bb0b7e030c82ccfad005a0c9c1b24023a0b21f34054824d01ba43bc17a80230fce01140369009005a16dc15d90f3836a43c61958396a1df41643e680a901ba0ecc17a82bb0b6e40243f346e9815209343744b638ab62d8a876c221034e156480dd01b0b2d4276110909ca1930dd4864426186ea057433b8260a1d70b6c16a8ca8a1d30b6c16a8c96a1cf33ac1698dcca1cb384c1698d28a1c7438c78a86851f1d438e34086871e3143862888b54a1bf16e480450dd8b8e09342a980b1036e0aec2df802c9f4b3e9416a82d31a45436e14582971c11))) (q (q (ReplayFast.packedGroup 6 0x4b2a972c20d25c94c96501821b149d4c8e2eb913ea643029c0528216a63f34941618ea8a63b108c214852708294bd60b192f500594c6e19c839a833f149c0cf531985aa3a2a98bc36f12c505862868161261d283e2868a0ea62b08441b25313804a055a974cd4d1aa21a0c6a150898416422295dc51316353f7610692e89f53157483a8fa90ec60b6c38e8fdc93cb4aec17d830b13c93ea61d890751f52443a988d31112e20c2c566531185f60be44c94f078b123c1c8e9530f8ab2069c401530d87ce43fc48b4bc58aba2f1487b530b858a331a984cb29061626e2983c2d505a63232982c6dd107d4c0e1ba837b15dd4c060278fc4a1d3107422d4ff79fee0b641608e7a9fef39a41628ede9f473e8c7fb50e7a1d2439a97fc56d0a9d4ac61db92b0a5fb0ce415352b1865a3e6a953c85506ea2292420d2a710820c2c46b52a7861a0c3c41a52a1861e20da447d2a111b20c1444752a186120c344445261a4c24a9a927d24f254149369588309061e2582920d24d24814bee05f8104a5f3026c88152f788ae18fa97ac13b03314bce11484870b354bc62b3854ea5df057433b913aa5db083428252eb9e0609640248102a16303142c08103020a47a485881f1008e43f2974c21502094b9e30a863ea5cb085408352e387ea13a2970c58103ed4b7e125824f06c53f7e88a86950752201c353451f8a3e3f7a96ec32d072d3ade0b18eb6a5b702640d052d9809a055a96bc32906c54b561f383e30a01432612783e70ca6172283ed07920fa4322969c32906c94b46194901ca3bb146c8ee52cb82e2141a7efc4a51fbd47762528fd298a7477462952bfa5960c2c36c92bea5971b6456452c1a5960bdc17c8a8aa4774b0491d4ac9a57e0bec56440eb81d6085a967c5730aa14b3605682b8a5934b2417c82f7152d4b26567830514f54b0616a92c8a4874b04921480b875a089440592c6a5972b141828a70a5933a8415f8dfca58b4b2417b92c4a5932b241828a74a58f0eb41bd83d0a117422c887521b86f6486a962c2f915214b0e961830505ee2b32961ca7905f22a52960c2bf05aa3a9a61dc28f04f630ea7d3c29905060a346cc4cab9f4e32aa95fc98f257b0be44b652bb924e0be449545ab8b56451289dd13b0d1129b61c782b692cf187431f494b94da252c18282f712cd252e536894b05f22542536c30706160bec53652b9864a1c6295bc21b0aba144c355d08b0d554ad69528ab0a5670c2417e89d2a54f4a9c51b52b1956e0c1c4df52af86ea29fa956c15d0e2a1fec0c58299242d4aae1698d2aa55336c41618caca54f0c1c4a252a5860e26e2951c2270446256a927c309249d2f165e28596955b143c55652a1956a0c1c4de529f866e0d4a94ecd190d06347294dd29b192e0afc65c529b85a60b0c6ce5299928a0bec51e529785fa0c3c4b8529585fa0c3c4b1502b845e40aa949c93306162812948c20b0a9d2bf61bd836d15f94a3e168928d85ae32920adc15b03154a2e2ae83af0de918f624282270c794a261698d16a50f098c1505285864a2742941c15d06b93f7611083a51fb94a062a8854b036e3ffa93fc67509ed41e611382610a2641e293ed27d05fa0c344f2527d940a0be44f6527b9ffa451293cc11502e949de0618faca4eb19dc1ba868a8c7b18f42cd527381320a9a1fec66f07f949c67d6926f86ca048410b480b90161daa7e5cfcb031547ae8f586391cc20b9c756526d890a43228e1c5b50b66470a931c18b1f961a228bac17306cd1c169318d2881f71c1407d45f58bea45d2935c21f075e0f42934c51314f1499e0d39051216949969328f991e75499631b863b1e79498e31d8d1aa1b3157483b8f9121b14986184830f1271497e810807305dd497600083f296ef2dfc514850f16ed496e1c783c2a4b302cc22f5257861a0c3c4c45255861a0c3c4c95253836a022a928cadd05f626f2927c95f061e2ad21bec37d12653c6667682db1e314936187830912a949261d991caa28f451c186830f05fa259a91ecfa11dfe18dc77e51bd80ea09d27edc9df15260db453f4caba47a32aa4fcc9f923791cde8ec8737063117ae1128fda87fb0ff42f55235a49237aa912c0a7244947c68e583b51f891fae91a830f05fa0c244a547c38fd61f0c18691f0a49737f416d8ca0a4930b146d04acb9596491e18682fd061229b261ad23916c92b2e5658a9305f229da139c07704e530be617828518693c367868080a48b144c49952439c160b146d44cab9b5e0b0c655521d81c24872920caa1060e269a91fc5f3233e3ef42ff523d85b60b146495113844a444a91dcdfd058a369a91cca130a262d7a91bc21305e948d691a895d05ee25ba91ac2fb060e29da8a4c93305f627b28a3d149228d2b2e18282f715951fae3f587c312b948ce2b684a309c148c6379807aa45718dc7ad4d7fa45635fa917c51321d948b67bb86371ef148ae31d86391b1135fe6bf86371af948a607a8ca4909f19dc0ae884ea44f089c289859aa44b076c064522380d20bd283dc22b20f5488619e8364a227098488983d0a42b034c3f75213a426485470952138c6e484a90dc2252435487e10a8163243b02a4177503ba076166a90dc51320f5040610a81008deb40f437a87bea0f741ec3df4ffd9ffa01ea90cc6831f153c1e34c8f068f4f1e9c2cd52178cee1a2a90ac6391bf5) (ReplayFast.packedGroup 6 0x2ef631c848c975f2ef45d7536184f2418a5d7cc030bc62eba7e8c3f31fa24d7e2c5858d0c86126a9aec58f0b12123c5f0c77907d52e462c5858917212f36055802c973f02a40164b918d3a157a02acc0700aa2f845c840558b1e16245f58bcd00aa2e7c0bd87a10dfa03dc14a807ea6b70294055847ea6b3163c2c5860908594d2e03d86fd0f4130263c2879b17d703dc2474be198121e5c3c0934b17c2449420c8beaa24b163c2c6912498133024603534b80aa2e7c020858f0b12301c2e891ef87e6426e3bb8bf58f322fea148c29123dd2e6e050842e80ab015460344a18c6a123202ac4a117c201545fa8b9b0f2e30262c7858917f718ec2464b9b8b1e162c7e1842d085e18240508c0908ae2e6a02ac4a117c2111c02a4b7b823600b202ad09b17f6163c2c48b7b086e2cdc60484a117c201549a58c070c6a14cc9a5850b0dba04a4363858f0402081436c8b13141a1b545a8837b22754d2e9aa82330b3a288c9484b7ba13612845f080550b1616345bd934b26aa08cc2ce8a23041a14145a9534b97f63024603863516f6162c2c685210db22db25bdcbfb1812162c2c48c070c6a18fc5bd509b89420fd45f04bfb894211245f04bb18f361f72250c4a117622ef62c7858922be2ef43bb8799061e123a5dec58f0b124d2a250c58f0b1616342c4824900a6426c5cd8c070ba24d645c8863b091a1e5c3cc87811f861e8c3bb83f3000600147da842f17d62fd41f1806f015600b408d811917f62ef432684a0a13700f42c7858901ea123c3cc87772136301a9acc58f0b1203dc24787990eee479c60353578c9a0c8215ec2bd08fd4426884859ca6ab08e42ce52a9a5520b4c15f8ccaa6a73e5413b535187ce129c80f534d85ea4d3417850b3834a42cc3de534f85e20bcc0728274a69b038415d534ba2be1de42465349892a1de63cd8778843b08741d880b903a5053e09f814f203d4d1e1d790e0a68b19d4288868aa687102440cc81926830854240527f82be144493f533f88123fd2040c2290916166a03fc081000201fa0d7c60d088905160a28139203e085c0d7906aa67b4444016901f00da0bd299dca9512be0c5c55a533984f60a2c719510d8b861714886802ca2bb177c8ae8622a66f0f941f085bf0b66188c22d53158c9e12da92bd3150616495a98ad31513114cc618589bca62b0c344d35257a4ae2c72941d255165949ee2d685b70c45404e10e83b10172499a09bc129202504c609b800502612c5e03186370b9a0a6493d4b01852e0a147144a4b94962c041d48b1694d30e8c53442938bba4cda0f5c1eb052544061119314a0970dd494142738bee09ca29fc58b0a7d3f9e286910095671af435b8354942b18647f383ea85c3012455642df942a2d82165d33105960b8416682dd19250b2e16f8c99059632ea16fc2df20952aa67a182851c8527765598aa90a222772906cb1b149a156458c51a7838e04d4008c01101753a9e01e920c955b178c12c42c99d4e0b224edcaad13c214344ed4aad8a262ab2825c2cf05c2367a753d04b1b520b3c65242c99d4e348c1648e0a960f13e40934a45948a2c1a8cfc22b044228c2896c0a322593e9e8cf803100c2469a615c163185530ee3c58422985f3e9c61d8c2ea66f175c2e88e128bb3174c2ec85dd1ecd483e144920ea66b142429b4293809a1334511427f8c86197a13ec27d18ba30cc13f8c3884fb09f46ef82891b2509f613e82931c8d492e17c8a6ea0970b2c8254f0d87b200dc786481b8082206a25ec6530979454e01a8080a0bf317c7a68de11e5200dc8f3905f22a52b861d28ae0960f2c1c5274ea3a4960b5468d82d32495272e4e58ea2960f0e945835333849209540165303a6062812992cb1f25774aec4ff4ea39d464c92998ccff1d160b246f052a7824612e2885c3ab073e291a428c851221543860d3855923812d6633684e090a321441bd92a6948b0eac1cf8a44942b2d642878a14941f43845078a10a4ef02fc93b4a27a5be289a510d2df02e645d49698a20a6570f8c1f0842093973a8c112821f1395204e83b88130f79442e99588608f9714343e591d0a1a7026c1524ac7a2160c5c5634c5199c203c46284eed834e3bb27e5c15f1f96434a997c48716254b860a992e0a65b144c40b5315844a086c49e510b958e0bfc56f4f7b9ef61a0c7bb50978fe61a8a07dc0fb080d1e9e33a850d0f4d40162939096897b049425e4f93828e401a592ca51060628ea56bc325262a0e5a563cb2f06062b3a4b4d0c9221524a64b4892912fb0dec1ba897492d3264c49a836d12f90c06563830112d12b1e563830305fe2c92563cac7062e2b5a180c98b060226c256acad51f262cb417f8adc9f273e4c8024ad595aa26f28a1d32d228624ac1808926a65b281449982ff13d912fe2b684bf09c92b567c9899293f7144c2888ad4936705dc4d949c5938e0dbc4e249f193f60dbc4f84851a54e0dbc428532b91b60db445852539ac218ec6ae508b8aba422a5bbc1b924a52dc6021803f1ae9288e08d815694332ddc5b88a1914452dc6289851116e128662868a18a65318dc79d4c7398e618ec31b8c6a98e731a431c8c72a23f037c23e49f793ee0dbc5024afd95fa447a916d22d0c7618e47c34ea38456088411389c682df05bc82c4e599d460b9c72c4101841a0402993cb2f14a20ea458452cba5aa)) (q (ReplayFast.packedGroup 6 0x38c23f40e787c216342c48819120e2d5425583fb08f6120422180e680ab10d421680550b1a16245ff8bf726be1e943d985150d0a2f223f2c7e50b1e16248dc49ad836e00b221ec43d0b911f9621a84290b1e16242c68b3f0c6a10d43f2923313592bee2b684e0935b163c2c48b368fcb163c2c4858d167e10643c8d0cd166d11e610984790aa51e0e2bb8b348c6b16343c1858b0c6a10d45a986d916da1b7459185770b3a08f418b89ac8f0710d431a879108121e0c2c784350c6a1e44204858b214608f44cd86dd16221b643dac31716911e463c890a3041a141a3c8c50726821e0a3c6c58f0b161634106820f11222cf420584808f07163c2c58b348c6b16242c5858f168e16345b5843517f6206221cc4390b91157e10a8508893706f42a94435886a18d42c7858d0b12157c24d8783167e2cdc5a784a30ade152a3c1c49b0abe10d431a858d0b121e0c5aa8b750ade427a3c3c5730a951e0e31a84350f05157e21a86350abe1e0e2c7858b0b12146c59b878316b5157e21a80550b1a16245aa852d16e6196c2c68589086a163c59f858b16d618d423f847b0426105c2af8550886b148421a85290a4247342c7858d1665157e21680550836157c5ee8b9917191e0e23d847f09f2084c2a94635893610dc2c686350b1e462231ac49b086e14842c785890ac3146c59b449b893610d22afc41708362e345ee8bf7006e176c7e844a186ea1c6457d449b8b16162428d852116b5124e00b9312885b126c2af8055085a124c2508b9326d618d45f244a185b610b224dc4a1082e126a2afc4a10936105c02a842d09262f6c02a8be10859131e13c8258894310b431a84a100aa163c2c4848d0f2e1e743c087c1224a2e445f344a180aa10b4249863517ca157c2168635175d126e02a842d092618d42c7858909422f945f0849b0abe449426387848abf2f4c2238be28937173c5fe849b17cd131e3cd848c8943015421686350b1e1624250848d0f0e1e72250c055085a124c5ec84a1172e131c22a8bfc898f0154216849317b218d42e7869d0fca112c5f744a180aa10b42498bd9094210645c544a180aa10b42498bd90c6a468c5f2879d17de1f045c8844717f9124e2e784a0885b01545c1842d0b9e2f7c5f98c010b1a16241f587750f021e8c892935f17d22fe427c843526de159c2608b54886b162c2c6858926c62d4a216cb83098e124c2b0845108b20fdc2168bdb17aa163c2c5858918122eec21a87910f1a1f043cc855f091a1a6c8c3442d88a22f542c7858b0b12181c5fa842c8c17013c064456188a2116402a85cf07ee163c2c5858907d64d743ba877f0ef61ddc07687810f461cc43e08799224a4d7c24686310c162fc45f18bed0ac2157c27c81bf0d36188c2de841b26ce2e24852912f0192013c5d3460ba2e20152263cb83098e124c3058b9317aa2e6c3c687830f32468c5c2841b26e5182e02a85cf26d1131e02a85cf0b1e162484d80551706124c226858f0b1616342c48b9317b6182c5e9841b170a468c3cb879d0f461f049af856117ae071c27c8b9d098e4d9421b8b328f0f1edc5d244939706015424984510f0e2f648b88bee89272e0c02a85cf09262f645cb80f526b9124e5c180550b9e2fcc5d28b9309261ed25c1d36d171e115c2248b83172e2fbc5cd878d0f061e648d18b8b08322ef25c1cb870f2e1e047e18b9517362e0a5cac41d0b1a4dc45c44b87883a2fac3c687831706468c20b9125170d2e0e20e858d17060d7c20b8b9497d710745f591a317362e225f5c58f0b122fac5c1537186be105c5f151a38b1e16248d14c098b1e162c2c68589239646948118713167a14845a34b8fa6da30042c78589083a2e3c20b8be9181244929b6c0550f0f163c2c487871749039e073802c9687163c2c6858916861b5459f53598c1a17228f7c79b0f09468e079848ea2e3173c2c7858923de163c2c58589000610bc5facbf50f19182e892878509271e6c2c785890c7603d424944358b1e162c051860b08692fee2c7858b0b1a16245b58409168d1f9630493590fca18625f2c58f0b124d6424687990f192ef68928be4975f44943c2879b0b1e16242464ba58b1a16248b8449b8be24494340878123450fde1fb849b175e2ef45d2844d17a92e962f18ba526e22f725dec49b175e163c2c48bdf17f64db43cb8bbca6db3f0c9ac936b889e2f525fdcbaf17260b6c5ef449b975e2f745d780550b1e16342c4849b17b21a0428a87878f6a1e6c5fd449b8b1e162c2c685890f0e2f5c321849b17ea1e923c3cbdb26ea16c42c7858d0f0e44945e984f926da4d9a3c3cbe117be11445c9858b0b121e1c3e08561038e4dac5ce537597b62f845ef85e3174a4dc45ea5373a24a2f4a9b8c58f0b16162431d848d0f2e1e7c7e187e1085a16948a5536b8b6240045e985f10bc62e9489287810fb2452a5f0c58f0b1218d4246879d0f822e425d7d36b175d12865f084a0a6df163c2c6845b26db10dc8c4d189166512862c7858909414dae2e593698b1e162484dd09b07d54d9e2c5858d0b1212dc9b1c52916d546262c7858d0b1214a459f4bf38b1a162434083eb231214525cdc58f0b162e6a5ccc58f0b16151c5f983d90eea3f0c9ac842f1806028422c8b98975f172c5d7858f0b124d8c1f553658b1e162c2c68589166a2d4c5ad84090a42107a9b1c7770f32) (ReplayFast.packedGroup 6 0x3d468290631949286e67282d31b8d28362438a0c942f285c28992b4942f24cc18389de942b08dc865910482b714440af815b24fd037e06f847e9423183c8e5452b8a564d521e4c3c90cee1f5a505c16723790a1e3228286940340c409849f5873a0b448fe49e79fde479a4e7c0f118c126b611b873a8a431484810499b8bce09624ccc383078514d613182f488f314d423c49078ab6499a15ec2b501c60af211fca65128a28f411f82ff164923964db82ff164d1aee35d846291c323844728a2891d70c3c49a48e18d9a23ac50388e1061624d2470c8e1139e240e06e902a91c323944708a2891cb23ac47248e1920628b44758a07075e2384512855d239e241c04c8103016e266450f92e724cd2666105863f08b211442a8490791d6281c18289e0920723ac50380dd060a42f44f048eb91d6008c49a48eb861e1b6c51448e191c224d41878a290db60c2c50348e18db2238451448e5861a281a470d2db06122782167c75f0aba06943de83a9221e0b3c87b489195fa28a240cc04716f51f961e4815d0e451e963d2892d0db60c3c50947b580ae108a3d9c7b30db6284a3d9c7a5125a122c36e8a108f4b1b6c50982fd0046279a3c8c3bd1ff11e3608993568f0717c439546c79a521b163418d2c8c6b49e410b45e588ba06bc232456b87ee0d3a2b4c5dd0ba63b9a2b2c5d70ba2176c7c7456185ea2b2a2a4cf2b1e7211a479845219fa61e2a28cc16b24dd13761938360899f41fc0f744818a6611e604d819c88230fac8149158881b16a42d3914d0bfa196450a42878be60d6414386010fb23ebc0848245001a0c821fdc3f5134d0816321849e8403157411090ae836f088480d405580aa06dc102858f0b1a08042908b3284730cf438c420180aa14a40db4055836e015410082390ace1b3c2f2859d04161b542a7864f099e19c211cc055040208142c7858b0472137459a4201836e08142c7858b04021e0c11cc58f040a162c0db86dd1622167411e86d90f6a266a100c1b700aa0fec2d985b50bbe103423c820b041a08e4240854f0aa20804258850708ca10a420884a08903159c0db447988f206da206c1b7081a11e62b3859c881b08142c781b70946082c206854f0aca295a206c58d036e128c102858f14b212c42b3805507f6107c214806f0bbe16d42d98551094211921fdc1b70946081402a858f0b1a11e42dc83fb041a08e4206889114b110364488201836e1b3c36e820500aa195c362858f040216345878b4514160ebc5a186d906f610345a04479836e081402a858f0b1a11e4327848116661594948859c894715ac119448180aa193c0db850504224bc223cc1b7040a01542c7858d08f2120447284a311c1120602a81b708f20f9c1fd820b0d9e172424085652185120602a8481036d11e61fd820b08f2153c2b284818daa19c223cc5690a9d0fee2ce86d50d5e159433841b78b12163c1028b37040a163c2c58589168e23b4475858d167e12042088055094606dc26e83fb0a9e06ee0dd89ac836f16342c4858f040a2cfc28d858b168e128c240841111da23ac2148519037606dc016804708f114662c685890b1e081459f858b168e128c97f44a1808a2f32240c2050902163c2c4858b168e16343c88b3e890316342c4858f0ac22cfa23cc56d09c511061a38341072d10b682886a6840b11049a1842d040a16342c490a10ada2d52221c6d30d9a19c2220c42d040a110c02a868d214210dc35784d508f611fc2208671041e038c27c90010a6e3ffc20d8019238510f623c8536885b4734102440d8c72463c1e842058c6a081420686dd087a12049a18481085a15dc9aa44818a3214ac216443d881a1b7436782050c6a19e422180550ce210f42908533085910f602a85e5081a1b7410286350b1616349a18b23085a0de48c58428887308ec1ea440d8c6a08142c585890b1a2dac20493430a36401421e8a1b097a1282102c63500aa195c363858b040208142c68589081a2dac2049343200a12042858a1b01be498c07b89b4881b18d42c686d90b1615245b686390d9e19e42218055081a14a433885df179510362c686d90b1615245b6863900aa10e42ef840c887316342c58903120a1b3c31a86790886015433890a30aee1e3421c91088c6b18d42c5858d0b122dac36a8b6e8c6b152402a858b0b122df434693428a9314849a144a989520dec1b789f4895328041ba8aea8887110c25485488abf1a9c83683d08a9316342c580550cca2d4a254c0550c9e11e6204843c888701543278437088311ec23c847e887b157c24044358a36107a216c58b0b1a2c8c1bd8a16881b18ec60143f78b6a171433840e787ca177c9ac4055881a015431a843507ee163c96a80e7084210b42ce820b041a15442a78891095e238421e442d8c6a159c02a44218aca42dc106859c881b10d402a86dd0c6a163c2c680e716662c3c2b2859d0db208f45a083171331039e02a91cd0c69015602a87e50c6a10d42c6858901ce10342048afb16a9103607384350b1a16242808b550c6a015421a8afa81cf01543f28635086a16342c483e701ce108440c890716aa12ac23d8481088615242a3820f211e13a2073c3e70fca18d41fb858d0b121024205890716aa12a42e4844108fe084c2b6855080ab1f9431a84350b1a16241f0805501ce1024206890716aa12ac1fd802d0886)))) (q (q (ReplayFast.packedGroup 6 0xf8c04e9105027606340c98951005a4c84066c0f51a4100061ce834f0e52011c12180a3083609e404d8099053a00041b1853e80030e741a783cf0cfe1a147bf8e6306b21d5c7c1811b0002288c7fc92bb094612e436c8719260500061ac8c05180e04a41e784cd02a63e342c9866f06fe06040bc8001063e168c2d3864b07d61dd43bb8faf0f32091412e8495001a0334174831d0fae0e1c104431f86420c7c002838507da295c3bb8fc50f32296407a849480031d2c3a4877d0e6a0fac1f6859f00020912337c7550eb604243be83eb07da168c002832089a31ca402383cf073a028c20d806f07c60d2c70489f3049617dc521827901361344701875706ae0dd489487ab0cde19940a185c9005a407c15882f28f571e944ff44d189a240345118ff909464aea3abc64d02264d5c3a587490f561d5c24e851106fd290e2fb824b008e01bc1f18a1f84e628b43c587190e1602cc82c49f3879e0a846cc828106b20d8c395c39d09be29f2394c3cf073a090c051841b06a20d3432b85e7235e0d8c29f83bb1a820a041ac84df15de29f404d89f30a261b64576453f80920f3c1ce8e5b05020d6426f8aef14fa18fc04c82d70582348475286331f890eee0878041073a05fc09983f10e0e168c2eb81090e8e0c8c1ac8383070a287c7308a111c39090e05184190836090c7ae8ee70d0a3da41dd8de906960d041a385e71aee3b0c79391af02fe0f3c727836305020d6426f8a7d013627ca1ddc2430832106c03783e305a23c9c16982bf05aa341c7488f67008a093450880a9217e11441db802d0dce1c4c7e28099203203f409185208487106420d83bb1dca1a047758243067a0d04521424388320eec20d8ee50d023bac29f91b708320eec759841b1dca1a047758ee31b7a0a3c57283491ab600fc08782430e561ca42d3810906460e0c16982bf05aa336c7358a111dd12b961dd84191487290c6de453f88320eec20d8ee50d023bac7718e290be614fc6de872b007e356c1a48a4385a23b4229fc34b068e179c29f46338c1e3e6c2fdd19d056e02b417a453f88323b44024824900de0f8c16c82d7058209647748cdb1cd6026485f8fc51f9241fc28bc45903e50eee051841908361a1c14b86831ec20eec6f3804906820d1c2f38ec11e460f3c8d78e4d06b20d8c26f8aef14fa18fc04c82d7058234147478a111f363f1226fc6d107aa3fe436d820b14860e5c57283a915fd131e96985c88777106420d86870d063d8426383bb1d81131e34386831ec23d5c14b82d305a20afc16a8d051e463a3c7af83490c1e472c5b88d750706090c395810f0e52169c90343bb867a0b4479140a38832131c05183bb1eb21a1c77143bb8146131c1dd85fb0c6e1a043438eff1e02137c2478dc289bf19e41a58341068e494c75a8ed70082043c1f883f30a221dd43bf87a30e1e446409a8ef70392193c77d84cb22710eee05184c71dfa1a147bf8b111bf60d2c1a08d7d1d8e05fc08783f10b461d1c1ab83590e5e3952051c4190c760eec0518dcb1dce123e184906281470eec31c863b098e106434280a31bd23da47b3848f0c7218ec20c8f670bbe18c415f919b1d21123e35c82d11e4d028e26386850cfe0eec31d867915f62c4470a86ad162218ec31884df0bbe01bc05180411a720d246ef86230c1e0b046d644898f2a4cf2051c63b1c1e18c42ef863307da1dd43bd87771f861edc3cc8b231be6028c244912d233636b2051c593175a123c233846d0c4649ec303860f082a36b427580a30a2e10cc0c081790a7d2c8e306862289bf2c4435b915d01ab132c26f8e031a72010406a915096230a2c8314afb8c72484c8779062877718e431d84c708320eec7d090e31ece0d2c1a08d891f2e05fc08783f10b461d1c1ab83591cc21cbe14e878a8777131c58883bb0e5e0264170472f8bc6012412c809b053a2bea1ddc63b08323b9c2f18049049218c403783e30a260b8404c829d0e5e33a41dd82f1061e18c417e91470dba25b21ddc0a9217e183c5088fc505ea0eec311472f8bc618ec31882d705863b7473c8347068a0ce43078f1724a63ae4311872f0d7a3c3a588c5e30092131c12c85e30cf2026c04c829d15f60dec289851106ea0bf41878b11125245d44c54b118dba25b4834897895f718c417e830f061a249c49582f10da2466a575c0f514b334ac1a58c8a94af3abc1a58d4c943f398c723834b143e3502516c2730f16424c38c9020943f01043b9877f0e1e04cc098810f038a33524fcc341067e362c6958f691e9e01040e29190926f3eac09844c78832106c9168a2d14ae287c2f189f9098e24da4fcd22d143e3ddc7ab8f7b0bf60d2c1a083471af63b1479c810f13f2345c0e28041206527e602084591eea46141f94937883610645168a1f14ae48b433c863b1eba29646908ffb08b2026c04c829d1f0a396c4fc8f4315f63e243508aeb06ae0dd418789290da224da57dcf851eba0d2c1a08d831d9201040e48fd907d92bae35085db07d61dd43bd8faf0fd20b0432f8ea50b4e455485f4a59883610647ae8aad053a396c52c89f9868e0d1419c8f891b063b24377810f06b227e252cc2d71e85295e5168049143f28941458a1e945b3be431d8f08944b37e431d8e08943f287c31d90631eb9287e8318f56942f09cc01186db0dba285c50d90db143e4a246fc4a1f92ba) (q (ReplayFast.packedGroup 6 0x35636e8b1d1426144411286cf16ae2d9c20784091672035407185550b3a08f492b40e381c63c3c3408f1281c7163c1e2857d0ace29745ae83af24d61a4c3b787710abe1d9c33d86810dc61b242358efc81ab1b3c5b386dd163a23ec32b80d50aaa15f42b38a5d16ba0ebc349855e81ab1174232859d000a4bb2000c24316220002002c64f01cd000e7bb91ff1ca50006051841b00021a1c14b868301aa04c41e781791c1a34d40238343031a17cc6cb8003000a09cc0e082e5012e0912002c00302f2106c0008687031a17cc6cb824b0d06383406a8d350686011c09883cf052e028c03783e301320914172912920b205e420d80010d0e1a0c70680d51a6a0d0c6db818d0be6365c051829702620f3c04c8003048a0b9489483570b4e1c648998e0102260c843a5877d2042092c12185d100de0f8c01280e307e611fc01e84a11949000e0bc841b00021a1c0c685f31b2e17bc2d385a50d06383406a8d35068636dc098867d0486174439f874302121df4002832106b60d5c0019128800b000412185d1000a0fca001c73f0f460424125841b17522eac6fc806f07fe0f8c1918389070e0e143ea87d71b521ebc1769057000637c40598819093a3802001c7430efa1cfc7e18ba917560fcc001803d0862329423686e9043208220c6c0010d0e106c34181791c1a035469a834302620f3c14b82430ba2028c2ff87d90fc604243ae8745031a0ba41ab878b22520264172824485d3106c6db8047079e0dfc0bb81c10132091417291290e3244cc3c68e00848b37e41ce831901ea0b641608ca51c1636a450880a91f3642620e0c06f04e6027417280ed0631063600082970146090c2e885ff0fc21df43ec8faf02f2106c34386831c1a035469a83431b6e365c1ac925d048905e600086870d06106c06a8131079e0e7414b82430ba2028c33c81790696179c1a091af06c6354c69f85f306b217fc39584df0fb2026c04c89291f5e0bec12e417980021a1c341841b01aa04c414b82430ba2028c6c3833f1d960b647c585e3235e397c2f983590bfe1f647d78245001a05e2098c131031a361c1a28f46831b0d2c1a38d6c826338346ed83491a69035600086830d0e090c051841b01aa04c47068ddb067a36dc0878041052e17441f987750eee042437285ff0b4e0c841ba83f082631a0c343841b02620d0419c8f468263090c0208683052e1a1c2e880a3083604c4765810f031a0fbc0bc8f8a831b106c3ba877702121b942ff85a70be60c8472f83570e5d05e620d8ecb052e178c8d78e5f0be60d642ff87d91f5e04248b2825d063a3aa4172838320e104c602082970ba2106c1a385e71d7646bc0878e430be60d642ff87d90fc23ebc084877d22ca097418e83ef1d0a0b941c190711e89035600082970d0e090c0518419083601bc1f1839d079e04c406a8179008a092401681c1021604a42e8834107e20dd40c641c187c601bc1248049005a042c02081290d0e174420d83510bce46bc12c8099019206fc1f987750efe1ddc084870f0dca04bc2ff83750b4e17cc1908e2281ab0f8c03780a3048600043438297026205e41248049005a042c09485d1083607042f38341235e03540e28c2919a617cc1ac85ff0fb20e948b340d58146090c0008687052e04c40bc841b03820d042f391af06c60f3c34182d905ae0b0469180d519a6330c1ac863309be28fa0e0c6830d0e0b5c69241798252106c1a6928d049e01042e8841b00de0f8c022802d021604941938e0107e61dd43bf87770f461c3c37281350bfe07242d385f31c0e12746cb84eb2252408422787128263090c020812900021a0c14b86870ba2028c20d83f30eee1b9416b85ff0be603540548131058236a2098c13106820b04754413186a2179c8d782c11c3503566928ca5236e32ca000c2430146106420d806f07c6000412780d51c1201241a08339067e3e247a18d830bb60f3c0bc8375031a00b420d82d70261064e0e0810d02690636092832709ca2ba436d8af682f301041f88a010216071401681319a4202a41608ea481ab000434280d5067e0d0c70a40d58d0a000406a8d390682362a06ac0010d0a04c412782430146106433c817f01aa01241a08f4f13f2010403783e30ee61dfc3878133021600b405482c11d5d03560bf813106aa377c0bc8651079e383c06a87ab2272441431f8b1c82630cf419c8e148003090c20d806f07c600047648db90d0a09240248ecf06960d1c6ab8ebd00821dcc0bf877f0e1e04c409981c50216335401680a9058239920bcc1c9126e1dca000c243083600040bc84d10326128c0c68d390082043c0bf916a831b134418f829d05d20d640c644d18bb61a143228d830082043c81383f306ea403a0c9c193094738247c483471e85064e0bc8193063e0ba41ab83590f16063218fcd71068e362a174c10f02fe0fc42d18746831b391c1a3818c832734e4087817f07e2168c3a3835706b21e2c6cc417982f21a140c9834b0692377a0c9ce15068a3d3a0bcce09068a3d0a000c0a3083601bc1f1839d079e1ca402384d1069e09240008179050206342fb8a1e831b396c3428e6282f30d3c1248047025219e403783e305d202740bc9105027606340c9868512a200b49908aeb1efd0ba604b843915260ba431f8ffb1fb90ba6549836b0c7e0d842f191ae82f3106c7bb804700de) (ReplayFast.packedGroup 6 0xc865808e4e85d309e4170817983d606340bc8d98848b35041a58e62831b0a040c64243876e3f120f5c2970319070630785fa832728142898b2882670a14654413187c6103c8ee85c881f3263c286898a801b106c000800d0136025c04880d5026218fc170818d0c36259c07c41318f861fac88283b3142a1e2c0c682f505e20964077c0e1233103560518001001a024404b809b08360f8c06a895d0f861fac36e910501de2ac41d983bd214e498454d80b9090e338206ac0a30486000400680d50122025c04d841b07c618fc36d82e11296418c07185df01de186c17480f98bee03e2077d1110f2a42e40b181471fe10356048809b08363c2407780d481f3282c12240ef80760a141478e2f235e371a06ac41b00760964250400d8002090c051841b01aa0034077808d013203e4099851300760964098413395620bdc1828adb00462ca207cc9df05ee0c144f68023140903be33c800d01aa000412180a3083601bc0f580491502027413c84a314320c9c20481c100aa03e407780f5026611b467441338ba20fac3ba877f0eee042438786e508d617fc1a583470682169c2f985ef1a7a389c5d98e210082043c0c98323064204cc1c4884e8383094477e81c10ba21a042f98f010bfe0d2c3f08d5d0efa40d2251c2791e1238bc180c5d10be6453a0f5c0010486106c18081eb0943418c6e341eb8602090c00080a301aa00340f5867914321024831832701ea325c236c46d0a262832236c30b05f62ca456d83858f2a1e4485c4327a48a26e2180c00d0002028c20c841b00de09e40c6809d0f86011450b41eb9dfa41846e141319e1241846e3400d8c7e0c0417083270c7e0c042f1824902621b6c06a80010486028c20d806f07c609e404c829d0d9a003485d802d070a07ac210c61b063d0e1633c8421070a05b428284a705f24c92210cfe11c5d0e164f282fb135d07ae0f58384863f0f8c207816d063d07ae4fd89e4801b07ac1a0834b068e10842e8800d07d6169c33985f30bde1dd45d98bb51a7a38847138109021e46ac191874f07121f520f5c43707d61dd43bf877b0eee042438787e90dca11b42358eb91e2e191432f84a1068a3b743508f0f074e0c8c0898f0503d60b5c67444a19e2e3ae432283511ac2043c2cc8323037e2662235c46b0bfd11b621b8339067e0034210846b8be638bc3408e3688433b7416b8ce901520b0473c400d87d61ddc37287751f5e10842ff800d1c663b7412f82d705ce33a40548e7888430fac3bf87770e1e1b942ff8edd1ac2010409a82d7039233a422c8f0e864f18fc18085e302620c9c07091b505e90c9e31f83010bc6092409880010486028c20d806f07c64cf482c810b0e5e406417a82f1064e0274109919d0bda09e41c1832b072e0d1c21084378bb6174478b442187d61dd43bb81090dca17fc75c8f17070f191419143859e1238bc1adc5d124150c9e1f182f505e20854039860f063f141425985c8860304c436d80d50002090c20d83e306020c7c13c82a10bee0c9c3ca933d0c7e418c6e380e30bbe0d6c228870a86b705b428284b3094e110a193c2a10bee45f404c841b00de0f8c894816f0156029423f84151fa613fc99080c104810c7e18081310c7e03540008243083601bc04e831f2032063485f90631b8e36446ce82e713a6144c53a431f87c6092c139878b0f2a4162180c1310c7e035400082430146106c1f189670c360ba412585f70b921904180827920c6371c64b8dcb01c600f42e8864f0cca19441f98dc51b661dd408987a3141e0c76275849c860301bc04e8fdd04890ba60c69063192e372c6c8803d0ba217cc8bd424587c6092c2fb84c70f1504c636d863f01aa000412184190836006400d802f008a011c0248093011a186c4b38131048a063418383050a4224ac50d8409135d09168318dc7192e370c07a823f92b6144c492418d82f236441428dca826304c41a986532192103c25d84bf09d104c61f1864f0b9217dc22184cb07da1dfc38787030262418c0bcc28f267104c66e48c971b8634c407a91a681ab1b642c880010486028c20d806f01aa3be478485d1026205e467241319e12174477c8591008a04c42e880ed013a09e48318dc7150238bc17d920a81ab028c121800101aa063420d86dd0aaa1674037804501fe0274122827920c6372c0378045083615542ce80ff013a09e436782330dba16442e883eb0eea1ddc7e186e50f3217fc2d285f30382125412290b9013e02ac3ca8dc1047e431c563424581fe083c54082f5228d07066e18a811c59063605182430002035420d86dd0b2201bc0c681c101da026412282e90ba21a041f587770f32125478091bb1b850ba677e8dcb092a3fec3cc8f150eee465a122d06322be0a3c3bb8efd0f3212520e0c57724ad0636022859d1e1e03fc2e8809d07d609e43bb90630dca37242ff8a810be638c2073cf15050a38d2071cdcb0d02373a06ac419083601e406a8591214615dc107823d08ba119407380e31e1e339c77d85d102f303d4098d34907d5039e36786dd137e28ac563851105e62de420480b301cd038e851823d041e08642bd86dd07fe038c275815b139a450c2ad82f5143a40fc81040e38b221b742bd90a3047a038c10780e7081210dc531855b16d9039e36e81af0842408417a830081c7083c059843f05e608fc2ad88e515b1))) (q (q (ReplayFast.packedGroup 6 0xb546e342818f2a42e2023c16d083601bc1f18047015e0064012802b013a08dc0b180a38276066a023c6d700de1e2c0b6841b008e005c50a809c808f1e2c0b6841b0dba0c4c31f82810122011402380a302e628647d240a388360c4c0b68281008a32ac3c58365064a10649024047808e0244189841b242648b491e8d7f051605fc05189e0850301bc2fb878b04e6092c1f1809d005a3eb411b9037033505b636e83e3011a026411d86d702da092c139878b01ba1f347f9879524e207aa0b6c099011a025c189863f0832106c1f180e7015e0094015905b050248b491e82e902da141408d8d7f02fe00344f0428181320a0455a8ab114fe144c1ba8dc720c63b92189c63f08360f8c124804907d6026418983270dba1b5c011827301ce02bc1408ab515620094289905b14fe0dd401d8258864f0c4c1f580990c7e00341938ab508db0c1459643278c7e0fac189809908361a3c33585e7235e039c5504313a47a106c91683eb0132025c189843900460d14959817f1afd0c4e20d832708da1a3c91e922d07d6026404b831302fe35fc1a29265079e0c2454a4313940e0c4c4f04327a47a106c91683eb0132025c2f3834b1afe0d1c0bf9265087246bc1e780e713ad064e193830b032511b6916923d0d0e438c34286391efd0c5618a933a88d708b40a2819a862b11ac18a8313132511ae4de831116590fae1f5800d0c7e103c216c66b24ad103e941925526610fae006863f0832106c1f5809b053a02bc012840f022e04641a2834b027e42641ea868f041e0bd41cb82b524a21f3c932440f8c7e10b41ea820f0dae0bd4207442d8c7e0d1c1de83b30d1e42e422f85c705e2103e928840da45a35fc91e817f11d50fae024806f013a441411b834503361fac10a81670f160bd21ddd32524590e26091832183d60412180c4a709c90ba64ed89dc8503026404b89de848b003455a40af81ce02bc12285d105d20c0431d828105aa0b6c1f587770dca0b142ff85f3192207ac6c74281815e0a04180c30105d202bc12285d101ce0e2472b85f3064217fc8bc923c86431f843be832103d648ea1c4c5d101ce18dc16a8d950be617fc3f0877d058a369c0f590eb19410c0620d922d05d202bc12283011c160b4c69181eb24850c062e880e708360b5416d8d97194a482c17381eb1b510ba61748245015e18dc2e880e705de039c06a42e987c601bc1248049005a02bc12285d101ce106c1748e571ef217cc18083890c021f643f08faf0efa0c840548ea105ce48221c4c68724790c0605782e91cae17cc20d8f79048a174407385ff0fc21df419083010d0e3bfa190c5d121d6346a180c2e91cae0f8c0378249009200b431f841b0152487475082c105ce3cf456e83470d1d0ba60578281848a1744073841b0c760a0472e82e905df453430242e98d0e38d2140c0af0c7609140738300848b106403783e305d20914749824d03d6342416982811bd5091620c82e9048a0afc6f5424588320ba472882e7015e3d6c31d80e7048a0b0c684424587c601bc1248049005a106420d8f5f0c7e487453b809b13da3ba40bf86871af2091456e42e9815e18fc0738419083601bc1f1863705aa0b6c16282d905d248d465e8e7d049201241a3802d0d1e3a5490e8ab501324942174c41900de0f8c12681eb19360a060249259005907ae126806f07c601145cf40af815e094487280af00de0f8c0228281005a09340f54281815207ae16a818d857e3ab2057c3e3031a092402490ad07c601bc1248049005a10640f5841b015e48b431f80e723d60a0404b809913a62b2c36e8a750dae49a2140d22d0c7e0c3c3f5914701361b74493923d12da05fc2898d7f12e209161a5868e83d702cc054845e815f0f8c0378249009200b431f8419083607ac12280af134e0bec8568ad2815f0ba420d828107c601bc1248049005a106405780f51a520b1492c8cc6815f0f8c0378249009200b431f80e70832257404d8933015e42b44dc86dd228d0ba67be82db1a3102be1ff80af0a1e267c20489b085033e1c16d8d20815f117c23280af087e15fc21580b30aaa16044db89bf05de4a644b786e30f2611da122c63f016e02a490e80ab014a1fac8a3809b0dba091414089a7126626e411380c108b615b42bf92990aaa26dc4df81a70d260ec4216922f0cae1a3c4de428185f62b6c243847f15a109167be82c51d3d03360668f7683d70f8c024824921fa0264037802d0c7e0bd4565823b25f50636709806f07c60b148728dad008a02a4126802c81cf039c0c681eb01ce366417482d5048907ae07381ea848b0914142828f1b350916709827b1cc1039e174838901ce10641c4841b06421034207846b081e0a047318e5b048a391c1a083bb1c4911ae16c8edc881f0d1c73182811e2d103620c82e907120c84206800d081e0a041f5877b0fd2197416c86451c8e0ce4712440f87d61dec3f4865d05b2191476e83391d71103607385d70641039e730828101cd0e261748419050a0e242e685d11ca10e261748285081a103c14b841b08320e2471b804904f2266a206c63b0c6e395a1c4c657050a1034340838905b23972206c285052e38d4142840d05b238e2206c3eb081a40ba207c285052e0ba420c8347068a00345808e2d1a7a10dc71b8e351f42103440d4389850a392c3408aa886430c8414082851dcd) (ReplayFast.packedGroup 6 0x39c00083e3111a1f0c3f5823705ea487490f82f1042642e43078459028a47c40f94301800a03f417a8301062b0034961430180320014073841b0002025c07e82f50dba42fc36886db156e277c55a8a771562031422c8513146e157472c4019800a0c0480c8301012e18c400280e70002106c17092b305fa006453c8513144a0afc16983150c76345c85f8e9c862b348485f8ea4860318c43f583150da218c4927800520ce102400290a908360c5436e863101ce000420c806f00f20f8c17a82f12222038430786230bbe11ac04890ad2482052e0a5830088d70c3c4a9894d12b649b44924409800a42a4318800100de49ec20a4315800a18c49238313a0321f0a0a8c517099d011e1769073233900162358005062a1e2c13980470bee000420d83e3150217a40a886db001a0c4c8ce8a2d067a1a3c927431384960d541ea834d0bbe083c19482e882a3106c3c584bf1fa613fc20484a30db21b4c366863100de011c04e80450bd22a0400283150832054418990b707860d5426585e4881b0eac4a4415184e601bc023809d000a0c54000840d233a0bcc109820f02a1131e18286f512b512fe1398005097b429c81044bba45237e2253c92502b6255a251c0470f85001603780470f160c94235809d008a17a454082730bee092c000841908364ae41a6902107661c4c3e180050c621b4c36c831288d70c543c5824b00de0f8c0489058862b01bc2fb878b04e6011c125800108360f8c00b80e1013a282c17092d105d2003423585df0d1e285418a84a1855a0bca18ac24b01c24b4417485df062a1b3417983c301621bc41aa42e98b92183c179400585d2001422684e2881b103436d9240891f0c1c1858a94881b103423bc989060a2552189c04706261b6c006840d08db264c182895e881b0c1c1c4c30b15150c862ef864f08850c4e02387c3186a106420d8a171436436c55a41319af603d464340bd94ba2c745af928b16cd011e1f1806f0496023404c878b04e6037405e80010836011c11d87cd08a23fcc38983890a4102f683f822f042e041405e8fac808f026413980dd0002106c023823d0b3a1164082404781321e2c046809700de092c1f18313008e124c82c4047862602643c58273011a092c0008419083601bc1f180471fe604c405985c708a2206484091e9072e1ae435e84e082630264139878b008e00040c985f7049604c43854047813209cc0468ff30f16092c1f180470166171c7d6908106c9011e20d806f0002023404c83210d1e1b7c13981930f1617dc12580470e150c4e000809905c209cc06e878b011a01bc125841908360f8c189846d064213947f98389041a10341b2446d8d5a1ac4274431380de106c000808d01320b8418982730f16092c1f18ff308da00b48ce81b5250911b63c582730bee0ab405980b1214e1c2c2908719097a2acc2a843138f1609cc12583e306423fcc18987191fa61036092802d055a0f0c1aa432184e6064c06e878b0bee092c1f185df0b92193c17983330a4202cc06f43139fe617dc1f190210e16429c059908106a50bbe2a3858685d3113427441938c1e3fca0b6c9d90a262a8a098c621026104e6182830d1561028e6ed82d319f1011e30e813080574c9c0158a47075e2c32015c3a114d1006617e8acb0dba29d2000c63f008e006405180990002003456a40018626028c150809b04f2098c00082e92479000605183130542098c04d8019008e18fc000831321ce04e401580250146026c18982a104c605b404c8019008e18fc20d844f081e42e41198192827300ac01280a301360c4c150826302da026400c863f0832117c22d90b90b0215f461a402b8146024c015841900de0f8c016901f05dd028e00c8047062618fc09c80a3001a11b209cc313083204e400c863f04890ba600c804708320c4c31f80d5015e22420b6c019008e0c4c31f841b245a0ba4000c001112104e690990630281006600c8099008e18fc21640afa426123c0a04019808e18fc25080188147484c145923c8033028c00c878b04e601bc04e80dd1fe602bc1178519064102be00c827300de028c04e80dd0daa05b2051c0470c7e025c3e140198056106c1f180af0032009436a80a3081a058c11681390335103618982a1008e18fc2b08313008e0a84057801900de027431f840c814702bc00c83130542011c31f806f02da083c10a80a3013a103606e8aca814702bc20d80a282db05b4015c24b005602ba0b6c16d081a011c31f806f07c611dc3c59059094302343e144778c7e1582206c41907c6005c01280af0bee09cc3f682ef8f2a4964179416d8cd6106c347804701360264120841905de1b2c0b642ef8626026413c84190cf20a4c206906324260bbc85c90e4881b103416982d521723422206cdeb05b642e464d42938bb20a4c6f585cd1bd105b6012816d01564c84053845b0b0e154c27f914082db119422f843f0b0d011e36b80468283128431d922a808f011c8be8093013609e40b6841b0dba0c4c31f806f07c601e436880d50946484c20682fd061e11dc4b88795005a42e40a089a8894726f45148b7f24a22e0411184a3077a0ecc53390a7017215745a889a101a203ea251d251137a0f547fc820f14ce0bcc05c83b11f8a33fc16a8c9889433d6431c8f6688ef0b54169870487d738243418e0c864f48647c342e99e16)) (q (ReplayFast.packedGroup 6 0x13c4062886c83f714ac46a84f110da134400e8895079619f42be853f036623442ab88cd0b1e146446d851d119e18cc351880d0dd61d9c203859503f613bc2a14633919a14fc278886d07c20f9c32b855e8b1f16241f083e70fae1f4c37588070b2a1a8c285865709c114fe278853e8afb14ac46a84f110da007444a81ff1192121c41b906505ee2222295c4f110da1a6c281c57d094d13c6268801d112a0f2c27888db0a3219f431988d50a0614ac408876120e914ae2c5858f11a2473446445038a06086431988d521462332281c4d107ce0f9445b849b11a2069c27888db0a32007444a83cb0cfa162c364863311aa19443918503119e057c42a88cd0aee14aa281c15907c60f9c86b8503114a057442a44d187ca0f9c34a84d08c6719f427888db0a32007444a83cb07ca0f9c2c482210aba18cc2cb87c50dd61f5c88a84d08cfb007444a83e307ca18bc23d88c88c67143428988cf0a222152278c6510daa23542ae88cd0c66234434984f10cf7142c339c3e107c6107a278c1a70a3a233c1108589003a22541e58597261e1f143dd854309e21f4c369862711b1194600e889507c60f9406780d7106e447c4644633919a14861f283e7059f15b42a541ff87c60f9423d401d8c660074167802311be07fc328852111b203a446485b30b7e0f8c1f283c30c46185c337cf2f1e6e11a479e41ff8ca218cc00e82cf0046237c29088d901d22324312858f10da16cc2df83e107ca0f9c24d88d1034e1a4c2ad86230c2e42d440688070e3a117c05b91bf24ce23540ff87d30a321b5446d4651803a0b3c319802311be0ec443645218c660074167802311be21b41d885208a8f18542a34521859e0074319802310da1b6446a82211fe60aa446f80dd07ca0f9c36988db208e215499687c50ebe14843de88d1093622da290c221265a1f1c3f9855d07c20f9491780b70a4116662a98599110518ce3688633003a192e1f083e30c3e223c04c84228c670f841f2851f919a132e2bf845a859f240c00ec4cb0a3e00741674621876a3e6a167c6db059e1e44187887c8a471e44433401d8996188400e416987c60f9c2c4858d0b1e23b442b88e70a4605a2281c3e307ce148c281401d8db606fc014801d019216cc2df862307c20f9422f46218da2132a2fdc3e307ce05740af85e7915e15ce86b8908859f4c1416786db10850f2616d86a8859f0b3c36b8844859f0f2441983c70aaa1e44414822101d220e424284070f8e1fcc38d86eb0f8a18942c78309105a41a441782cf0cee21243eb85730d3220f21e4c5550f2220a411080e91072121420386eb0c4a163c2f38309105a41a41e4882e8bcf0f9c1f2849b107a1a4c36888488bb320a40d9883c8a3f132c3c8851e8a3b147496a45a387c20f9c0a984e28b33166448e459d90ce435c43945998ab2245a2b3c3e507ce152a2b0c4871025154e2a9855b0aba24422a9c8790aae21d2290d107216905a60b485028a330f8c1f386770cea229486b88ce8997146441b80e911920f841f286d911aa121c290845b04520f841f386150c3e237c26587c70fe6154c43681b311a2155c34986a30cae23342afc15309cd154e2ae8552899741dc87d84ca8a4303a446488370a321b6446a84870aaa148430a861f11be154c29fc53f10d9154e11484070f8e1c6c1f283e7043a404c0d1855311a1151e05b845e8a43148429fc5811199148601483e1003a0f94064845e8a3f00a41f0801d07ca032422e4519a5422362288c3e307ce05a429385028a0b0ea488744df87ca0f9c3c344d1916e1a4c24d88d0899723440d9886c81d30f8c1f280e909050846108820d03e50b7606281f6858f0b1c7d88e10858f0b1c16e8eaa836706cc85544c7906e0bec44a44bf90e2123e23584bf119a0c2c24744bf8db6031441d830f11f90c561f183e501a20c52253c6d9266d128e1f183e702ba057c204448f818a20ea23bc32506c911ae1f083e508b9102645490d711e90c5624188e2835b06b409f81f2862708c41de81f2848b089c9968753209508fe2c8850d047e255428f895682a34a3c6ed414b8812256a0a2c22d218904f609e8e03052e371209ec28f05163c12099c57f09cd039e2ef82e8819b1de424840199bbe0a146c9400d8746443a002c00504f604ca002ccb5051e3242000c0010da6001400683131596003636b80018002006400280e704890006000800520321b6c18a40038a2605741ba90d48003051400c800501ce106420d807907fe000400b80910092003436d86d91296054417a82e521520854001892512a208fc94792a306f611dc25384c7216e15542f24003819a10242898002819b0c2c4eb4003819a12ec2e9800301ea34149058cb2801b277c55a895d0f861fac36e90a915622a6c28984870601000600c800501ce00340008ab10dba1f0a000c00501ce0064006806f013a05140008419083611ac4ae8ab5111a0f8c001850d15562a843f582f5215a0bc49a880e1027a052c30784e30bbe1adc3114003819a345c7ab85d1007a446c001446b800a039c00c800d12ba121c54d90a90fd5003600280e7001a0542204c30b15210c0694484ba82a3257c36d848e81d74c840754145881201bc0228301013a001400083e30db6252c17a921d05e24444109820f042a42e45088145076e0542204c06f008a0c0404e8019000a) (ReplayFast.packedGroup 6 0x15ca086c0d1019e192a069c5290ce5004e08680d30026044c0d48137003a07ec33d855d0442165c3e2875f0a42245444e81cd025208ac83a88bc848b033c41e422b876608ac456824506360d42115c3b303a30c941a841cd8cf6157411085970f8e1c6c0e288bd076600a42df83d50572082c1cc41c58752404209bc67b0aba08842cb87c70e360f841f283e725160dec48a849b0ada231409b84e68353069c349867b0aba08842cb87c70fe60ec41e48bc4830f0f8c1f388a721ae239a09ac67b0442165c3e8858907c60f9c40187e502be13bc458410d8cf6034c009855d0442165c3e3871b0226061c42d8693034e04344138135268e43840fd839d087104d61d8867b044204d45e2418787c20f941f3849b0ada214c27383a9034a04a40e84135816e19ec2ae82210b2e1f1c3f983e107ca071488386a8821b157433d82210b2e1f1c38d81a70439004e08983e107ce004c09a884c8027044c1f083e7002604d44404013844e034c08985910cf60f841f283e700261c543e485970aaa139c0a985528027034c08983e107c60f9c00990d7021a04d433d83e107c621cc0af908321a904361bd801d03f61e4443286db05fa21f2009c01306ea148c4284013844e19ec1f083e7021a139c2aa85970f921fec00980030b02219a086c67b0252054c0c4815d10cd004e11385890cf60f5c1f083e70e9e004c086818702ba19dc825927504c206243448247021e173c14485f300c204a40198fd509ce1c1c2aa8faf02121c9c2cb91d903521f143159114830f0f841f38867026b054c2c084e6821b191c32c868880271d3c3d7867b00f24cac11384f5002606240ae84c6802719ec03c932b044e16241f083e7025200cc27385550b2e1f143e881cd021a04d438381090026061c0d584c7035319dc82583870d11004e1eb83e507ce126c2b88869103a219c0d4801304c107363dd8555006619ec1f283e71f9a061c24d857110d20b1c43391150d16412c3f2826105d617bc087805d0512097c09a870d0e71061e03c932b0a362412069c1cd0bb20f941f380d3034e069448b849b118d034e33d8863044e248c0e685550b2e1f243fd87af0e2a1f140898187025204ac09690030a36218c1668923044e20942c4867b07ae243c93f822b114603a400e88f3078a0dec20086e121aa4d1406880d3053248c2115c3cb0a321b820c3c67b044e15542cb87c70e361f2438a82cd0312061c8e0837500f20e74459932b09ae0d4419283a5118d0736431811307c20f9c273812902a6220c11587c70e36073423542cd87c60f9c0af815d09a1073644182cd044e02dc0e681ce859b068c0d390ab122d073605b88830b2215642cc930d2156231c0d183a5039908ae33d83e507ce0e82089c67b07c20f9432b811310c6248c1158581059a1174062884903fe4bcc47942cd8f921fec16684e386f61e440fd422b8226248c431865711061adc11584e303f5146606580d71f3e23ca271c6db266d0e868e98518859b19ec1f183e7059908ae113867b07c60f9c1bd822b059b1a248e8867709a108ae33d87ff10021bac3b891d307a24c341d088c68227044c16686b70455131e28d88aa85bb0f8c1f3889321ae226a163c3e307ce19d433b859c8457195c01485bf098e08ac163801d03f60d1c1a082b905ba0e5427144c78b220f941f38552893f18bc8b042c78cf600a42df83e507ce08ac00e81fb05720b741d882c709c6213430a849b044e21d42cb86930d790b761f083e507ce1ae434a86930d22152c45e891510ea216c1d992b702563c947998f3f0f1e127a115c67b07ca0f9c11583ad207a42bc3e387d10d261fcc3b8854b0a7e216a166c1130cae1604094867b07c20f940d982cd0aae245442d822705ba0eb4963837b0eda1dac3fd87f308b61a2430a86c10d490b760d98557003a07ec44e83bd03ee031417d84c6859b04a433d82cd207a165c0fd8229044e0ef416e8826859b06cc3e387d10fe61dc416682270a7e07ec18981b10d62185c33f86a7074e1b6c461453f875a4b1c29f8914859b06cc42d86930d4e0e9c1d6885303f606c418941138d6e044c0a982cd0366195c01485bf0dc6155c48a885b044e1c141bd801d03f622741de8313036222f415582b91a891c1633d83e307ce44f4977890521ae22b2371c0290b7e35bc1db8347057634dc15f8d4a859b06cc32b867b005216fc1d383ad003a07ec15c8313036222f442986930aae089c6a58597059a1af684b87c68d6f135433941138cae16441f3867309b61adc1ce833d0ace16646c08d5502261ae4349917322fd1ae633d8201215e089c42646b78b220f941f386b71ade154e2a585528d6f195c2c8867b0ace16641d8884d10ea089c34985970f8e1fcc16c86a289c70ec41d38868829b053427146b18d4619fe34a8693117919f61e283cb003a227a328c6250c4e192e47680e9113d18ce18b83030b1d17760a6834c8bb316042bf88828b1f007444d457d81d2226229fc6930d4d0fc60bf83f08a570afc1698cc28a3f010c2ee916922c5147600e8898807300e4812439383620e4a28cc54b122d13c61a3834b03ed13be86b890c89a322cc86b890e898f15542ae85570bb107ee26381fb11be0f841f2864b0a3d132e1f183e5223d131e00e84c6880f187c1f083e5099507ee00e84c703f618541f083e508be))))) (q (q (q (ReplayFast.packedGroup 6 0x152c47b4029800e00a4110821f11f21b740fd4029805207fc0b4800711c6033c00980d11132007401c862501d2001c47e867b0fa2165c36c88f881d30ea40d2871f0eca074c16187bc80730ea434a81a5078e1b247ef871f0ee21d9432d81d3038a49ac01c838a81a30ea434a81a5078e0f841f2862f0d92204438f87f303a6151c28240298706001c01485bf0576034444c801d06163fcc41d40d18946086c0d290750ec61c74895821d11c6132c41d408189be0202067c013000e0f8c1f380e881031b3c366800711fa001c47b800711f2001c04080cf0996034431288e281a3004c00383e307ce0344074c6750cee1022068c3c70cf63c1c4388585091d033e003883a810306ac34c858b078e004c003867b01021f14067867501a1033e067801281a31f4c31286270afa238a067c58b0c6619ec04087d104520f8c1f3810d0a12056439180cf01a2061c07482dc821b19ec04087c50cee1f4c3128627021a0c5c00e410d87c60f9423d889681af3efc8b64065875a40f47c890b4802723fc003c0070026007445080d705f62112009c12b000e004c0ff88f08027001c06b884501a2019448d8487078a0f34003810d10c2004c16689150cf60f8c1f3907b10a2435c115890d1dda220206bc10d000e19ec032891b0266035c450801d079a053483d813506ed053600380651236035c450812b003904d600380651236035c450801d079a04344288263203104ce003801307c60f9488f88f1090a101c48f40d7800e043443083cb00260b3448a84cb11e2035c1158881034e156409a412b800e004c1d5822b1101001e00380130a3615fc1f3801307c22d62003c0070256242c18682fd0b1d04ae2038012800f001c086c52f00260f841f3857f0299001e00982cd0512001c42d884d0cda069c032885d0ab20434095801307c20f941f3857f09ce04a48ca87fc82570f8c1f2911f10ae101c242885e821b19ec166885b109a474c3e3871b044215640d3866d07c20f9c41380b90266073a032c15b0025001e1448013059a19ec1f083e702be19b400388750436019438887c5021a139c0948188821b0b3433d85550af2165c488406580260b34144800710ea086c0af858d0e9a1eb4032810d11d203a444e83cb0dc2068c0d288bd250a2744456831b06ea0d72086c4f50cda0b341f083e702560434488412b8d3619ec0d98313025506ce1668485080e244a095c21b02be40ec3e587a7025608142e787a30fde09fa032d27f09ea004c166800710420a2443a815f0cea163434d83e1040e056c48881b3244e1f243758715039a23a423980d10fae20f43248313070e3f9c094812b00c9073607484cb048a22720d9c0cb07c60f94237847d11d1056e33683e107ce04362bc852909c1001e009815f0512163433d81cd000e056c0d9812d06f6062c38886cf10f219f441f81a7021a1b820adc007039a004c18982eb02be19d42c6869b0cf608940c5926302b61fdc38887150b9e1eb427a849904fe1fbc2f883c507ae132c33982cf0e4e1a5c3ea86290a5223b2167c5291045001e0e686750b1a004c34d867b07ae0e8438887170f5a1ffc27a927f0932018c1d780ed06260bac1e286890d160a642e785f1059e197c3f787f50fe21bec372807b228a001c31287270d2e1f5a1d7c7ad09ea126493f867b00f24cac33a869b075e0dec344868b0532173c32f87f10dca451418b8529107d0ebe00e81fb0dba20fc44f86db060624621d0c67b002619b40af83e107ce0c4c17591d5026704a409942eb825a004a0e6c01302be0a241f083e305d6132c0e68423070f19ec03c809921aa1b441bb41cd844e057c2c6867b0e221c543d687c909ea49fc2cb922723a614f40e6886f08de1c82175c2890026089c0af867b05d604a41c3831320750e1e1c388290916101c43e4387844e057c33d91d30f921c540c4c18906270dec09642eb8cda0f841f38132839b0f141e5801d10c904b636881fa80cb0194113815f0cea0f5c0e687cb0f4e04b42e782cf242a197a167c5cf1fae0f6a166c56f0acd0a26009822b8b060f841f3866d0abd073633d83e107ce089c89d81890cae1c5427387c90aaa165a0d9c21b044620a2089c3b50725034e05c90ec802719cc29780130226034c43c81cd122215c40d941cd8026034c42e891b022621e40e68919059a162c1158153123a17ec33e867b07c20f941f385810b46139c32b845d0512031441f810d0446146c48486890ffe1ec4104853d09e90b361bd82c78db607ea144c6930b1617ec33e83e107ca117422d80c50c2a20fc351810d0446202c407872303f6068c18941cd8026034c08988790c6216040e6422b87c60f9c33a86770bcd073600980d3022621e40a989190ca2247448d867d10ba19ec1f083e70b4606cc273851b1222195c48481370d2619d43ea87fb09c61a2209bc58d0b162412089c013022624742bb84a68227004c069885d1236073441f8137113e132c47680d70c5e044a09bc1cd107e086c2fd867b003a0ebc1bd81370bd61dbc3b480790e3a1d7c00e83af037e0f941f38ff30552040c3de80b71182126c2cc900b122107362fd867b07c20f8c086811303fe23b4317889f035300741d7837b210617aa09bc37b24d5044e1f283e702260b3c4884113843617ec33e83e307ce162c34981a70412213c3eb88af0cea) (q (ReplayFast.packedGroup 6 0x78c7e240d786be0a6c06b4393822212720add17d02b50e361fa8462871715d4060843f08b90b7e50782de870f156c80942b98166184415c4383865600b21bcc22d15e207ba0e8c3b703a10dde14785d3006a0dc603180f71ffa455a1aeca3f138e293c83e8a528117006c16590f101150cce87f844f09350c6e31d80f700fe1bf43f182e98c0a167c3014007800e0ba2073c00701cd0c5e00390ac862b001c40c41bb800e06ea189c007099d0c46003933c8607001c83f414f800e053a17fc00720b50bae003927685bb001c51342cf800e2882166c00726650b2e0038b7682df001c0b742c9800e4bd2163c00721610aae00390fc8523001c82c4289800e41aa13fc0071699093e00386e8849b001c840424b800e423a122c007101108ae0038ef0843b001c7d64163800e058a0b8c00702e1022e003808a805b001c016421b800e1722103d29724a1081610282bf20dd08166d382c3194107ee0fd8e1683ff001c3ca8eb7217107f6003808d091204120fdc2d305aa34b20fac7990921074e1b5929a839f153c2f241cd8442422a0e2c221178906ce01e83ec8357171419941a98ba60a420d3c16b09b9068e02a8bc28313001c17280d1203d061e1b892ac81f708a407d4169a57e451a0b0c2850e6d0536312863c826f0dec2f5413587624362099c21b265904ae1b691128227424c92f402782a607c200dc24d0492044c06881330556367c013801b05aa04aa013c113029a04d40134133849e09341ca81328227009c08980c50226009c00d858523d207d2089c161026e044c0a680270036187c2c286bf0cda232a0b0c11302c20e7c41a4161849e09341ca883102c204dc45a41618db6053600d86d1108104de17f80d0804f009c16082bf02c1009e127824d072a009c099c113034622d2013c01b0da209341248027074a367c00d80d105f20bf416a88d70257187c74541138da2006a013c0d1004e0bf443d402781a21b6c17c886a8037009c00d81330312053409b80d102261b6411e812b0556428c45c412b8b6a17043118133049209340c34113831204ac0b48113034621ac2ae88d283470be40684189826604d408980d105f20bec41a412b826e044c068812b05f222d2095c13301a209341558e87031204ac7454189849a092409980d105560b546cf412b88b204aa0c3d3191b3d04ce0b48113049e09341d683b102660e4c435416981a2044c17c88dc82c30344124824b049a367c1738d9282bf221c0684137849e09341ca41138872044a09ac0c50255044e124824f069e0d3436b83f709b6054c09b86dd0db6057c2da80270b82093400d862301920b2c1d882c9026a044a0afc8470db6248418180d082b720ac0684113849e09341d883a7117e044c43b414d819204aa09bc24f04921b442ee856a826b212c289887e826723741d388b481a34444068412d8b6a1704311412b84920934074810d99320b0c6cf40e9857e0b4c65d40d18492092c06882a111090346124824b02f1033e1108816812b001c04a8c2a8073257c4ab850d12b5004e54f8a3315164a2c55240078026001c18680388027004c33980070a5a23f2040c15706a500e636b81fa8053055c1a8401d9f8644b2009c6d3000f004c0038871002600a40038585097d004e00e800711760f9c1f2849b019e004c040837b0072001c33d88f70ab20eac37a40cf825a00a201cc039000e23e2040c00710b202041f083e3012e108a040c029010216140df80d0810300a426f80390026001c08680cf010223dc41d887111f203a40b088a90da207ec188888b238a098c17f889881d3032c18a40cf800e033c074410d803a001c45d40e9800e2162067c51111e900e63678029800e00a40ff88e28053001c48083e707ca007445d849b11ee162c01483e500720f840748f5501d200e433d8013000e24041f383e5003a22ec24d88f711f2155c2ca87c50d26162c06780810fa618b4314881f07ae043400380390b8616cc33883e51ee103a600388f90cf600e448083e707ca007445d849b11ee155c2ca858b0f8a1a4c06780810fa618b431485c30b6619c41f1847101d23db40098007103e0f5c086c65b0cb21c92074c3e107c63d4a040c3c50796147201cc01d000e19ec1f083e507ce22ec480849b11ee00e447c81ff11c60204438858708ba02dc1d890ec81030f9c1f2849b11ee155c33d83e1090e121441d88fd018a117c30a8065058d00e6003890100aa00a62818871000e0f9c1f2801d1176126c47b81a70d26004c067867b07c20f8c01c88590946086c0ff88e3005206a444c40298796127a006c00d1f2240f200ec081003a140c014401d803a00a6014800710e1007600e802901a3001c25f401d8aaa004c0688695078e001c33d8575025603a406788f91152162408681ff003a07ec47188990c5e1f5c37585970b2a089c28887b2821b0e8c1b786f481d304ac09b801301a21a541e380070cf6033c47c88f711ea22a40ff81ab11c604343b787d70c5e226400e83a301d104ae00980d10d2a0f1c003867b07c60f9c86b8137019e23e447b88f5035607fc471810d0ec61dbc3eb862f113200741d187bf06f20e3444582a92129043637587b10ece165c2ca854503fa11a427b40e986de1efa068c08101a100a6040802901a3001c48040398a6619ca014c00707ca0f9c01485550ab6) (ReplayFast.packedGroup 6 0x375c234815086af036c21c808b01060a2c1ab82a701060a2c04580db08720d5c24fcacb020642fc31f435785a60b5415c80990002037c0a882c7217e19ba163ccf319e211a467a4151a4962a2206dc4cf054e133c0438093058e022c04184a71bbe0a8416591fd01b61b6c36886d72336081c2ef86831bc5036e04582c7099e024c04382a1059647f430782b7217602c40418ddf0572129c8a386d326221a1c341815101b6378a163c4cf054e133c043809305a60b540458083094e0a841658cfd19fe0b1c30786db0da21b5c31182070bbe0d0e3418d008597469405485b705960ad2163d14705a6020c14584a719fa1b4c98886870146107414fd06319dd022e0459273058e020c6cf82c319320b146f0808b0516129c6ef82a708a237541a18ddb053e1a1c36d86d7040d0d0e20e841b1ba2374c00e8dd6853f451c04182c7094e1b4c1a18dda803b17448ab8469003a1f62074c29f01d10d0e343931081170b1c0418d9f0106377c16284cf08722b2c369808a858f0afc04182d51d1603a4145829f88ae418c73e408b899e10e456580830516129c96182c70d0e1a0c26386cd0db24b24962855d233e1aaa041c08324e6022a041c2c105a2020c6d6808b08722b2c16882c105b2020c6d784a7079e0a5c163861f23f5022e04586d3094e0f3c267808b0db6447416082d101060b5c64982d91b5e36b415386871b5211446d2841b1b4e11ec6d18469130e0bec561425d8ba211a47da83f28117133c16b82c105a2020c64982d91b5e129c8a38ff907aa1b44106820f0dae49ec22c8451040e369c23f8dab1b4a36b415382a10d0e1a0c31d808704ee36a46d8836508360d0c6d18d2f08d2072452d40838116097421c8083217602b42539273079e1b3496483b1205628ec17b84c684bb022c21c808303ab42fc8278aca8117022c36984cf01161b6c041860f056e42ec05890bf05720b5c25383cf05a244741538ca90d0e1a0c0a88cad01b710742ef845d09aa0e5c19684428117020c30790bf05ae0b4425391470da21b5c31182070bbe32a43418cac81070b6425390ef0106132c267408393ea02a415a91a50b6e129c16882d921de0ae41e7808b03aa03b421c8083053e30dc06d8015009a09dc69d835702f6097206dc2d905a237d41e782cb01b609a403b84831bde041c11a8dfd08d22c54573837513f90b2e00d802d04ee06d41988396810702a415a801b008a020c165838387060e5a0eac9f501520ad400d81d5217201140d88397010e0e0a0eac4db13ea02a415a91a50b6e0b6416884a700360a7c61b84d109ba27940bd8d3b213201340ea83971f2a127c9a944dd89ba03240b181b1200e3e5414444dd802a013439d827689a327d405482b5234a16dc16c82d1041608341078397100a34ec0bd89e5045a3f1400a84d089b727d405482b5234a16dc7fc83d51f8a42e41058015053e0e5c268c32504ed022e369808b0dae451a045c08b054d133e4a586db0fd5132e25383cf08720b1c56586cd23f5129e25382d105820b6416b8d9d1b9a42fc64b40a3a51e028a163c43900360b1c96044c794620be451744bf92ce4baa145c4a705160a5c6ef44a79b760afc16a82d31cd23b7c85f8cd884071a4c2cb87c90f8a1ebc3dd84f30406150a251cca91942329c65285930c76125224fc331056600b224ed25b06a5126608e8174891f44841a9448b95fa27dc44844898f6e145223ec30505ee2b0a013c027078511ce08291e9024e0aaa238c17b052a3c32223c68322b20a5c3f886e505d105ae0b5812682cf083c82e414982ce085a09dc13b029206221bfc23501ba085a1acc3b315ad0a6e2dd860f08bd00460088d731dbe107462f80f31e7900460088ede81e70a6c0798f4485370a6c20b8f2f06963d442e7915706e21f64018878119fe45bc22584691e6d03ce14d81830d0e0c6a008c011083a317a008c0110e121a7c20b8f4d1e5e0a6c8984011806605ec20b8f4d1e7a3cbc14d806322621bcc37b87810dfe0f6c2348f370896111c67f8f4b01e6071c008812e80fb05ec019807c80d7015c13c806b1e99097603f835906fd01ae035805704ba1f643f087e31f5e1bec3ae8edf08e2317c14e8e4908e635cc0bf838105f217d420c8f2e88e70d2c19f8f511d7e0a1e2e7828688e3060c03f830b0701097602b8edf00d60ba412e8f510b9e18042f98e49053a317c187830d030611be03f838106b31d6437c425d80d60d2c1a08d731d7e05fc23787550eb63ebc37d847118be0a7472485f306b20bf412e447182fe0c3c03f446f861a0e02035c6871dbd01a62e980a9008a006c3ec87e30e6206a46b98069005a0c5408581191e823afc326917680d301ac042806910090ea623f87132599039e33280e684031a541d48200858f08bc163446b845a478c0cd444f93b22a7c2878a9c887f11a4031934b09210f9e2e783e70cb91026658829d1829101e1c78325235910164e88670880316a42d38431001610121fbc6e522890fb62438a8887cf1f6c3f843e5a5ba086a1f1c3f505bd0f86498892f0a1a24d21ebc64308210f2637787750212043c32291f70bb61bbc8c6877b06ea44da1e3c0c5228d044608883c58082460a0d3d28704c609540d38316875f186c30e821a8747011484643a18cd2198410d416d82da2a7a1cfc6db06d50e5628787a886bf))) (q (q (ReplayFast.packedGroup 6 0x28e05180e98bbe1ab431140a3994a32a464b86870d1e26842c885148143003c0508d930032020c8548c9923fa377c2f982e51bae18ec07a84a71ba203a47d38c328143003c0868083193247f430780a3186604ac6e885e1006203c46ef82990036375c31d8453089237743898dd5014210fc6e9902107f20fd420b8ddb063e164c24a87a10dfa1c0c03f80bb02ee05f40df81571a6504ae6198ddf05ca2e8c5d0805d1bad017e18c812b05d101762e8803101e20a6431d90eb1e1a44fc3bf87770016017c02e87030e8a1b943cc80bb06320ba424a821f06f6144c1e886f50ede070c10440a3801e32648fe8083014637446ef8dd70c7603d4224871301d3106420e8ddb1bae114c2248ddd09b6164c4cf86d91339028e0078ddf010632646eb85d105ca18ec07a90eb0efe1ddc3a286e5006a451417483191ba619e41e6800104c6026c4948dba806b0a5c6dd400f81460b5416880351c92020c172800e80d3127c187920e801f0b4416a8f4d0be6174c14782bf1d160b4c67f8f3d0c76452c91f87d918be3ebc8ec85f5001e3cbc034841906b63b4201ac0e905aa0b4415f80a31d16020c1768f4d0ba60a3c1698cff0466317c01a81f51e52317c0768f4d1e7a18fc81681a10c760dc479784551e960fd420b8f450b2648e424a8bb105d107d60fa82339e9a0a3c31f8f3d0c76418c794809907ea2a82074c0a30c7e03a20fac3e920bd0776054880503ba01d412740e9814603a20d8c175042d03a616882d51e9a3cf431d85d3051e0afc74582d319fe4184794805108aa3f147a580e918be00d407b83711e5e105c7a2823309dd03a67a58f3d07ea10747a282332121036e095897a8147020c06d80e9014628440fa82f504260e5c228820f0152406422b86310c1e0b44172861d08b206c4811827b054609f471c8f2718ae174c91f427d8086457c3bf86fd04fa31747238f3b01ee018403d427d88fa17b42f990c9187238fc7228e3d1c8203dc29d895884f7006c02290b9047f13a418b41f581b6020c07480a3142218c430782d10c3a116422884570e2606c40a281f520c63c9a0fad0230036174c8318f1f18ae3c9478e803501ee0dc478d85f7204210a410d851b09f23c8496e853b2112268a0a2c2ed01522844307801b008a01b401681b5072e0cd408e821b008e099c07f80c9028a02720d8c2d104f20c1c147827d1e4e3cec79a800122be3cb43bb846903e9028e16882d319fa33d42e982d105a6028c658827b0106036c31882e506b633bc2248cf3196217cc31882e50bfe48fc3ec8c150f02019c20c8cf08147028c081809905a20b4c67e85d319ea0a3c0518103000233c48ab87e10efa036c36c81b081470b441698cfd051e03a404182ed04b6036c67a86db047e1b4c36c85350512305416982d10ba60a3c01a837119e203dc06d863120c633bc229841719f6028c2c9898f092a26ec4bc87a102561bf48a94289810603a4176853505a60b4404d8cd912520c2c16982d120c633bc20e83f5264a028a11fc2d105a633f42e9828f01b633d436986d90512305401a80f706e2257c4ad8cf10bee036c16982d100360ebc11f80a3082e0a7a144c2d105a633d42e9828f000233c48ab87e10efa06c604180011fea0b441698cf522be33bc2298449083a33ec16380a30b262a6206dc0830362037417a80e9010606c416880db0512026413c8a1108ae11642289063084610a479290230e263c7c78e8f27204218ec28d84f91e420a3629d8b5c851303a406d8083036207f40548a110036030c22b845108461c4c03b90210f1600b4198871884fb0a3c1468c5c83fb02a450880dd01fe07f4129c1b5008e04741cb40db83620b4c168808319fa040c04c85d3051e33d4081863b00023fd46788a9b22ae0b1c3f084490efa036a0d8c37701d2115c50882d101060b940d88f271e3e0a3c2e9863b04a6108c2148c5701ee48fc71c845908a23c9481187131e3a26dc810853b09f23c82129c37701d2115c16881b11e3e3c9c31d85d3051e020c17284510e2609f471c85f322961f643f18faf0e623f04129427d8152115c2288f1d217207ac78d84691ff2267c1858b1283630b440d8828904fa418a271cfc907a90a261bb80e903624d8422b842314221f0c1ac878a83630ddc07480a91422020c85c81b109c64d8414444e9823207ca144d2230511138e1bb80e9142202a485c81b100da4d84144d0b90f8608c414441eb83d6106c037804508b202a485c84570c1e006c176902104563fe40ee84e30bbe0c7a271c4e924ad0dde16882d319fa03a4307808319ea18ec2718cef0bc2188c229844919f61c4c1bb8c150832107416380a30d9e13d62c98b4a86ef0b441698cf50c760ddc07b8cf1082e028c36784ef8b2626e2271d06119f913862f8847c8513006c85c83a30512145a074c2d1057e3a2414780e884bf018401b807b0de61bf47d7877f04be167c1ec44df8c7e13768a380991595136e6ea84691ba511f62e8917a821b043416082d71925054623e815089a3377c16b8ca8893f01842f98299006e174424f44cb8d0232b2263c4571ba1129e2e89200893f48fc2ff82fb1ff90d5e11d8104851708d408240dba2be33ba045c191032e085a041c08b01060a9a045c0830116036c21c849e8107022c15c808306ae375406d84390516026400080df1ba6) (ReplayFast.packedGroup 6 0x30c017842300ee00b40858293001e484c84480c501da0b640fa8dfd186e37ac7098125006e0f6414c80a31c0a11f43ba84670b4e1e8c18e902080bf001400580bf0036030c017842300ee00b40e18293001e484c0419089018a03b412d82e5023604640fa8c331ba2377c6ec8db507b20a643ba877f0eee3c3408487450dca017c3c641f5852600bc007808305ca0b6461b8deb1c260f6414c877f0e8a0c641cb910a8387002c041802f01ba001405f80c30036064c1798a110846070c03b80e9005a04641a741dd96420ec452641c388a21c4c84492e5017e030c211842900ee408401684f90656049a0a2c00f1a760b64699412b8152077484c406f882e382a005c02f028a003c00582d91bfa30dc07b8e1324260a64037400b801605140178005001e30cc6eb8de101ee0b1431c8d9f1f8a0fec007802f1866020c00281451bc20b146cf82ed03ba34cc0198dd70c7203dc6e8812b07dd002e0a2802f000a003c04182e500a2031c0e182d9186e002c6f541eb927a0ec44ca400b85b237f407b8e1324260a648f389450efe0eac00541c39866375c6e88de101ee175c1ec863902571ddc3cc849108ce04aa0dec63b01ee26420a2c0050106115c01784510e26108c21490210a360a9c920412b9bae30cc07b8ddf084610a431d90210a36269a033cc331baa37746ec80f70a76268a017c005010600bc033863f019b4064095406780ce3fcc07f863f0f2a011418882531421019e4b3863f0f2a011418890b908b20332017c08300ce4064002808300ce00bc16c800f05ca05146fe8d9b037a09e40e18deb1c26484c1ad41c38832112c6f78df5008f11a402341bd800a020c90e90b9035f3fe43e1414581060014033812ba43a011485c845905ea083c0d6818880cf00bc16c8005008a003c041801b00da019c06e80ff013200047fa8145015207f40168dfd1bde048c0958df508d2484c54d830500462c4a0a2c0831fe6019e036802f05b20014022800f0106006c0a280a91f8a0bb4016806703ba026c1318ff9035e37f49098dcd09160f3c36a899116520d34243832b214e2c4a0d7c60f01d20d520a2c02f05b20b040028045001e020c6d7879506220bcc85c820f08b206b2086c04108f900be017863f001e04346c9802f1bc2375c04182e51bbe18e42e682850be617fc1ad87d91ba23ebc20c85f51ba504360078ddf000a011400d800f005e37841628d9f015201b4016808305da375c31c85cd021a03b407f8099024600046ec8ff51ba60f7c2f8812b1baa136c30488ef09221e5c3c08fc308021c9a095c0a90c22171c1998444821b001400d800f005e37841628d9f015201b404182ed1bae18e485c80670136098c6dd8ff9085a122a033c0450f86027411881fe805f003c0028083005e377a023c0670f121e14376879b0bea0c1c1848490805f011400d8019005e1e54188810d1fe603fc04c8145008e16b410e91bc821b1e5402283112172116430e80cd828a0286179820f035900666eb863b05ca00646c9835b098d00be01781fd1fe500be6eb804508a21c4c01783d51ff2083c7e282f2805f01140178dbb04c6026c13c84511baa18ec00d848b0cf20ba422b87d90fc237443c0877d0ba209741f98dd3008207ac69982f3029e4722017c06d0f86441404e400b8e8a0c62002c00f09a2001404180dd020a08bc08183570132002c366802f193204ac01ad1fb07560eb451c402f8106002c00286d30c62040c04c8001001e134406e8105046a3f748e382d7005e374420e8ddb0a0e0f8a017cdd30be200d4253400b81060014081809900023fd4042808d001e134406e8105045e47a41ab810d001632646508c9d0c7600bc1d58305146d00be64c801b1626294423483a5193e2c2405983828017020c0028103013200047fa800f09a203748e391fd05ae375c31d800b1ba210746ed844908a6136c27a8ddc8017003c00281030132000416b8dd30be2375c31d80831fea021404680dd06ae04348fe801b094e0c1458984db016606bc2e3844d005a43fc2558b1c800b003c05082d71942001460680f7195218ec8fe8083019a00bc0058c9b093e3242066cc0d194232a464e84230892327c234916f23de1242005c00f0106028416b8ca1000a303407b8ca9053218ec8fe802f1936002c23380a3819a479a037c2a712b900be16b8ca101ee32a414c863b05ca105c6528453194e128c2c987a10f3a1d143e0831907560eb42b1400ba0420fa4214851b134e1b3436d82a712c20eb44a84005801e028416b806f193a32a4650863b23fa020c172800b193617440178c91000a17d47de9156801732a42f88ca1083a3294224845307ea327c65384690b2612343cb879f0f023f0c3f083db0806002c27584ed086210bc65185a10a7217f498a84ca805f01b4007810d0106028416b8ca900de32742f88ff5194218ec8fe85d10146455c3ec87e10f021df412e8c9f016606bc2e3844d037a43fc23e8397005e093432981250489028e16b80a28257003c051c297192d01be00780a105ae04348fe8083000209e46548ca10c760b9420c8c9b00de0d6c648406f88363294000809304f201bc6548ca10c76183c172801b05da325c34383cf05d21f843f187b90e8a0c6405190a7094243cc01640a3994a32a464b86871942408427580a30db61b643698f9d1655)) (q (ReplayFast.packedGroup 6 0xc3c17e893b12e6241c4b540ed85824ba4076811b028205ec8a44141988a1a0c624411b861e0bf449d83b112e503b67388e791cde39dc739863b0519028e02784510bc60a7400d826704ca1e5416680c908ae1164181813f084610a438981f30422408410784f9000e0cbc093407d99b20b6c76f407b858633e2037c40902f631f202dccd9058639a200ccc3f02f63512007c00f000a016c04c80190205016e02b92eb04e616b4822842280330014027801b017e05bc0a0844b02360264007801901da0014894842700b647cc03780111e9901be1628c3f1d123a040b08e7e80b703b400c8099000a046c0a0844b001e44a40ee845507ea031405f863f0872422413c804f234a0ad41658607072e421c02d80711f2a110419f9047047a49f4051806f01f219e40e182e90b9a1f843ee86fb1fca18648fa807d00f635ac6b480091acd077676b8c4d1dba3b7c76a8ed302c3002458b4141817e003c04c842322520014027801b02dd046e00d800f000a013c07fc099017e115c211816f2251003e00c8005001e03fa035c06b1e8903fe002810323d2012414e806d00ae2ab47d180f38036117c05983830b8d003e0798439001d03ce02780dd0036015c97585af0f2a3fcc8e580f3202a03fc188821d20e503ce00d842300ee0a443c5400f801e18fc06e904705ca03b413c809925b6099c131908924223fcc03780f300be171c8e590a70c0e046c1fa84550aa2050462e8c59189a316c2e6848b0cf20ba43f087dd0f3e3f9424a86190aba29720a0c0f30c7e0504245867902c20ba47a481c30696199c6b881c982f627220e1cf490d7e3d3c58e89c90d3a0db457f41618fc21f8c37d874500fe0c640a2c36d15ed0506079863f1dae3b7476d85cd0282195c1a58d6500660dc4769841721223b620a0cedb0d7e3b8434e8b668237108c214845b2042149424586df0d5e3134768869b086e46a41ec40f38c724ca2037c63f1e7a317c7a68edf1f32122c33c831b05d205ec3f08d730efa03cc8f38f28801f178c0078ffa806b135429b4019803218fc01a806f010710e426e406f806a006431f82d90582040c844843900de001404184390206013c84492e5006a006405482cb056a476c22083f508aa1afc03340f998e605ec6bf40a38c7e49f4245830d05fa48f456683751571020e0028103009e422401a80190c7e0b64160842300ee0b2c21c806fa3e63ab47fb863b079e01bc1e38a5080df0e941cc8b08806b006431f82d705b20b0400280dd006a346c6648d2906ae04148f481030c7608bc14e90152406015c9429204806b0374002801b009e00d414e901501fe4bac2d7879506223fcc10e9073239500d606e904700320014844921103421f9c01a805704ce098c7f9844b000a015c31f82d907ea115402f80830aa2028c0378a490d96019a051c63f247a3c44885920c80df0dd44e283a513e100d67f984230fce0684908908901ba411c00c863f01da0014037878b25d616bc8e59285006a0c24901406f800a013c214850b084601dc4e5863f05b2096c13c826300de171c8538a4508b640842aa84f90a36149486e858714921abc2cb87c90e9e020c13080a301f205042458ee881f3159478640a38c7e31cc2458c548107020c1868ae1147d020e8858aee80df001421185f700bf0abc01bc01b04ae0f9200cc0050bc64bac04c810308ae0062017ce971cda1a0c74d4019800a178c97580990206013c007801b084644a405f816e801f026484481030036064c133821b017e4b7415d8ff2801700841884005800a002c97b803700be00dc017808300160bc41518c2f000a284417a820f0db6084c00786cd072e006401a801b08b2031c11f40198032377a01bc00500164bdc01b403980720c2c1838a91152a1434546403988da00e418280f8806f00dc03740a1806a0c1418381ea80df18fc005406783ba0eb41d58a60806f020c005802f000a003c0378dd708a21c4c22c801b084610a42fb9021075e13e428d80370a96019a037c08300160014228871308b2187c30d8795005e006c21184290db617dc03b9021075e146c01b806f018e00b495882bb014101be0ee830b00c30eb420640379fe6422496e8a108017020c002800b006e115c225802f001e0b940308c331bc2364c6eb82830c72377c2e6923e80c3115422b82e505b230dc6cd8df51f763844030828301ee011c6f784171c260a8c9098e0b02c225742c983ab018a06845324037801600dc02fc02f001e020c172805f05b230cc6e88d9300c20a0c4ea932280bf37ac61b8d9b0506097c07b8dfc806f002c017800f01060b9401b8c331ba2364c6eb80f70506097a01bc00508b2020c0059019005e0bd4109820f006e07cc15187c324c20ec4368924c806f0bd480c921d0036053c84c400b8106002c06e80ed005e001406180c521120684823803708ae0fd42258455005e003c909806f1866375c6ef8dd51bba0a6402f8a23028a00cc21f8dd3082e42446ed405f9bba375402f8dd880df003c909802f05b237f461b8e131bea384414c80a31446051401981c9087e29946f7859300dd028e7088df51c0a017e2a6828c806f070c00580ed005e003c909842308520a4c02f8145023630cc6eb8dd11bbe00dc1ec8299014611f43ba84670b4e1e8c81084eb09f20e4c6ec411b8386001400580bf0036) (ReplayFast.packedGroup 6 0x4984368910507aa4934540820b041e1b5c1d882f3249e072c03e82010762001402b82db0172317c7948bcf17a23d3414a805d0d06257409a895a840333f467f82450c6e0a5c343868308822ac41008a868397178c8cd41c38022003c3e1863f0022003c3e182e5000a015c051801b0bc62ab417080530c3e028461d826f03960b0c0e183510e32079630d83af0852108c1d092d10c9e199481086d90879070e00d83290386086a0e5ccfd19b230546778c7d03960d04667810f22b5072e66c8c7d02f633f414c8245063633d20e1c60f1cfa30fc5db8e891772017474141af86160c1c05c8a3082c300140e182c319fa10246778c7d02c2102407b8cf482ef33646268edd17822efc768805d1dad00ae25081af05990046002829d0146003c00886310db618fc369861f0c3600ac988806702ee042416181cb187e3a2407886831d1a0d2c1a08019038627941fa901d025d072e008863f0c3e00ac00780050db6019c05186310c361b4c0bb829d056e2b5c894842307ea04bc185816985f62b12097d31113120be498b4109800a095c36986db001e4c4413c80a304b6102467a824501ee0d2c1a08c7d199e05ec019810f13ca01fc0b492f9203a1bcc37c8671034604247e7864105f20c8c0978fa9132905de002829d04f2016c66c8c4d1dae0ae415b80f100623b5456b843f22523b4a033c02906160bec56783b1147500ae008801b000a1b4c31f861f0db6095414e80a3001e096c172826304ca00ac03381a3058605dc1798c3f041e038407882c9125105de002825b001e028c00886db0da60b94131802b0c7e187c03381a304ca099c36c829d04f20bb4030809f0942429c0e58c5d01e200c40bb89290dee4be498e86ff08a602ec8528f4916c6268a0e5c01105da001431f826704ca018425090a704b6003c05186db00361b4c17282630056187c03381a3075e19043188255053a072c88180e7088e273c49441cb81661b6431f861f000a1b6c318829d04f2028c00781e508a6072c17487e10df605dc62c80f5135105de078807f02ee24a20e5c631000a1a0c1158c5918c203d41a581cb127d08ae078897d00fe1bdc3a0831903d70dbc4bb41e5884610a422e90210b0e13e486e41a38da618fc318827919fa102467a80f7125205dc97c831b00fe091437986f706820c840848741199e33dc3c6836f0631019e00286db053a0b0416b83cf0052019c60780f71981019e13282670db2006c369863f0db60bb403084a1214e29145248a4b090e4a74073806680c30794166402b85ca004400286d90c7e187c36d8631053a09e4051800f034600ac66c8c4d1dba2efc76b80f10062017476883f50892114c76a8edb087e3b4c20b8ed90b262692015c2d719c23f8c014c06103d5004600280a3001e00448a383d50416083436b820700523e8c03e802b0456091416d8f4d0d063d42115c2d905ae1b1a015c34108820d9489340298022003c8a386d7000a0f54107820b220a1b4412a8257053a028c00d919b0c4649ec1cc85bd0c1a02d40b7912904ee008419b802907ea108a014d15d00510046002825504ae028c133826304ca004436e86d1220a0f54105820f0dae0bcc8cd805f0b8e117c23083f50b0e4374511912122460d42008c26504c6099c00282570146003c12d801b04563e8c176807d04660b3425082b10166004410d82d905ae00ac69486cb0cc61b1420742338146001403e8fa304c6099c14e800f04b608cc0d785c70023001422f824d05b63d34008806a849b09e467e8cf519fe102431b81bd01ee25ec1b7836d063508ce16c82d7079e308c69481bd1a3501f603e82d905ae33aa115c26304ce0b940028257053a09e4051800f003608ac07084a1000e16f40748209081e08cc0fa92f924ad09161a18cfc846708cc66c8c4d1dba3b842e786811db23b5c11fc031177e2f0402e83711da2105c769423385ae33a46098ce10c76442c0de422b8036099c002826504c6095414e80a3001e0b340f282f3041e016c164842d03e900ae1e781eb061e00aa104c6cb0c45016e02d82c105ae32e20f2d19d035f06d402f40a3801e001402780a31e0607944b381ae83cb03244b387950fd5028e0f280a3001e08247fc821f8c7e451a104c00503ca028c027800f01923f1405380ab0411084674486831d190826012801f000a095c14e800f0c7e451c368910507aa1b5c10683990c260b748948277084616e41fa8337092619c41a841fd83fa0c3494941ff9da20f146ac4183830605ec6c241e5814618fc002804f001e1e540648ff903ca0fd492b41fd92560c3c50241f589160c3c49441f3a47a3bfc7778c551dea358c01980f7087d0796051863f000a013c007879501923fe4132826304ce0a74211842903ca424c8f98ff702264c7429281f31f32122a0f9c2c105b23ab462383cf03790796027826500360c0c13382ed00be171c853845b2042079411541dd92520dec1ba80ed85f62ae2051c005001e028c2f1829d009e006c22b8423225217dc03b80ed0c360ebc0d582cf26b64082076c005001e028c14e8457084644a42148459217e013c2288615016e451c36e8ff90da244141ea86d701920864105820d040e0d942a8935b06820cfc810851b09f203b40a089a705f627b456c8a3d245e2b6a0e1ce831cfa30fc7448d4501ee05862e884708283)))) (q (q (q (ReplayFast.packedGroup 6 0xf146a140f3800a003c1528255003a006c0668ff900fa095c1a880bb854a02648a3808704f2030430d802d0da60cbc98880bb0435029e341828680fb007409f8005001e0a9404380c1059901be21184fd085101ae18582fb157e0e9c567406980360bd418b820f21a100c6007806901e600c403582db1e9a00a4794401d803a01bc82791050dba09e400786d1054a1b6c1ea86d7010e082c106820f06ce0bd408d820701aa17e403e8fa300b60e6430a811105f60c3c56f8a3d15822b6c4f68513039901f600282a90572072c241807d014e00dc08882fb061e2b7c51e8ad11582158456d411183a20bf4493837512c500de1598036814f0b3487882b480cf003c0a38067022e04440148e89058a3d32037c005009e058406480ab014a003c03780a71f8a02dc00e91050dba09e436882a50db60f5436b820704320e6406a84830236070c93281e103a210741fa82fb2472152456841418236074417e81410c2e25ca0f0c11b083e499428581d105f6076656f8a3d15822b6c0d281c483a325144c189b9137e3ea44b741c3823602dc30a845908ae107c852850b0282068c17d8adf147a0e1c56c41a3928a260c4dc81cd137d046e08d81a305f62b7c1d88a3c834725141d889be82c310e400e414785820b6470f8ead188e00a47494135a1f2495a08bcc5f058a30fa088ce7d058a3ca2079cc5f05b63052037c04f102901ae67e802919dd01a616c82d7184634a465b8d09005301a417e849e803b003c00e82a509be007431f802880bf25ec1b689908053007400782a50132004403e801b034e026c0fa86cb00520b94043800504aa095c02f806f0cc20bd4109800f00623e8c00280f3083210742fc806b0b760b6c67a8cf1008e33ca037cfa3001e006c1a8868f083a106c17a83170bf202b4195832f05360aea02fc01b034e007400782a50132004403e809b03ea19ac7d1800504aa0d2c0ab868f022e107420d85f900be4812014c3cf00520c3c52883b10d962cba033ce19058a3922018ccb105b6392200ec005001e00c415280990136007403782f100b61b4c030931106821b34033824505860842084c37b0a262b22030c9e50da64c441bd837506c60182037c00f054a0264018800504f2183c03790bb056e02c401b86d3262202ee06a85f880df095400d8317269a0cac037401d801e0a9404d8087013201e40188631000a095412b82790036033422890b91f8a115c05389e5004a029430f861b0da6019c988847f01aa1b6420f85f90482142c10d80eb02b204dc00e92d702ea146c96c80b305ce2b12059cd451d1239f42f9810c803b386471c8e3f1c8e38f400e8e3a814f029c064407b80f63a12051ce19058632c2037c2f105ea070410983968063001412a800f00360a9426e801985ea0c5c10982f10396070419589d08023487485c400f801e006400884ce80571b6c4a5401180560064008800f1ff218fc3e1402b800a006402b80110146003c00d8aad05c2017400b8ff90f860bcc8ce8c3b256209bc1d740198022003c7fc8019043e00ac00c863e8057001412a82650146006403e80111ff20a74007825b003600ac189822d03fa00c403782db1ae605ec62f403185b20b5c646817b184500ae05180191f46001413382ed04ca00ac2e3801100360954181825704c601f47fc800f0696054c0a3833f027e07d4166868f0a4a0ac431a821b03c219542a884b8803300447fc800f0062451c30f801880c303b4494401980220014018829d0146096c05d80b303ee00641a0845300c2058402d4019814600440fb80051ff2003c018829d0222016c08482c31d1a3a2400c81a2821300440028ff90146003c12d840918fa09140bd8134816702ec00880051ff2003c018914701460d2c19f806100b604241618e8d01663a22084c0a3000a00440188ff9001e451c19f806100b6042405dc011000a3fe40078031053a028c16082d701760d2c1a0806100b631e4607817b06f2279205dc2d7058200440028ff9001e00c414e80a3017607dc088805b18f2303c6638ccb02f6068e341813593ca11e49884111853a183c22982b70846074489440bb85ae0b0400880051ff2003c018914701460cfc030805b198e332c059c6830da64c42030c60f1f360ada018c0110146003c09a861f04b6003c0518011000a0a74133826304ca04d400d85e300ba001c36982f305ca3fe412a806100560c0c05990a70222068c05d81c3069600c20e1cff903de07dc1168453125205da018c29d0176027c9708ff904f206fc0a3833f125219546268edd1dc23b5c0e185cf047e114c213803109d6408205dc0f501e23162018cc4d1dba3b8476b8edb01e200c42e7823f01763b6438086810b2612220d1c1a319b10446853801b000a178c02e800725c23fe40df82d7022213c41a5834108a64c740ec83cf163e08ac1d38b0284572bcc1ba8a0883b331ec6668cdb021e0f12088c2d7000a3fe40df81d9067e44840f781f7045a114c1158c7b19b6044467141d985ae4b847fc83510caa051c0e1845303b208ae49483cf04022c2c1d38b3084034a7407b8c210d0630920eccce119da339c7f186a11355070e012838b08ba108c25c84ff03b104d6002805d1ff20bcc0e5858503ee054c92b405d8036084c107814f03dd00460078011099e0044051800f03861b6c36e82e5000a) (ReplayFast.packedGroup 6 0x1d6439687df0352484c1744157854200ec0c28cab05da0aa487390e5054e026c0498267011e1b7493982e501a200143c883bf076606447d2868711c205fc084834902ae07ec1fe814306220ac410d8641088e0c3c31d8947130a26ec40989c0832332ac2e391a082af00140ab83d302290616153808f24e60e120c0c3bd050105f650c830f13660f820bbc1bb0aa1018e03191e7227e1ddc18783f6811f49cc21682a724e600ec17280d1000a103c0bb90e519560a84873826304ca0bb40fa86830d0e023c0fd8fa5083a06440cb821707220c0c1e185c70d7505de153927305020a8412d8263081e01e404d81fd016604fc13087510e2e000c08b857b24ad05862148423214e408428d9256828f09843a687f9022e485c0de9078822f4c241868116826b16bc8e541298d0205f44704109a60e31dc16d8d3a81d32d9452e8a1316be48bc5ae40db861a0eea066cce105a6370a02fc337004a467201dc2a7007610742f08457000a017c066868f05e6199c229833d0692084c10781f107361b5c1e1405f854e00ec2f0927308ae4a1c04d808704f2017c3c883f502c1017e00281f525361acc8cd403b854e042401d82a104c6099c04d80870132024c13c86d7000a1acc02f40ad85da01cc8ce8217004a05d202fc1fd000a02b42ef834923364a6c346820500be0afc1698b111979017e04f81350c7603d402f40ad83fa19ac30a80050d1e142c20d85310a4a00f47fa80ad040a036c02f930906164cba056c2ed00e6010c8ce85c7028e009422e81e70361010e17682e501a20ab41db8407005a090408a8352807b106c01e82d319b633a46708cdd008602b201ecdbd192e372c6e18dbf007a02b631d84e080770a9c03c8099010e026c08482a104ce098c07486dd012609e417280d1000a1e441df83b302c200ec2ef80e7067a0d248cd8213042a0624093929b02161314094809f015a238409a82c31b4234bc6d485d107e104d6652817f18ed04a615f82d320c632f2056c09f0d0e061201dc03b2536424c954820513421a0c04f82bf20c63a4204fcdad058632a201dc005073a0aa48cd919d0b8e172c2d8809f004a0cdc1a98129014205dc470803b026a060405682d320c633446818d071a16191488b844707ce1fbc18785a51f8627044a389850866156c85940ad8b96064c0ca8e151bda06cc3bb86e505d218ec0564195832a133422e41958e2626846f28df707ae37ea0c9ccad193632a40c98c94826b04d4169906319b504d66de8dcf192e3a9c6d9403b8b9600ec09a8e0d1bce38246db81938c8a10420bbc17701c7038c3438685255638520bbc03b026a0faa0b0c00507660efc36e82e501a245740a3909305e64aa410a80e102ee05844d08204831f14ac0c2cca5058636a20b0d29b01aa1a0c34285090a6e05820bbc315091d05862958e08828f466c8ce85b1004a124c94f40e983fa07d494d860f05da03a40a340e381c60b4c674868119d9051e12d840f016604fc13087510e2e05740029257028e0d4c203912109ce139455985290dbd051e09481532202061209fc975061e2bba09ac2d320c6341208dc4c1083d045e187898e82130a9c04c81090dae10b2084c2a70126026400282790f2a03241de840f000a0f0406a841f0dbe14a492b40f3824604d206dc30d061e18ec4c7814d130d03363078208816700141ce830b061a036a056cd1d05a637fa051c2ad00f9028626b845c810725ec4999079137101f617280d1057605c47f5407ba182077c0eb81b080e70e44058919c80d7084c10a8189160e01ca034c00503261acc311406782c60dfa02dc20f042a04ec0cc403189a6118200ec2f913c62af41b689ee8037063c0ca8216801f4a746704005801e001400e801b0db610e43f5401b959612fc4a5400f801e138c002800f003a0bc417a8213015a006c024831104b216bc878934c8037003c00e80050036406417882f5015a084c02b8031233a0e5c192805a80bb304c6578ce90052336a02dc00f003a1f0c17a800500ae00c4556805302ce017417286cd0da602841b58176803700740078005009e3c0c00d805b12ce1faa02dc01d000a015c7fd804f1e0616bc007801b234a019c31f8082806f2a1c53b8a3715623ea455b401b8b5e006c90e82f5062e0bc415d80dd06563f144b386210f85007603e800504aa00747fc800f054a026403491470c7e00747fc800f054a0264002825500fa01a48a3863101362794035801b010e0c0c13c86d32622035436c85f9006e016c051806102120d0419f807b048a107416180b280d3006c034813f062d01ae00e8ff9001e0a9404c80cd228e0b5c160800504aa006c043830300fa09e431f86d32622035436685f9006e32e41cc83cf00d6046a01bd0bb006e0702066c00f00fa007402e82f48177358c62a817d1e1501f600e8ff9001e0a9404c80cd228e18fc00e8ff9001e0a9404c80cd228e03cc04d808700fa001412a8257037e006c0608457017600b4030810b03fd03360028255003a003c15280991ff2487417a80cd022d03ce00782a5013200747fc80f3043e03cc0028255003a003c15280991ff2487417a81178622083c0d685810c7e495a079c457003a3fe400782a50132001412a801b010e033404d82c100fa03cc1a08116823725fc1d38994822f42fc8a381bf018200b4030810b1cd6)) (q (ReplayFast.packedGroup 6 0xecc2e386dd004600ec12a8fc5068e0b940688257077e0ce41a283cd003209e41ce829d04ce0994176819d15e20b242858fb70562086c32a845f0986105c95384830aa215540de800905b601fc08780f50346265c24289a4821f3e043418f7c8013043c4d080091a361824689410f801e08043638639130626e44a281a5036d00c600280110766171c36e8023007609547e282e5003200c415282f5042a1b5c8d0845f0832141c0be806905b639747b98f6f008e3de2034ccb31a2a343c0238d16806300140088023007609547e2834706720d1400c829d00621a3c05d813f01b60b6c1fa806881b71a3c0e188e1030630b40bf8c6e80d31a3c05d817b11c201a406d8cd7021e323a09fc019007600140088031004609547e283b30dba0efc09f41c3a1c60c9a0bdcfed181605fc60e413f84ca0a742e38255214e118421385872042066c86e40318076001400883b30b8e008c12a8fc5003204fc018817a8323349c64681c9184505ee132803b000a00441d985c70dba008c12a8fc5077e0064230858721ba066c36b853680ff01fc6398c6b01ea068a03fc0f1034603e42374009801234746128d2b0322323a004c0091842304460d8c1918e6173c123864507ba17c42d54009801205ec01983810eb61bec03f913501ee3432004cc8b191a32146418c810b9e00220decf1903e60b6c2ea8cdf182633a466e8ce1001300241b8419b84ca099c12b82e501a212c425782cd0562086a09fc03b000a00441d985c7004609547e2801908bd036e03480db05b604fc63a8d8d22b63e3a06dcc8f1a1630948ad8d2a80c7342c6128d2b00c63442034c68300d2036c16d813f07923b3206dcd0707923352034cc8b05b63622008c01900760b940688005068a0d1c0d3806907720f042e380db053a0bd480c8011041e08540de819b083a070a0ded1a10d1e103c0fa810881b701a417280d1034e0a9412d80db01664be40de41c3800a1ad423141bd81b6495a09fcf6b0d063d9a059c6cb0d9e000e0fe840f03ea02cc001813e81b7001401d82a505da0b940688255068a036c82a87950129036e06d800500d20ee42e383f5000a006435a845a8177042447081bd05b602ea0decfed1825042678c81bd05b604220decce50d0233a20d4ccdb19d2304c66e80638aca018a06dc069000a1ad4034803b05ca034400280190d9e1b2c1dc85c70782069c1a2839d2112154482780b70326036c0744193800a0e742858193247a03a20c9c005073a122c18680f91406271c50390ed0951046e9728126822f0b94068879506be0b22079c39103b60f0a034c2e501a2001401d834704aa0ce41a2801904f201a414e8099246e0c5c17a8215024e03cc08b811b0cd61a3c20e853103260edc902419385de117a08dc40f01aa495c264811a822f07b414040f385ca034418b90a901e6495c2559193071903ce0028281076e171c87492e324ad01a6079904f085a0b9406880f300d2413c152825b034e103c08b92f903fa07d4059813f0aee000a08bc0f3209e495a034c0f3000a00ec1528347068a006403484790d1e14c48278117076e171c230411785da0994133834704ae0ce417280d10786090415782ad0722085c10d82cd023e1952034c00500760a9412d82e501a2069c1a3834500d2103c08b81f509021b7a0a3c22d03e1045e92b92f903fa02cc09f80030a524b8a084d0e31e15000e13087510e2e045c2898147000503ce002803b05ca03440d38345003203cc23c866b24ae00141a3868f0a6219ac1a28109028b051418680f90f55051658e8145142506460bd831a8213142c06280bda47a02f2079c00500760a941328795059a0bb41a38255068a01a47e2835f03da03ca034d2db0dbd006601d8069209e04248348019000a0d142f1861504f20e7419c82550f220efc1d983470dba072c31182f30c1a084c0b386d703260fd422985510322065c3d2817b02fe06f40d6837515f22b8c57a81cd1481065e0cb81ad0352070a0c8c005073a055c0c8819503620b0c0e38c3d01e224fa0d8cce10c7603a20c9c21504260624093810b02ce49ec36e82e501a206c49a884ab022610a42608193033206fc0eb89c902f630941618c4883af31c47c6915b1ec906fe0df817b11c227248c686831ec506fe0de81bf182e0b0c62041bf878a0f240e38c10837b307c1618c42833306fc0e181bd033235420e1cd4d0586322a0dfcc7f0586351a0dec5cf0d0610442d3864513ce309a0c9c157032206540d98437032506ce66d82c31cd506c693d8185084506b65b08b690aba297a0d4d2e90d0606661618c8e832f32241618d4a832b39e41618ce8832701041f983c5038e33748c08c12832339dc1618ce6830b059c36e806b032206140c9817f0f49064e98f87a502f6318c1e48c4a830b06146a482c3190d06460b08185986a0c3c49689a90a2626920b0ce75058633920abcc7b0586350a084c03b0212006617280d100920a7400c41098076001419c82a500d2413c1a2810905e6084c107839b0d660f0c0f8845302c1042601d80050d66072a034c03b000a0d142f182e501a2013c19c80190f2a0a74133845700d203241db84290846284403582f2811f0b9406882ad0722058c10b403b854e023c01d8279030a055c33c90e7195643941e680050766171c8d0868f1f4a0d24084817f0702) (ReplayFast.packedGroup 6 0x1a6001861f00d101ae1a282a680d3000c00382f304260b94068800500220f0c0a792fd042a0bc403880e100d20b3409385e300b6099c03582e501a2109c210811280d7000c36c82e501a2001c17882670da602cc1d74069800a0b94068800705e600441e1814f00d6001c179820f042601a4214406b800a00441e182e501a2001c179814f041e084c05181f125fa0bc4133845300b201ac21140a388ae001400883c305ca034400382f3029e4bf417882670846031c0354011800618fc001800700220bc413382f301c20b9406880930622414c1d7407b86560e6a034c45708a607c2008c2a7000e0bcc109931b0009001e00186cd000d002e00a800a800f000c36d80110136001a032c9411286252449e80638aae0192003c0030c7e0044003829d21520b94068800300920c5c0029237068a0bd410a8339024e01a42559193095a4d4480c802100c61b640d38347004a083c06586d300f218c413c839d0c2a07041d783f504fe117405185ed0bf2272c2aa83ff01aa238405389b3061601ec59540a78176029c02080ac814f3d847728ec11eba029c72640ad88fa3e2478483c91d9101a6001863f000a000c008800700920a7480c82e501a20c5c01080630db2069c1a38339004a0bd406590a90da609e41ce81c1076e028c056841f2596114c22482df02ee01a4069830b01ea02e41ae40ad80f2035405640bb9abe04c449440ad94be2d844d481ad01722cec07d40a3853a106c2fc80f080c7035c31f405f85ca034415782ad0722086c0b1910c800f000c003863e807f2c544fe8fcb161d00c64c7892b044e02ea003c0630c1e004404980030db2026c043809905ca034400292870542099c176803f000e25a4018403f8b62177c1a9804300bd00c615082ed04ce4a1c03180110126000c36c809b010e026413c82e501a200141d786d30062039c02190f90b020f0a018c2ed000a035c154839d014614dc16f80e3076e437485380ad20420864018813109760b4c01f8d171a421e0c6874031925200c2071c0050786038c24d844d21fd038e16f8537000a0e742c380d3061612ec169920d1a3d034e16f80d28147001406b860f0c2a028c1db91e10b8e038c2aa84530216140406a89a906162c7a085c005073a142c01e892906162c6c11485970f8e1fcc085910f216a2c12085c22b1661038e8f1845d08321422051c3c30482028a03dc07b090e11d407d86c301723ecc52a407b872a27f2031c01101320a84176812b04c6099c00280730126000c36c809b010e0d2402183c303be054c03d8217021613ec369800507861b6415482e501a20ebc8f0806312520c2c57487ab06ea2c7a031c005073a033408b830b00c6038c4d44117a64a262407a8ce48217000c00282a104ce0d2419d80db85ca034432a83ae8023000c36d80030d9a000c008863e81a7043c06d401185ca034415385e3000a000c3698011068a059c1528267000e06742858265034e0d1c12a83390db24be429390470caa045c06983c30076401c22991e281a700141ce83b7055a0b3425a810b021e0c2c5268b1901a62c6a087c98903d626a2085c587000a0e7406d830b1fc6483477d40db931200244d240d78486284205dc995131e26342ab86aa8023000c36980030c7e036c0028003054e095c15282ed04ca099c17280d1034e0d1c19c86d9055218c43078073000e190432a8429084e115c8f283f508a611242a8871320420c7c27f82cd042e0ab410c801112520c2c9928c66802300141ce80bb264a0c2c00840bb8176035a06dc00301b618fa078c25705ca034415782ad04360b34059865481b7001400182a704ae0a94176826504ce0d1c19c86d905ca0344003865501660b3415680db0a6e0fd401d40db800600141538257054a099436c826705ca0344176800706720d1c32a80b3059a02a408182ad0c8201cc30a850b034e0944154863104f20e740cd84a509f213ec10b82190176035c494830b1636166c3e3873d05c603c46328c6918da17c434183e681af040c6288030817702ec49480f501ee30942238c2081773f8c01840b3895a12cc29b407f931e25d44c990791255018e4c48031044a24b201dc4bd084500461e887690ebe00444968513135100c64c483d10ed21d7c0048011936a41344c040098dea268c2ab89aa800700ec004801900220b940688005068a1e440d38ff305e20bcc12d820f02ce10b400190a324ad006614e82f08023002400c803b04f20b940688005068a0ce412a8347034e3fcc17882f304ce00441df86d702ce0384064807f0dba084c10a8189024e00c4261806280ff02ec06d82db058a330c63c8ccb181e04a46634063842608540c4812702ce01ac29b84eb0962018c16182db1d5a3a647588c471cf6173c03f40638b0e018c0cb8191058a33140e48c0e80c700141ce81b1032900c636e8213042a0624093810b01c203240b382e501a200c49a884ab02261094260806305860b6c7498eb11cce353c1e48e7a80c706a403181bf033100c636e80e1019200c40c284248063084c10a8189024e042c07080c902ce01ac29b84eb096200c416182db1d263ab474c8eb1188e39ec2b2807f8d06035a018c587035206440cb82c5037e332a008c2f302ce0bcc10982f104b63fcc002839b01660f0a004c00500220ef401890d3002200c411b86d7000a))) (q (q (ReplayFast.packedGroup 6 0x17e02883bd1f89017631d80f712b9005600180430022001c36d8005077e493400a8013185e10a428586dd0032012c1da81ed2109012e05b9261007b00141ce81c5015e06941d98a86802b0014008800305da010c01e801504ea16dc924403d9f8a0d7c01e40438fce004201ec3b503b6472c10b85b72379008601e8305060e2652008c011000e18fa009d3011e060edc09a401180061f0c00880dd05160b9406880a90186019c04b90888023000c3e180dd2056000c009800705ca034401085c7009609b4008805d000900463e185c70d9e0aa405b80c30d9600440dd92ce802300141ce8043061a0c245418a31151e42740084043800a0e740218305164e29445968a05245e2ca2021c005073a010a025c0030f860374009800500420bd42e380070096017635a84608097171c3e191cb018616dc2d7900904b202dc3e186cf21124b3c3658005073a0dac629923d0087010c008402180260ee4002401380061f0c06e8005002600841e180c5012e47e2010c23501ba0e44047821701860224080401380061f0c06e8005002640ac1e1401380061f0c06e902b00061f0c00282ad071e0b94068801304da0d9414882eb011a0402009c007000a0e3c1c880030f86012c01092eb0026439c8728ea3052e18ec7ed40138006001c002838f055e0e443e1804b00424bac06e86d5055a030c009800b0dce093c335807d06a61a3402e830506122c72009c0b71396000c3e180dd05ea1e2c211842718a61154225850b0d1a408c1a984d900263f6c002839d061a484c54b8a31151e0b54483405d889e48b4550402180061f0c06e82f50f1616b4334900904ea1ed4010404b81ba0bd436f91c7047a06845e390152012093c85185ad0b7210141a9404393be2abc51b922f15690086010801507fa020200dc925061e277a00bc3ed12a1004609c8a90800f001c0028003155a005c8ce83b903961b6425f83b707660b847fd805706720d14369801105ea0d8c0b389cb06d610a402e850b035e11b400d8305131e25d44958995127a00fe06781870f91006e01e814b12724a2c4a84011800e00140018aad002e46741dc81cb0da61b6425f83b7076600541708057068e0ce42f1860f0c2a0b9406880111fea0ea481f933f081630ec1ff842b0b7600e4014801b0caa05644e58497007e0c14183898f131601944ca898d0aba080a01fc03d029600fc51a8063146100fe40b87c90f8a1ebc3dd84f320822a9a01eca9706162582014c3af25a609d200cc95b061e2ac2003c005000e0efc1d9919d01c20bd400f8017004601cc00186db24f6466c13a85e10032027411b81488033000c214803b0a364902003c0050d66001401482f501c246741c7800301ba1f0c10a820f0032000400380730da617e41b4803d05ea04ec06e87c3000a03848ce861d01ca024402f403d80060004846836b0096107c0bc803c8053006417680030002001c002807300521bc414587c30c3a006c80485b90116107c22983f5088611ac24e4029800600640008ff500da001c00280730052187436c803f013a17a400b804b233a107c1c783530086135426281ce80871b4c29b84432572437a01fc0290da61b6400c82ed00060004003800500e640ac7ee83c3071e0ab401f841d07ea141c16f8365073e286a01fcfdd0db2000c00086d30c3a01b417280d1011a107c0168365201216e401f8353024e1314221403f862a050c99a402980320bb40018007000a49ec3e190091fba04141178477078500666298007000a01cc307800302061f0c36c86d30052114c224855100320bd49a68215071e0d8402d836b07ea00fa00cc02908a600140398003000e040c3e184490aa20bb4021801b0006040c3e186d907ea006200dc2e501a209bc03440198006040c3e186d318a61e2c213850b003600640a38005073a043c18581af15222a3c8768a308033040c002839d019a3f8c00c40438052000c00381030f861b4c36c8c5305da114c0028073089215443e182e501a20fd41fc803f06d609bc1368291075e0ab49698329078608340b991e3254e0d2432a40298006001c08187c30da618c430782e5000a010c17a934d042a0e3c1b0802900b60daa021c0030f860b9406880050846010c3c585f700d34b441d740438da61b6417280d10852108c03b878b0bee0ebc969832909fa00ec0f2853706a60554021403f800a0e740b6838900332544004895a8023000c00c87c2800f0014039860f00060b9406880a908b2284422b8451071e0edc3898007002218c436c86d300d201e4000804505021b9c188806701ba406410b807d0246272c10e841f073e402428585ed06a6195c0518305027a00fc053828f1dce3c3c779851f1d71029e6e18dbf08d23702051c0a320c63b9c6ad91b31dc5028e6e58dbd021a34c2034c0110da618c422b84510e26001c0028a11071e000c1728353084601a417a836302ce0dac014cc53014636446e58dbd005230c2051c56920c6313c773923f1c5101a63c58239204100662148423204213e42fb80da8023115c003800514220e3c8cd85df06a5001e0028a11076e0e3c054807300060b94068909901ba0bd400386e7022a092a003d2e506ca30ea001c0030db6000c31f80030c3e000c00382f104ce01a400c801105e601c4070821504260b9406880050786053c049910d075d) (ReplayFast.packedGroup 6 0x4417f400b801a0144002800b244a000c3f580b7000e0efc1d983bd054e182c22582a5003e029422a845704ee16e436b820707ea001c36e8003002e08dc7db92810036008200bc003000e1b7400b802183a20bec569401780060c3c088923c802748ec90986390c760632005c0070476003402880b7000a1b5c005819f0026092402b8345017e0252009c0070dba00141de83b3077e000c1ce82a718a600dc17e8a7914d628bc53a8a7b14e6069428681c48017001c11d86d7001a00141de908908960ecc05b8003073a02fc22a845707ea0ad406f86dd0026015c1a282a522521544213850b01d2000c002839d05fa002c4e189e921da27aa009c0070dae00141de83b3077e000c91d82a7002630bc01b801502da0bf431c863b14ea0534537400d8006003400b87ea80370c3c17e896d0282088449d40198032020c17d8adb157641e44f64019861e0bf44b6892720f2258a00bc42322520a92006c007001a08ec002804f0492000c84484230852041c89482ab054a4bac2d6834506721ccc27c811a801b000c00682a70fd500360038005077e003200ad2b313bd004e7ca8270801b004c61780c5017e0034003823b0006422497291d7002a005c15a86d7247602bc02a8a77146e2a6c5438ab5156e29fc1e5862f20ea1a5433b90f4802f00141d98006802b001c06284230852004c617800d0006001493d86dd0e66146c1d9803705fa29c2009c00d000e08ec0018271002342247ca400d80060034151400b81f248f2003c003228e2b2c8278003228e02fc56582a50016013c124800704d20a42003c00b009e000c5659147017e0924002806b012a0a9407f83c72112001c36780b72252108c213844b07ea4b3c3658192800f000c1e380031596001497e9147000e0f0c844839a801b44a421140078006451c565904f000e000c00280a907720ad2003c003228e2b2c0028007209e0ae405491a501e60ad42de838f054e01ac152871904d20b3406f816b2042108c1fa8455250212da003c003228e2b2c827800315960a9400191a50b6e00140798007228e09dc894935300ea476c11a823d0846109c1fa850b000a000c565806b028a02f2005c003054e2b2a003c00303aa451a001c013000e1b3436d8002800f18fc0094003800e004c178800d04de000c00882f3042a002c014400d802a000c00882e10c2a001c0098ff30db2008c17980e105e2424c80485ad0b72081436981d30122405c1888039031e1074297867100420384109813b06a6049419581cf0aaa006400b830b001a253a00ac00700260bcc070801100160bc417280d1008a005413781ab075d0056003800500263fcc008800305e60384109820f0746000422b841f0a5e1b4c8d882e105e218c480485ed002a00661828307131100560518389021d004e00a86d1000e004400a8ff3000a0bc40098019202a2a0419c901c80333fcc00281811955004e0018007002200547f982f300261b5c92782e101c2085400582e501a200141de82810dba4a6c148836501220cf402592a900861a0c15f809e802300ec36d803b0da200ec0088007007e006480e89ad02320bcc0c48053009a32aa00cc03b0dae00fc00380031fe6493400382f301c208540018ff3249e006c008826d00760b940688005077a498436e829106ca0ce46558c53016e014400c8513007900fe008800705e600fc001803b0fce004400382f301c20854109924d04da006c001801100761b5c927861505ca0344002839d06b20ef493086dd05220d941fc83390676314c02c8019016e1164228922f0a2607342a88a848077005401d863e807f083c09d873a8077001c00a82f3042a0044178826f04da000c014c2e501a200a2011c14b060a0c1c4c74015800e000c7f987c280230044003805b05e5004e93d934e80230014001800700220bc4179878b00e20efc13a86db24f6004c3da8caa8027001400883bd000e0bcc07080031fe60bc43c580c900a2108a008c00300221f0c369800700060044178878b06d6004c3da929a8027000c3e18fb90c7d00467f980078022004c0118237000e407482482ed029202c409080910621001e00980110046000c0028091002a0ef40034015a02a09641d980ef05e9001e0098023012e004436b82810006001c36d924f21ca00141d990e70b8e1a1c00a40238006004c00880070dae002c01186db05520014927809d008a012487283bd0076001200dc01b060e0c24499400b803e002a01dc3bf0dba439c14b8042802b46847d24013802200140098015203a0cec4d640158022004c0018005002a0d1402d83b323be0bd40b282750b5a16dc2a08258802b00440038003002a07e401d401380221b6c00886d7007e004400981f90552000c002924f077e0ef4926926100ba0c1c184893300be1b74952405f82661f143af83590f7a260a02ec6dd0085012e183830906f900fe008801303f2001c001863f0076015c21486d70a160aa4002924f077e493436e879124c2010c1838309254a25ec4998227007d010e00d8019249a00141ce926102661f143af83b30f7a433c187894e807718fc8728fc71d460a6402e4013800a010c008805f002a004c10a82ed06cd004e003863f0006010c214850b000a004c00882f50dba1b449268c530032012c11883b503b600ec0378216802b00440028043002a)) (q (ReplayFast.packedGroup 6 0x4103809b001e002400283bd07660034008829d068e0ce41b1800b06ea0424285841d003e117c16d82c5057232e2008c0070006002465590e521ce0adc34385b70b5e16f47d2841d053500360008003040e001c13c80d50126026c002800d002a0a741a3833906c6001c002800309ba0ef400090b90156081c007800b00260dd40028007000613741d983bd0dba00041038009002248f400f81d1058a0bec0178e71008e39ba00ac007000a000c26e83bd000242e40558093001a1b74103809b00120a8412d8013002a08e40be9243006a43a200ac005000e000c26e83b3077a1b740048001002a438c00f401585aa0b146d68d9d0d0636c2009c005000e000c26e83b3077a1b740008207001e002403c800b003205741ba82611f421d4400881d10e2e088c0c54009800a00241df80090002000c30f91468013004c36980010006004c36d9311000e252c13c80d50db2008404d89e50a26021c049863102b6001430e861b002a005c1db83030012007400d829105ba0b3c1068215016a1124226841f004e14da00ec279000e001494d8161032a0a741a2841d02ae06cc020847d0be617c4715401b93ca07749884009800e000c00080130db6252c049808702b6005c181931104f2035436c802101362794289861500f200141ce845908a207a40f180c108ae154423d816f005a107c075815902e2047c09b853721f2195c1a3803105420bec12d8ac3090e002200bc0150002000c00986db000e252c04d89e5010e024c36c8021262218540ad80050786005c011801b003a0cf414881b90735008e19c839b037206d4166401d800600141ce801b2536195c00e822b06ea4adc51f4017800a004c36d83c30db2001c00180011296026c1208015262209e406a802113ca144c043809308b2114491284572172154423d839b083e4c8419c83250932146c15080390052096c00440158026186c00080030db64c44003894b04f2035436c802101362794289815b00f200141ce82b9217e01cc85d8a6d056e0ea49668025076e090410b8159026e005495c836304d60a741d78017083e0fd44c480230601005e20e85370cca02841a940158002000c36d80071296026c4f28079262200141ce86d90042144c0ac813704f203540438175002a00a4004903904b6018200ac3f50869004e30a80070006000426e8005077a0ecc36e801f0dae004628580070006137400087eb0dba026c0078279040e0354289841f07ea30d418789a48003001c0018005002a18fc26e83bf0022001c00184dd0dba001c00184dd06ae03647ee823b0132005c00a8001011a00141de83b3056a32ac02b8339068a107c22f846508e613041774011818a02fc003800309ba1b7405b8099002e0054000808d010a00141ce83b305220ad4138801300ae107c285801106120bdc0ec4011806e004417e861714f5004e001801302f200da00ac0330da60052019c015000e00ae00186d709b9005600286b30029005e06882fd05ee223200ac00701320b8404b8003005608ec36d86dd24f641140bc801500663f741ab836701b242ec00b8205253618ec9578ab4806704b430a8007013200040468085000603f485f8457017e031420f802d0a1600440da8217023a0e6a008c005073a00dc17e80108057000c0038099010a0234961809700563f74170803300064b0c002801b2442074a019c0070132000c565861b1fba00048f68151012e0b840428005057229b41b2837304e2029c0bc92c105a6418c1fa8cda8057000c0af8005217e02fc062802d078606d403d400d9f8a02a41db82b4801300849888005073a279490d907901da01fa003c0070c7e001c001800d001200aa00dd2a9002e1a0c94d4009800e1b6c0044017813e0afc1698cc68013001c30f8007054e00340ad86d30db2095400282a500d64bf400d80030066108c213845307ea112423d80090e32407400b40098a16008498880092086478c7c989e50072262401482fb20fa2ae2004c021000a0f0c811800902d22622004c50b061604bc004403986f60022019c0770bee44a41488fe90e320854810843b08fd0026002839d06160022014c0210047262417d84871585006e001800d02b6001497e82a5054e013c00d8fb880432b2418592bc803701dc894871920424d6c148400d82060314003863f0206001c36d800d02be000c85f8007000a479430f80bf018642241e1839b065a0cac1d7802d0826108a006c0050006001c31f8103211242fc30f800d25fa0e6a006c6db0785002e94a800c800f001c00283bd000e00141df800a801f452418782fd124d00364bd82fb1575002e001801b000a001c1d987eb0dba4bf4006901d054e1b5c38c817d003e0b1416d8207054a09ac13483470016005c00784150c720af40e880f7181d003600d80030fd6001c15280050766449c89486dd00d609e400584270a16007c30a82db058a003463c8cbf181e33042e6803306e1007e002839d003e074417d8adb15be28f40e68ac0803f00141ce830f05fa24ec4b98965039a25b200dc00b02050036006930b1a51003616182db1d59002e0038005077a000c00687eb054e182c05280ab000a001c0058003001a1fac36e82a525fa1b5c80e871908fe408400bc423084e0fd429b401194d629ec51781cd14e90036005800725be08ec05f80c30522) (ReplayFast.packedGroup 1 0x90c7e001c01580010006133c00586cd0016001c0018005077e1372005c0090c7e001c00184dd0dba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29325 : (runProg 6 (evenMask 217) (s29325,get4 s29325 0) p29325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h86 h88 h90 h92 h100 h102 h104 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s29325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z730 15),Z5007,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1783,Z6683,Z1783,Z1783⟩,⟨(R Z2671 u36 36),Z7278,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z167 u36 36),Z4184,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z975 24),Z5245,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z6892,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨Z3085,Z7436,Z3085,Z3085⟩⟩,⟨⟨(R Z400 u88 88),(R Z4672 u42 42),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 Z1191 24),Z5655,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6991,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3376,(R (R Z7672 u92 92) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z584,Z4845,Z584,Z584⟩,⟨(R Z1420 u26 26),Z5872,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2392 102),Z7159,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3642,(R Z7832 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z5050,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6728 u116 116),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u102 Z2796 102),(R Z7320 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z201 1),Z4364,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z5295 u42 42),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2109,(R Z6910 u104 104),Z2109,Z2109⟩,⟨Z3196,(R Z7472 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),Z4726,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1259 u26 26),(R Z5737 u42 42),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u100 Z2273 100),(R Z7028 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3460,Z7691,Z3460,Z3460⟩⟩,⟨⟨(R Z617 u92 92),Z4881,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1503,Z6189,Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z7192,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4038,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z810,(R Z5120 u42 42),Z810,Z810⟩,⟨Z1911,Z6783,Z1911,Z1911⟩,⟨Z2912,Z7347,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),Z4500,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z5451,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2163,(R Z6939 u104 104),Z2163,Z2163⟩,⟨(R u63 Z3237 63),Z7592,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z492,Z4763,Z492,Z492⟩,⟨(R u90 Z1323 90),Z5825,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2304,(R Z7065 u116 116),Z2304,Z2304⟩,⟨Z3547,Z7721,Z3547,Z3547⟩⟩,⟨⟨Z677,Z4903,Z677,Z677⟩,⟨(R u90 Z1545 90),(R Z6451 u92 92),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2536 113),(R Z7230 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z941,(R Z5177 u42 42),Z941,Z941⟩,⟨(R (R u102 Z1974 102) u104 104),Z6838,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u90 Z2995 90),(R Z7395 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4622 u42 42),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1096 22),Z5587,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2183,(R (R Z6975 u92 92) u104 104),Z2183,Z2183⟩,⟨Z3317,(R Z7642 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),Z4783,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5848 u42 42),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z7115 u92 92) u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3591,Z7762,Z3591,Z3591⟩⟩,⟨⟨Z710,Z4935,Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6567,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z7246,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z741 15),Z5011,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1796 100),Z6711,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),(R Z7284 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z178,Z4212,Z178,Z178⟩,⟨Z980,Z5260,Z980,Z980⟩,⟨Z2040,Z6897,Z2040,Z2040⟩,⟨(R Z3094 u64 64),(R Z7441 u116 116),(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4680,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5660,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6999,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3413,(R (R Z7679 u92 92) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z588,(R Z4852 u42 42),Z588,Z588⟩,⟨Z1454,Z5999,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7170 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3651,(R Z7847 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3980,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z5054,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6737,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u63 Z2820 63),(R Z7333 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4444 u42 42),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨Z2115,(R Z6914 u116 116),Z2115,Z2115⟩,⟨(R Z3201 u64 64),Z7482,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z459,Z4738,Z459,Z459⟩,⟨(R u90 Z1265 90),Z5747,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u100 Z2279 100),(R Z7034 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3488,Z7695,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z632 15),(R Z4887 u42 42),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,Z6213,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z7197,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5136,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1956 102),Z6792,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2929 49),Z7351,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4524,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1082 22),Z5460,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2167,Z6944,Z2167,Z2167⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z7624 u116 116),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u90 Z499 90),Z4767,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1333 90),Z5829,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2339,Z7077,Z2339,Z2339⟩,⟨Z3555,(R Z7727 u116 116),Z3555,Z3555⟩⟩,⟨⟨Z690,Z4916,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6483 u92 92) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R Z7234 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4144,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z951,Z5191,Z951,Z951⟩,⟨Z1978,(R (R Z6866 u104 104) u116 116),Z1978,Z1978⟩,⟨(R u90 Z3006 90),(R Z7423 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4632,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1136 24),(R Z5601 u42 42),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2188,(R (R Z6979 u92 92) u116 116),Z2188,Z2188⟩,⟨Z3324,(R Z7650 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z545 79),Z4807,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5852 u42 42),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2377,Z7120,Z2377,Z2377⟩,⟨Z3614,(R Z7767 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z714,Z4961,Z714,Z714⟩,⟨Z1712,Z6595,Z1712,Z1712⟩,⟨(R u113 Z2577 113),(R Z7254 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R Z5038 u42 42),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1800 100),Z6718,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),Z7288,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4248,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z985,Z5264,Z985,Z985⟩,⟨(R (R Z2053 u36 36) u38 38),Z6901,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3125 63),(R Z7450 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4696,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1199 24),Z5727,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2252,Z7008,Z2252,Z2252⟩,⟨Z3432,(R Z7683 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z600,Z4856,Z600,Z600⟩,⟨Z1481,Z6027,Z1481,Z1481⟩,⟨Z2454,(R Z7176 u92 92),Z2454,Z2454⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z5062,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),(R Z6752 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R Z7339 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z4464,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1065,Z5307,Z1065,Z1065⟩,⟨Z2122,Z6921,Z2122,Z2122⟩,⟨(R u128 Z3217 128),Z7488,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4747,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1273,Z5752,Z1273,Z1273⟩,⟨(R u100 Z2285 100),(R Z7041 u92 92),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3496,Z7707,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z647 79),Z4891,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1520 22),Z6231,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2527 113),Z7201,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z5145,Z864,Z864⟩,⟨(R u102 Z1960 102),(R (R Z6822 u92 92) u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2947 113),Z7360,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4536,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z5485,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2172,Z6961,Z2172,Z2172⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7633 u92 92),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z503,Z4773,Z503,Z503⟩,⟨(R (R u90 Z1337 90) u92 92),Z5835,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7081,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3578,Z7732,Z3578,Z3578⟩⟩,⟨⟨Z694,Z4920,Z694,Z694⟩,⟨(R Z1629 u64 64),Z6527,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2544 49),Z7238,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4164 u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z964,(R Z5215 u42 42),Z964,Z964⟩,⟨Z1989,Z6880,Z1989,Z1989⟩,⟨Z3012,(R (R Z7427 u92 92) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u24 Z365 24),Z4644,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5606,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2205,Z6983,Z2205,Z2205⟩,⟨Z3341,(R Z7662 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z556 79),Z4811,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1402,Z5857,Z1402,Z1402⟩,⟨Z2381,(R Z7125 u116 116),Z2381,Z2381⟩,⟨Z3619,(R Z7802 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z719,Z4979,Z719,Z719⟩,⟨(R (R Z1736 u36 36) u42 42),Z6615,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2597 49),Z7267,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,Z5044,Z758,Z758⟩,⟨(R u100 Z1848 100),Z6722,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2774 u38 38),Z7296,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4344 u42 42),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z989 24),Z5288,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2095,Z6906,Z2095,Z2095⟩,⟨(R u63 Z3140 63),Z7459,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4712,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1207 24),(R Z5733 u42 42),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2269,(R (R Z7019 u104 104) u116 116),Z2269,Z2269⟩,⟨Z3451,(R Z7687 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z612 u92 92),Z4877,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z6091 u116 116),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2478 u64 64),(R Z7185 u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z5072,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1900 102),Z6768,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u24 Z2875 24),Z7343,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4486 u42 42),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1072 u86 86),Z5432,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2131,(R Z6934 u92 92),Z2131,Z2131⟩,⟨Z3221,(R (R Z7575 u92 92) u116 116),Z3221,Z3221⟩⟩,⟨⟨Z486,Z4751,Z486,Z486⟩,⟨(R u90 Z1319 90),(R Z5820 u42 42),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2295,(R Z7050 u116 116),Z2295,Z2295⟩,⟨Z3505,(R Z7713 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z658 79),Z4898,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1533 90),Z6307,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2531 113),(R Z7224 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3730⟩⟩,⟨⟨⟨Z87,(R Z4096 u42 42),Z87,Z87⟩,⟨(R Z913 u86 86),Z5166,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1970 102),(R Z6832 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2966,Z7388,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),Z4544,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5500,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2177,(R Z6971 u92 92),Z2177,Z2177⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z7638 u92 92),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨Z1343,(R Z5841 u42 42),Z1343,Z1343⟩,⟨Z2352,(R Z7107 u92 92),Z2352,Z2352⟩,⟨Z3585,(R (R Z7751 u104 104) u116 116),Z3585,Z3585⟩⟩,⟨⟨Z704,(R Z4930 u42 42),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6551,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z7242,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3793⟩⟩,⟨⟨⟨Z141,Z4176,Z141,Z141⟩,⟨Z970,Z5220,Z970,Z970⟩,⟨Z2016,Z6886,Z2016,Z2016⟩,⟨Z3071,(R (R Z7431 u92 92) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u24 Z373 24),(R Z4660 u42 42),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R Z5637 u42 42),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2217,Z6987,Z2217,Z2217⟩,⟨Z3355,(R (R Z7668 u92 92) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z575,Z4834,Z575,Z575⟩,⟨Z1412,Z5861,Z1412,Z1412⟩,⟨Z2386,Z7135,Z2386,Z2386⟩,⟨Z3635,(R Z7825 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z723,Z4989,Z723,Z723⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6667,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R (R Z2645 u116 116) u119 119) u123 123),(R Z7273 u104 104),(R (R (R Z2645 u116 116) u119 119) u123 123),(R (R (R Z2645 u116 116) u119 119) u123 123)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z5008,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),(R Z6703 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2672 u36 36),(R Z7280 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z173,Z4188,Z173,Z173⟩,⟨(R u24 Z976 24),Z5247,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6893,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3086,(R Z7437 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4674,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1192 24),(R Z5656 u42 42),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2237 u111 111),Z6993,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3380,(R Z7673 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z585,Z4846,Z585,Z585⟩,⟨Z1447,Z5955,Z1447,Z1447⟩,⟨Z2393,(R Z7164 u116 116),Z2393,Z2393⟩,⟨Z3644,(R Z7841 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z5051,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6729,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2801 u86 86),Z7327,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z4368,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5296 u42 42),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2110,Z6911,Z2110,Z2110⟩,⟨(R Z3198 u64 64),Z7479,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u65 Z450 65),Z4732,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1260 u26 26),Z5738,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2275,Z7029,Z2275,Z2275⟩,⟨Z3463,Z7692,Z3463,Z3463⟩⟩,⟨⟨Z618,(R Z4884 u42 42),Z618,Z618⟩,⟨Z1504,Z6191,Z1504,Z1504⟩,⟨(R u49 Z2511 49),Z7193,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5124,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z6789,Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z7348,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4504,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5456,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2164,Z6941,Z2164,Z2164⟩,⟨(R u63 Z3238 63),(R Z7594 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4764,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1324 90),Z5826,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2318,(R Z7070 u92 92),Z2318,Z2318⟩,⟨Z3550,(R Z7724 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z680,Z4906,Z680,Z680⟩,⟨(R Z1550 u86 86),(R (R Z6467 u92 92) u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2537 113),(R (R Z7231 u92 92) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z948,Z5180,Z948,Z948⟩,⟨(R u102 Z1975 102),Z6843,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u90 Z2998 90),(R Z7396 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4624 u42 42),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1101 22),(R Z5591 u42 42),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2184,(R Z6976 u92 92),Z2184,Z2184⟩,⟨Z3318,(R (R Z7645 u92 92) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z539 79),Z4800,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z5849 u42 42),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7116 u92 92),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3595,(R Z7763 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z711,Z4953,Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6571,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),Z7247,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z5030,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1797 100),Z6713,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),Z7285,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z179,(R Z4228 u42 42),Z179,Z179⟩,⟨(R u24 Z981 24),(R Z5261 u42 42),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2050,(R Z6898 u116 116),Z2050,Z2050⟩,⟨(R Z3096 u64 64),Z7442,(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨Z406,Z4684,Z406,Z406⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5661,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2242,Z7000,Z2242,Z2242⟩,⟨Z3417,(R Z7680 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z590,Z4853,Z590,Z590⟩,⟨Z1470,Z6011,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7171 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3661,Z7848,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z5055,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z6744,Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R Z7334 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4448,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1025 22),Z5300,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2116,Z6915,Z2116,Z2116⟩,⟨(R Z3203 u64 64),Z7484,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z460,Z4740,Z460,Z460⟩,⟨(R u90 Z1267 90),Z5748,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2281,(R Z7035 u116 116),Z2281,Z2281⟩,⟨Z3489,Z7700,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z634 15),(R Z4888 u42 42),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1514 22),Z6215,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2524 49),Z7198,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5140,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1957 102),Z6813,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2930 49),Z7352,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,(R Z4526 u42 42),Z300,Z300⟩,⟨(R u22 Z1083 22),Z5461,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2168,Z6945,Z2168,Z2168⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7626,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨Z500,Z4769,Z500,Z500⟩,⟨(R u90 Z1334 90),Z5832,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2342 u111 111) u125 125),Z7078,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3560,Z7728,Z3560,Z3560⟩⟩,⟨⟨Z691,Z4917,Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6487 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R (R Z7235 u92 92) u116 116),Z2541,Z2541⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z952,Z5210,Z952,Z952⟩,⟨Z1980,(R Z6867 u104 104),Z1980,Z1980⟩,⟨(R u90 Z3007 90),(R Z7424 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z349,Z4634,Z349,Z349⟩,⟨Z1148,Z5603,Z1148,Z1148⟩,⟨Z2189,(R Z6980 u92 92),Z2189,Z2189⟩,⟨Z3326,(R Z7651 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z550 79),Z4808,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1399,Z5853,Z1399,Z1399⟩,⟨Z2378,(R Z7121 u104 104),Z2378,Z2378⟩,⟨Z3615,Z7768,Z3615,Z3615⟩⟩,⟨⟨Z715,Z4962,Z715,Z715⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6599,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2593 u116 116),Z7255,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R Z5039 u42 42),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1801 100),(R Z6719 u92 92),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2750 u119 119) u125 125),(R Z7290 u116 116),(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨(R u100 Z183 100),Z4320,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z986,Z5265,Z986,Z986⟩,⟨(R Z2055 u36 36),Z6902,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3127 63),Z7451,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4700,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1200 24),Z5729,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2261,(R Z7009 u104 104),Z2261,Z2261⟩,⟨Z3433,(R Z7684 u92 92),Z3433,Z3433⟩⟩,⟨⟨Z602,Z4857,Z602,Z602⟩,⟨(R Z1494 u95 95),Z6063,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2465,Z7177,Z2465,Z2465⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z5066 u42 42),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),Z6753,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2869 24),(R (R Z7340 u92 92) u116 116),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4468,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1069,Z5308,Z1069,Z1069⟩,⟨Z2125,Z6927,Z2125,Z2125⟩,⟨(R u128 Z3218 128),(R Z7568 u92 92),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4748,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1277,(R Z5817 u42 42),Z1277,Z1277⟩,⟨(R u100 Z2286 100),Z7042,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3498,Z7708,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z648 79),Z4892,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),(R Z6245 u92 92),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2528 113),(R Z7215 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z888 u26 26),Z5146,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1967 102),(R (R Z6826 u92 92) u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2958 113),(R Z7378 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4538,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R Z5491 u42 42),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2173,Z6966,Z2173,Z2173⟩,⟨(R u128 (R u127 Z3295 127) 128),(R Z7634 u92 92),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u90 Z504 90),Z4776,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5838 u42 42),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7102,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3579,(R Z7734 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z695,Z4922,Z695,Z695⟩,⟨(R u128 Z1648 128),Z6535,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u49 Z2545 49),Z7239,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4168,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z966,Z5216,Z966,Z966⟩,⟨Z1996,(R Z6881 u116 116),Z1996,Z1996⟩,⟨(R u63 Z3023 63),(R Z7428 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z366,Z4648,Z366,Z366⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5607,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2211,Z6984,Z2211,Z2211⟩,⟨Z3351,(R (R Z7664 u92 92) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z557 79),Z4812,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,Z5858,Z1403,Z1403⟩,⟨(R u102 Z2382 102),Z7126,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩,⟨⟨Z720,Z4980,Z720,Z720⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6619 u116 116),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),(R Z7269 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z5047,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1853 100),Z6723,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2782 102),Z7302,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u100 Z187 100),Z4348,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z990,Z5289,Z990,Z990⟩,⟨(R Z2104 u42 42),Z6907,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3177,Z7460,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),Z4716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,(R Z5734 u42 42),Z1235,Z1235⟩,⟨(R u100 Z2270 100),(R Z7020 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩,⟨⟨(R Z614 u92 92),Z4878,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6099,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2479 u64 64),Z7186,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u42 42),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),Z5091,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1901 102),(R Z6776 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2878 24),Z7344,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4488 u42 42),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1074 u86 86),Z5440,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2133,Z6935,Z2133,Z2133⟩,⟨Z3222,Z7583,Z3222,Z3222⟩⟩,⟨⟨(R u90 Z488 90),Z4753,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1320 90),(R Z5821 u42 42),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2300,Z7051,Z2300,Z2300⟩,⟨Z3506,(R (R Z7715 u104 104) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z659 79),Z4899,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z6311,Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z7227 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3733⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,⟨Z917,Z5169,Z917,Z917⟩,⟨(R (R u102 Z1971 102) u104 104),Z6835,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2976,(R Z7389 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z331 79),Z4548,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5503,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2178,(R Z6972 u92 92),Z2178,Z2178⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7639 u92 92),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R u15 Z517 15),Z4780,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1344,(R Z5843 u42 42),Z1344,Z1344⟩,⟨Z2358,(R Z7108 u92 92),Z2358,Z2358⟩,⟨Z3586,(R Z7752 u104 104),Z3586,Z3586⟩⟩,⟨⟨Z705,Z4931,Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6555,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z7243,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3794⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4178,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z971 24),Z5221,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z6889 u92 92),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨Z3074,(R Z7432 u92 92),Z3074,Z3074⟩⟩,⟨⟨Z375,(R Z4662 u42 42),Z375,Z375⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5643,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2219,Z6988,Z2219,Z2219⟩,⟨Z3357,(R (R Z7669 u92 92) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z579,Z4835,Z579,Z579⟩,⟨Z1413,Z5863,Z1413,Z1413⟩,⟨Z2387,(R Z7153 u104 104),Z2387,Z2387⟩,⟨Z3637,(R Z7826 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z726 15),Z4991,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1753 100),Z6671,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,(R (R Z7275 u104 104) u116 116),Z2658,Z2658⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z5009,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),(R Z6705 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2673 u36 36),Z7281,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u100 Z174 100),Z4194,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z977 24),Z5253,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2038,(R Z6894 u104 104),Z2038,Z2038⟩,⟨Z3087,Z7439,Z3087,Z3087⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4676,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5658,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6996,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3395,(R (R Z7675 u92 92) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z586,Z4847,Z586,Z586⟩,⟨Z1452,Z5991,Z1452,Z1452⟩,⟨(R u102 Z2394 102),Z7165,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3645,(R Z7843 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3970,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z5052,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6730,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u63 Z2814 63),(R Z7329 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4428,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z5297 u42 42),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2112,Z6912,Z2112,Z2112⟩,⟨(R Z3199 u64 64),(R Z7480 u116 116),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4734,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1262 90),Z5740,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u100 Z2276 100),Z7030,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3465,Z7693,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R Z4885 u42 42),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1508 22),Z6195,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2514 49),Z7194,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5134,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z6790 u116 116),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z7349,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4508,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 (R u22 Z1080 22) 24),(R Z5457 u42 42),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2165,Z6942,Z2165,Z2165⟩,⟨(R u63 Z3239 63),(R Z7613 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z496,Z4765,Z496,Z496⟩,⟨(R u90 Z1331 90),Z5827,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2319,Z7071,Z2319,Z2319⟩,⟨Z3551,Z7725,Z3551,Z3551⟩⟩,⟨⟨Z688,Z4908,Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6473 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z7232 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4132,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z949,Z5187,Z949,Z949⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6849 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u90 Z3001 90),(R Z7420 u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4626,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1129,Z5595,Z1129,Z1129⟩,⟨Z2186,(R Z6977 u92 92),Z2186,Z2186⟩,⟨Z3320,(R Z7647 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z543 79),Z4801,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z5850 u42 42),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2375,(R Z7117 u92 92),Z2375,Z2375⟩,⟨Z3596,Z7765,Z3596,Z3596⟩⟩,⟨⟨Z712,Z4955,Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6583,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z7250 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z5033,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1798 100),Z6714,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2732 113),Z7286,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4242,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z982 24),Z5262,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6899,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u128 Z3109 128),Z7443,(R u128 Z3109 128),(R u128 Z3109 128)⟩⟩,⟨⟨(R u1 Z411 1),Z4688,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z5706,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2248,(R Z7002 u104 104),Z2248,Z2248⟩,⟨Z3418,(R Z7681 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z593,Z4854,Z593,Z593⟩,⟨Z1471,(R Z6019 u116 116),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7172,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3663,(R Z7850 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3984,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z5056,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1892 u38 38),Z6746,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2823 63),(R (R Z7336 u92 92) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4452,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1063,Z5301,Z1063,Z1063⟩,⟨Z2119,Z6916,Z2119,Z2119⟩,⟨(R u128 Z3214 128),(R Z7486 u116 116),(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨Z470,(R Z4744 u42 42),Z470,Z470⟩,⟨(R u90 Z1268 90),Z5750,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u100 Z2282 100),Z7036,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3493,(R Z7702 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z645 79),Z4889,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1515 22),(R Z6221 u116 116),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2525 113),(R Z7199 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4052,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5141 u42 42),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1958 102),(R Z6818 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2932 49),Z7357,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4528 u42 42),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u22 Z1085 22),Z5462,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2169,(R Z6959 u92 92),Z2169,Z2169⟩,⟨(R u128 (R u127 Z3292 127) 128),(R Z7630 u116 116),(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u90 Z501 90),Z4771,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5833,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R Z2343 u111 111),(R Z7079 u116 116),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3572,(R Z7730 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z692,Z4918,Z692,Z692⟩,⟨Z1606,(R Z6491 u92 92),Z1606,Z1606⟩,⟨(R u49 Z2542 49),(R Z7236 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,Z5211,Z960,Z960⟩,⟨Z1981,(R Z6868 u104 104),Z1981,Z1981⟩,⟨(R u90 Z3010 90),(R Z7425 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z353,Z4636,Z353,Z353⟩,⟨Z1167,Z5604,Z1167,Z1167⟩,⟨Z2191,(R Z6981 u92 92),Z2191,Z2191⟩,⟨Z3328,(R Z7655 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z551 79),Z4809,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1400,Z5854,Z1400,Z1400⟩,⟨(R u102 Z2379 102),Z7123,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3616,(R Z7781 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z717,Z4963,Z717,Z717⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6607,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2594,Z7256,Z2594,Z2594⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R Z5040 u42 42),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z6720,Z1817,Z1817⟩,⟨Z2753,(R Z7291 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z184,Z4328,Z184,Z184⟩,⟨(R u24 Z987 24),Z5266,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6904,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3128 63),Z7452,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4704,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1201 24),Z5730,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z7011,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3434,(R (R Z7685 u92 92) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z604,Z4858,Z604,Z604⟩,⟨(R (R Z1495 u95 95) u125 125),Z6067,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2475 u64 64),(R Z7181 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z5068,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,(R Z6761 u116 116),Z1897,Z1897⟩,⟨Z2871,(R Z7341 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z244,Z4470,Z244,Z244⟩,⟨(R Z1070 u86 86),Z5310,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2128,(R Z6929 u116 116),Z2128,Z2128⟩,⟨(R u128 Z3219 128),(R (R Z7571 u92 92) u104 104),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4749,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1280,(R Z5818 u42 42),Z1280,Z1280⟩,⟨(R u100 Z2288 100),Z7048,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3500,(R Z7709 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z656 79),Z4894,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1529,(R Z6247 u92 92),Z1529,Z1529⟩,⟨(R u113 Z2529 113),Z7216,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z904 90),Z5147,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1968 102),(R Z6827 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2961 u123 123) u125 125),(R (R Z7380 u104 104) u116 116),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨(R u15 Z318 15),Z4540,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z5495,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2174,(R Z6968 u116 116),Z2174,Z2174⟩,⟨(R u128 (R u127 Z3296 127) 128),(R Z7635 u92 92),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4777 u42 42),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5839 u42 42),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2348,Z7103,Z2348,Z2348⟩,⟨Z3581,(R Z7741 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z702,Z4924,Z702,Z702⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),Z6539,(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2546 49),Z7240,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z5218,Z967,Z967⟩,⟨Z2002,Z6883,Z2002,Z2002⟩,⟨(R u63 Z3024 63),(R Z7429 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4652 u42 42),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z5634 u42 42),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2212,(R Z6985 u104 104),Z2212,Z2212⟩,⟨Z3352,(R Z7665 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z562,Z4827,Z562,Z562⟩,⟨Z1404,Z5859,Z1404,Z1404⟩,⟨(R u102 Z2383 102),Z7132,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3632,(R Z7823 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z721,Z4986,Z721,Z721⟩,⟨(R u102 (R u100 Z1749 100) 102),Z6627,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2610 49),Z7270,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z5048,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1859 100),Z6726,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u102 Z2791 102),(R Z7304 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z188,Z4352,Z188,Z188⟩,⟨Z999,(R Z5292 u42 42),Z999,Z999⟩,⟨(R Z2107 u42 42),Z6908,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3194,(R Z7469 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4720,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1256 u26 26),(R Z5735 u42 42),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2271,(R Z7021 u104 104),Z2271,Z2271⟩,⟨Z3456,Z7689,Z3456,Z3456⟩⟩,⟨⟨(R Z615 u92 92),Z4879,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1500,Z6131,Z1500,Z1500⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z7190 u92 92),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z5099,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1905 102),(R Z6781 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2880 u64 64),Z7345,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z275,Z4496,Z275,Z275⟩,⟨Z1075,Z5441,Z1075,Z1075⟩,⟨Z2134,Z6936,Z2134,Z2134⟩,⟨Z3223,(R Z7585 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z489,Z4757,Z489,Z489⟩,⟨(R u90 Z1321 90),Z5823,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2302,(R Z7056 u92 92),Z2302,Z2302⟩,⟨Z3528,(R Z7716 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z660 79),Z4901,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z6447,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),(R Z7228 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4108,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z939,(R Z5175 u42 42),Z939,Z939⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6836 u116 116),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7390,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z334 79),Z4550,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1094 22),Z5506,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2179,(R Z6973 u92 92),Z2179,Z2179⟩,⟨(R u128 (R u127 Z3300 127) 128),(R (R Z7640 u92 92) u116 116),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R u15 Z518 15),Z4781,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,(R Z5844 u42 42),Z1364,Z1364⟩,⟨Z2364,(R (R Z7111 u92 92) u104 104),Z2364,Z2364⟩,⟨Z3587,(R Z7760 u116 116),Z3587,Z3587⟩⟩,⟨⟨Z708,Z4933,Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6559 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z7244,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3795⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4180,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z973,Z5236,Z973,Z973⟩,⟨(R (R Z2025 u104 104) u111 111),Z6890,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3080,Z7434,Z3080,Z3080⟩⟩,⟨⟨Z380,(R Z4664 u42 42),Z380,Z380⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5650,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2224,(R Z6989 u116 116),Z2224,Z2224⟩,⟨Z3359,(R (R (R Z7670 u92 92) u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z580,Z4836,Z580,Z580⟩,⟨Z1414,Z5864,Z1414,Z1414⟩,⟨(R u102 Z2389 102),(R (R Z7155 u104 104) u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3639,(R (R Z7830 u104 104) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z727 15),Z5004,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1755 102),Z6675,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2668 u36 36),(R Z7276 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z738 15),Z5010,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1789 u36 36),(R Z6707 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z7283,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z177 100),Z4210,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z979,Z5255,Z979,Z979⟩,⟨Z2039,Z6896,Z2039,Z2039⟩,⟨Z3091,Z7440,Z3091,Z3091⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4678,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5659,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6998 u116 116),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3412,(R Z7678 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z587,Z4851,Z587,Z587⟩,⟨Z1453,Z5995,Z1453,Z1453⟩,⟨Z2397,Z7166,Z2397,Z2397⟩,⟨Z3647,(R Z7846 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3976,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z5053,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6735,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z7332 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4440,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z5298,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2113,Z6913,Z2113,Z2113⟩,⟨(R Z3200 u64 64),Z7481,(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z455,Z4736,Z455,Z455⟩,⟨(R u90 Z1264 90),Z5744,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2277 100),Z7032,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3467,(R Z7694 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R Z4886 u42 42),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1509 22),Z6203,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2515 49),(R Z7195 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4046,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5135,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1955 102),Z6791,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2926 49),(R Z7350 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4512,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u22 Z1081 22),Z5458,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2166,(R Z6943 u116 116),Z2166,Z2166⟩,⟨(R u63 Z3242 63),(R (R Z7615 u104 104) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4766,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1332 90),Z5828,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2326,Z7072,Z2326,Z2326⟩,⟨Z3553,Z7726,Z3553,Z3553⟩⟩,⟨⟨Z689,Z4910,Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6475 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),(R Z7233 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z950,Z5190,Z950,Z950⟩,⟨Z1977,(R Z6864 u104 104),Z1977,Z1977⟩,⟨(R u90 Z3004 90),Z7421,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4628,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1130 24),Z5600,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2187,(R Z6978 u92 92),Z2187,Z2187⟩,⟨Z3322,(R (R Z7649 u92 92) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z544 79),Z4802,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z5851 u42 42),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R u102 Z2376 102),Z7119,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3613,(R Z7766 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z713,(R Z4959 u42 42),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),Z7252,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u79 Z744 79),(R Z5036 u42 42),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1799 100),Z6716,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2733 113),(R Z7287 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z181,Z4244,Z181,Z181⟩,⟨(R u24 Z983 24),Z5263,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6900,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),Z7448,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5726,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2249,Z7004,Z2249,Z2249⟩,⟨Z3420,(R (R Z7682 u92 92) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z595,Z4855,Z595,Z595⟩,⟨Z1478,Z6023,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7173,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3665,(R Z7852 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z4000,Z35,Z35⟩,⟨(R u79 Z786 79),Z5058,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),Z6748,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R Z7338 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4456,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1064,Z5304,Z1064,Z1064⟩,⟨Z2121,(R Z6920 u92 92),Z2121,Z2121⟩,⟨(R u128 Z3215 128),(R Z7487 u116 116),(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨(R Z480 u26 26),Z4745,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1271 90),Z5751,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u100 Z2283 100),Z7038,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3495,Z7703,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z646 79),Z4890,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z6223 u116 116),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z7200,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5144,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1959 102),(R Z6819 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2946 113),(R Z7359 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4532,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1086 22),Z5463,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2170,Z6960,Z2170,Z2170⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7631 u116 116),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u90 Z502 90),Z4772,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5834,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7080,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3575,(R Z7731 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z693,Z4919,Z693,Z693⟩,⟨(R u24 Z1617 24),Z6525,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2543 49),(R Z7237 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4160,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z961,Z5214,Z961,Z961⟩,⟨Z1984,Z6876,Z1984,Z1984⟩,⟨(R u90 Z3011 90),(R Z7426 u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u24 Z363 24),Z4637,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5605,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2192,Z6982,Z2192,Z2192⟩,⟨Z3331,(R Z7658 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z555 79),Z4810,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1401,Z5855,Z1401,Z1401⟩,⟨Z2380,Z7124,Z2380,Z2380⟩,⟨Z3618,Z7789,Z3618,Z3618⟩⟩,⟨⟨Z718,Z4964,Z718,Z718⟩,⟨(R (R Z1735 u36 36) u38 38),Z6611,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2595 49),Z7263,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5042,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u100 Z1846 100),Z6721,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u22 Z2768 22),Z7292,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u100 Z185 100),Z4340,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z988 24),Z5267,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2083,(R Z6905 u92 92),Z2083,Z2083⟩,⟨(R u63 Z3138 63),(R Z7458 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1202 24),Z5731,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z7017 u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3437,(R (R Z7686 u92 92) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z609,(R Z4876 u42 42),Z609,Z609⟩,⟨(R (R Z1496 u95 95) u125 125),Z6083,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2477 u64 64),Z7183,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),Z5070,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1899 102),Z6762,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u24 Z2872 24),(R Z7342 u92 92),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z247,Z4472,Z247,Z247⟩,⟨(R Z1071 u86 86),Z5311,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2130,Z6930,Z2130,Z2130⟩,⟨Z3220,(R Z7573 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4750,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1287,(R Z5819 u42 42),Z1287,Z1287⟩,⟨Z2291,Z7049,Z2291,Z2291⟩,⟨Z3501,Z7710,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z657 79),Z4895,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1532 90),Z6305,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2530 113),Z7222,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z905 90),(R Z5165 u42 42),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1969 102),Z6829,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2965,(R Z7381 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z4542,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5496,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2175,Z6970,Z2175,Z2175⟩,⟨(R u128 (R u127 Z3297 127) 128),(R (R Z7636 u92 92) u104 104),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z507,Z4778,Z507,Z507⟩,⟨Z1341,(R Z5840 u42 42),Z1341,Z1341⟩,⟨Z2351,(R Z7104 u116 116),Z2351,Z2351⟩,⟨Z3582,(R Z7749 u104 104),Z3582,Z3582⟩⟩,⟨⟨Z703,Z4926,Z703,Z703⟩,⟨Z1659,Z6547,Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R Z7241 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4174,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,Z5219,Z969,Z969⟩,⟨Z2003,Z6884,Z2003,Z2003⟩,⟨(R u63 Z3025 63),(R Z7430 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4656 u42 42),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R Z5635 u42 42),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2214,Z6986,Z2214,Z2214⟩,⟨Z3353,(R (R Z7667 u92 92) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z565,(R Z4831 u42 42),Z565,Z565⟩,⟨Z1411,Z5860,Z1411,Z1411⟩,⟨(R u102 Z2385 102),(R Z7134 u116 116),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3633,(R (R Z7824 u104 104) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z722,Z4988,Z722,Z722⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6663 u116 116),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2636 113),(R Z7272 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3946 u42 42),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z5049,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6727,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u102 Z2793 102),Z7305,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z194,Z4356,Z194,Z194⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5294 u42 42),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2108 u42 42),Z6909,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3195,(R (R Z7471 u104 104) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4724,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1257 u26 26),(R Z5736 u42 42),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2272,Z7027,Z2272,Z2272⟩,⟨Z3458,(R Z7690 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z616 u92 92),Z4880,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u22 Z1502 22),Z6167,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2509 49),Z7191,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z5116,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1906 102),Z6782,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R (R (R Z2908 u88 88) u104 104) u116 116) u119 119),(R Z7346 u104 104),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u119 119),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R u102 Z277 102),Z4498,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z5443,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2135,Z6937,Z2135,Z2135⟩,⟨(R Z3228 u125 125),Z7586,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4761 u42 42),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1322 90),Z5824,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2303,Z7063,Z2303,Z2303⟩,⟨Z3545,Z7719,Z3545,Z3545⟩⟩,⟨⟨Z671,Z4902,Z671,Z671⟩,⟨(R u90 Z1539 90),(R Z6449 u92 92),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2535 113),(R Z7229 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4112,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z940,(R Z5176 u42 42),Z940,Z940⟩,⟨(R (R u102 Z1973 102) u104 104),Z6837,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7391,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z4552,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1095 22),Z5507,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2181,(R Z6974 u92 92),Z2181,Z2181⟩,⟨(R u128 Z3316 128),(R Z7641 u92 92),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R u15 Z519 15),Z4782,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,(R Z5847 u42 42),Z1366,Z1366⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7113 u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3589,Z7761,Z3589,Z3589⟩⟩,⟨⟨Z709,Z4934,Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6563,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z7245 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3797⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4182,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z974,Z5244,Z974,Z974⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z6891,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨Z3081,Z7435,Z3081,Z3081⟩⟩,⟨⟨Z390,(R Z4668 u42 42),Z390,Z390⟩,⟨(R u24 Z1190 24),Z5651,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2230,Z6990,Z2230,Z2230⟩,⟨Z3375,(R (R Z7671 u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z581,Z4838,Z581,Z581⟩,⟨(R Z1415 u26 26),Z5869,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u102 Z2391 102),(R Z7156 u104 104),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3641,(R (R Z7831 u104 104) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z729 15),(R Z5005 u42 42),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1765,(R Z6679 u116 116),Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R Z7277 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29325 ok29325)
