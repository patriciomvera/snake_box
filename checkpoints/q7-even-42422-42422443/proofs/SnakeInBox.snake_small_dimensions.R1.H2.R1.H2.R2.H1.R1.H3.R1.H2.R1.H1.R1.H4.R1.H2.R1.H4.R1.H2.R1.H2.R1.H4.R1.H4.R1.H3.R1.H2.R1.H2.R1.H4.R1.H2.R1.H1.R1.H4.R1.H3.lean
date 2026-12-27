import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s38763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 9002983966861419020308) (lf 57349)) (node (lf 1319063) (lf 981897981551394894) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 9298140893534214635566) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 122608163815484) (lf 1876069) (lf 1876069))) (node (node (lf 9740061023700435124228) (lf 3260753) (lf 8707854084876131860516) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 9150368766067990708240) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 9298239990318203011150) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 1004421478253002834) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907356971112272592904) (lf 107214866432035) (lf 1062942977796407338) (lf 82209907356971112272592904)) (node (lf 335889) (lf 9150449835259330035736) (lf 335889) (lf 335889)) (node (lf 65426781003847) (lf 882810539720867852) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 990866690986868744) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507017) (lf 864783498371137576) (lf 945864778902536262) (lf 119307280507017)) (node (lf 2039961) (lf 9298167905236374257692) (lf 2039961) (lf 2039961)) (node (lf 8389402717) (lf 891802892548751396) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 9002956940865608237068) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597575) (lf 3309861) (lf 7231889378995314442276) (lf 1597575)) (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 13893165191) (lf 8265123229802647207990) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 122608700686404) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3440987) (lf 8117414160427787976742) (lf 1138699)) (node (lf 129205167055019) (lf 8043708236831480463376) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 9298240000213807661152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 1098997064119607384) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403094675) (lf 927848735286345744) (lf 9002893916859104002108) (lf 10403094675)) (node (lf 16308986035) (lf 9150593950447406153752) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061472918) (lf 1004423672578670604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114393) (lf 6936714439023520940044) (lf 16712114393) (lf 16712114393))) (node (node (lf 10537361555) (lf 864786796906020910) (lf 9003002010946742485066) (lf 10537361555)) (node (lf 102816351084699) (lf 9150404808059149271080) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1062954526426628132) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 738671709728833556) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 7748479277853414228004) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 7084234350616960499728) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 50033081278475) (lf 7896134310629814681664) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642281) (lf 108858631249990) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887580933094851559428) (lf 3178857) (lf 8707836071577133973542) (lf 9887580933094851559428)) (node (lf 7315218445) (lf 6198808653873847435288) (lf 7315218445) (lf 7315218445)) (node (lf 120410953375891) (lf 1004410478170505224) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 6051162634893771505672) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876947) (lf 878304192119652376) (lf 9003002003250161090620) (lf 10268876947)) (node (lf 2007229) (lf 6862972507520915324956) (lf 2007229) (lf 2007229)) (node (lf 16711885015) (lf 882786897200971796) (lf 16711885015) (lf 16711885015)) (node (lf 16846315739) (lf 6936741460621285212172) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 878307492667850806) (lf 1098993765584797778) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 9150512894450206359592) (lf 8389107741) (lf 8389107741)) (node (lf 123709890961569) (lf 1004421475300212774) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969217) (lf 9002776801278559600660) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 7969903257133114802212) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 6715371526736136437776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463941) (lf 9150666030031676768320) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 111057654505546) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3539321) (lf 846770195413827626) (lf 9731956871)) (node (lf 131403384971431) (lf 9297915701458217795608) (lf 131403384971431) (lf 131403384971431)) (node (lf 5570600981) (lf 122604674154504) (lf 5570600981) (lf 5570600981)) (node (lf 16980582645) (lf 738665112659066888) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 990899676335702084) (lf 12282159251)) (node (lf 16577388711) (lf 8265006121918684200988) (lf 16577388711) (lf 16577388711)) (node (lf 104576584825608357357895706) (lf 1098959680724262932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 8707709956493916209164) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117288054694580748428) (lf 1080971125435793466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 9297996778346138517550) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1062954526829281322) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 7748524305053594992660) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548869) (lf 3375389) (lf 1098959680724336660) (lf 548869)) (node (lf 1269911) (lf 1080977171206242382) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 9150666020136072118318) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149))) (node (node (lf 92918464454791) (lf 3227987) (lf 9003074047650059616292) (lf 92918464454791)) (node (lf 2751766537) (lf 8855256889685120040976) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929465414) (lf 9298140915524447191126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 122609640210514) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 756694357259911184) (lf 846774591849726002) (lf 720655664502898824)) (node (lf 925713) (lf 8265069170114444247064) (lf 925713) (lf 925713)) (node (lf 103367511432038939215052822) (lf 891789698409218060) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 1062924286098735112) (lf 2039929) (lf 2039929))) (node (node (lf 119307280490633) (lf 981891932425502760) (lf 9002956972751445442630) (lf 119307280490633)) (node (lf 16711491737) (lf 6862972514117985091624) (lf 16711491737) (lf 16711491737)) (node (lf 12839492374438441861148) (lf 1004413778584485924) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056863) (lf 9002983962463372509196) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1335443) (lf 3227943) (lf 7748398213060121411620) (lf 1335443)) (node (lf 6509830161) (lf 1135026965952036954) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 9298239977124063477814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 1098986069003329604) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033517067) (lf 3375457) (lf 7748515307749944885286) (lf 5033517067)) (node (lf 1053937981793255562) (lf 8043744265628499492880) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192721) (lf 14966128703) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541484) (lf 1062970465587028060) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 1008913528579162128) (lf 909830485801779260) (lf 14161207443)) (node (lf 133603213598867) (lf 6420223628153316507676) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901719) (lf 1062926485121654796) (lf 8120901719) (lf 8120901719)) (node (lf 8389615731) (lf 738667310071709708) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 981880387217866798) (lf 990910671452045392) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 8855274917277769089064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 1099000915631702052) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 6936723450620822208532) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 8707709969688055742500) (lf 11074084997)) (node (lf 417827) (lf 8855121781696298680336) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 9150512907644345892928) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13282196226605860044840) (lf 1062972120894373958) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 86321394720901) (lf 3342697) (lf 1098969576328986662) (lf 86321394720901)) (node (lf 499725) (lf 8043483061248158040088) (lf 499725) (lf 499725)) (node (lf 981902380672499858) (lf 909832137216704520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 8707493781512778776584) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876933) (lf 963859940656201752) (lf 891820483728162884) (lf 10268876933)) (node (lf 12684927125) (lf 8855220867485170778140) (lf 12684927125) (lf 12684927125)) (node (lf 15101272217) (lf 909808494965243924) (lf 15101272217) (lf 15101272217)) (node (lf 9298289549712696230074) (lf 765688909446594572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736230924) (lf 1008913531129298998) (lf 9003002018643323879512) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 8265123222106065813544) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191840) (lf 1062972118746890278) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050849) (lf 7969840197942238478356) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 990882084149657636) (lf 10134560903)) (node (lf 127005338443943) (lf 7895963147455695224848) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906463885) (lf 8265105228598277226574) (lf 15906463885) (lf 15906463885)) (node (lf 8389533805) (lf 1098989367538040895) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706443) (lf 3375485) (lf 882798992432857130) (lf 13892706443)) (node (lf 1071961176664260774) (lf 7600842268271616311320) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241853461) (lf 1098953083654496264) (lf 6241853461) (lf 6241853461)) (node (lf 2023543) (lf 747672311913824264) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 878307490923020316) (lf 7969939303522319876164) (lf 14429905047)) (node (lf 1499289) (lf 7896134290838605381660) (lf 1499289) (lf 1499289)) (node (lf 9224371956933029675210) (lf 860280998322323492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 8117450174931155845132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615890572) (lf 963877535526600768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1004423675128807474) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 945837291111841812) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 747687703466000420) (lf 1106053)) (node (lf 1826967) (lf 981902379597906006) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 7600923349557583544374) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 945863680263340100) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454789) (lf 3408215) (lf 8707628905994274553894) (lf 92918464454789)) (node (lf 11342766245) (lf 7600923328666862616592) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 9150666042126304673878) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 1098993765584724050) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662154376) (lf 878301992559493136) (lf 7305793462074738245692) (lf 87970662154376)) (node (lf 11216124835161132302352) (lf 8265105198911463276568) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 135804250415303) (lf 1004413776973873164) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943320) (lf 7231790286609372577804) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14563942553) (lf 1080956280485314600) (lf 9003074066341757288518) (lf 14563942553)) (node (lf 67624059232307) (lf 8264925063722461151272) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980353243) (lf 1004418176631062564) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 6272631656766815633428) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 872488965) (lf 3326257) (lf 8707628904894762926116) (lf 872488965)) (node (lf 12953329821) (lf 1117015865977405536) (lf 12953329821) (lf 12953329821)) (node (lf 14564237449) (lf 9298023806540972556346) (lf 14564237449) (lf 14564237449)) (node (lf 16040911047) (lf 122608834707526) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3490145) (lf 9002893904764476096550) (lf 13624254603)) (node (lf 499755) (lf 8265123208911926280208) (lf 499755) (lf 499755)) (node (lf 1513271053890756624) (lf 1004379691844468744) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 17181843694) (lf 129755190755432) (lf 17181843694) (lf 17181843694))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 1062952873400860732) (lf 7748434236364146507923)) (node (lf 1466517) (lf 7600815248872875294748) (lf 1466517) (lf 1466517)) (node (lf 66526426882073) (lf 1098955282677751820) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332443) (lf 738667311682322444) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 1062970465587003472) (lf 14698373275)) (node (lf 35738222026781) (lf 7896071247040891846696) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 860290894061338662) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 747678908983590932) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 1466531) (lf 6420169578360718196752) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 8855401031261475225664) (lf 15772278987) (lf 15772278987)) (node (lf 8255266891) (lf 122609103142986) (lf 8255266891) (lf 8255266891))) (node (node (lf 702640716170477700) (lf 3441009) (lf 801734199140040746) (lf 702640716170477700)) (node (lf 7315365925) (lf 9297861658262689251352) (lf 7315365925) (lf 7315365925)) (node (lf 6241853523) (lf 122604673957896) (lf 6241853523) (lf 6241853523)) (node (lf 8389566579) (lf 7231790284410349322248) (lf 8389566579) (lf 8389566579))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 9002902928456405270596) (lf 3691192343)) (node (lf 1098981675118133396) (lf 8855256896282189807644) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1794139) (lf 972858889748545556) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 7231970430594467725324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 1135014320695902262) (lf 1098999263142936668) (lf 121506840682645)) (node (lf 16980123837) (lf 9298167911833444024360) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 1004406082405629994) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 7305793440084505690132) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 8117513238520078680100) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 9150341744470226436112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906611341) (lf 8265123242996786741326) (lf 15906611341) (lf 15906611341)) (node (lf 16980484331) (lf 122610042732624) (lf 16980484331) (lf 16980484331))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 972870983906623530) (lf 7600842263877932630150)) (node (lf 385065) (lf 9297942723055982067736) (lf 385065) (lf 385065)) (node (lf 7852499013) (lf 1004384090159480844) (lf 7852499013) (lf 7852499013)) (node (lf 8121147447) (lf 8707628889501600137224) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 1008913529384468508) (lf 8117540277710028996676) (lf 48929945329673)) (node (lf 16711688375) (lf 9150512887853136592924) (lf 16711688375) (lf 16711688375)) (node (lf 9224371956382669815962) (lf 846766894127480868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 7969885229540465754124) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778273) (lf 1008913531800387648) (lf 778273) (lf 778273)) (node (lf 141300197728417) (lf 8265069182209072152622) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892515) (lf 882810542942093372) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 1062930883168305172) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 8707610890496253411364) (lf 1597573)) (node (lf 1318945) (lf 1080981571400237142) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 9298023804341949300790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 990899676537126980) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268844169) (lf 3539287) (lf 7453331373773036159014) (lf 10268844169)) (node (lf 92919873962120) (lf 8855301925681393827856) (lf 92919873962120) (lf 92919873962120)) (node (lf 1071978770998051014) (lf 9298167939321234718810) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 118754235899992) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 7969876248729490063420) (lf 3422724115)) (node (lf 12550856883) (lf 8855419023669752184856) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 1004418175020449804) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710125199448) (lf 8707529812508821061644) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 3959660571) (lf 1135014319756378152) (lf 8117513259410799607882) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 6863008542915004121128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 1004423674189283364) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 738671708118220820) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 7231970443788607258660) (lf 1409392645)) (node (lf 15100813465) (lf 1135039060579942512) (lf 15100813465) (lf 15100813465)) (node (lf 14497136776) (lf 8265123232001670463546) (lf 14497136776) (lf 14497136776)) (node (lf 15503777959) (lf 1004421477447696454) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3195235) (lf 8707809049979369701414) (lf 13624500363)) (node (lf 2885984269) (lf 9150593946049359642640) (lf 2885984269) (lf 2885984269)) (node (lf 7718199315) (lf 1004392885984198664) (lf 7718199315) (lf 7718199315)) (node (lf 7852679219) (lf 134155384815720) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946361877) (lf 878294296514854936) (lf 972880880585080892) (lf 1946361877)) (node (lf 16443138213) (lf 8855193845887406506012) (lf 16443138213) (lf 16443138213)) (node (lf 66526963769369) (lf 1004393986301149204) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 6936723446222775697420) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 1135002774548742190) (lf 8117540285406610391122) (lf 33537050976269)) (node (lf 68723570860061) (lf 9150449844055423057960) (lf 68723570860061) (lf 68723570860061)) (node (lf 106389051217826615441096736) (lf 1004413778718703654) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034801) (lf 7231889370199221420052) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 9002893903664964468772) (lf 7231862348606289805445)) (node (lf 15369314469) (lf 8264843985735028801552) (lf 15369314469) (lf 15369314469)) (node (lf 129207314800843) (lf 9298140903429819285568) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 1004421477716131914) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723147) (lf 3375481) (lf 7453331375972059414570) (lf 5301723147)) (node (lf 3154468903) (lf 7895963151853741735960) (lf 3154468903) (lf 3154468903)) (node (lf 6241804357) (lf 990866691188293640) (lf 6241804357) (lf 6241804357)) (node (lf 139104933028083) (lf 6272631650169745866760) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 8117477227315245695044) (lf 5838921751)) (node (lf 11437512784544503480342) (lf 9297996768450533867548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 67626072694859) (lf 81370840555540) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 7748479264659274694668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572181645) (lf 963877535123947578) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 843843) (lf 1004411579963850794) (lf 843843) (lf 843843)) (node (lf 9482761497348356702400) (lf 7969876226739257507860) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 972867686445547556) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 7600842263873569800208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137682572) (lf 8855446074954330406990) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484325) (lf 129755190755408) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361882121) (lf 3408255) (lf 972870984980430890) (lf 44531361882121)) (node (lf 4362461201) (lf 7896071238244798824472) (lf 4362461201) (lf 4362461201)) (node (lf 12544308438262711205956) (lf 860278797688422412) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16712130775) (lf 846751503716155400) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573015638421454856) (lf 1135014318951071772) (lf 1062957271447568452) (lf 10330573015638421454856)) (node (lf 1581209) (lf 8265123215508996046876) (lf 1581209) (lf 1581209)) (node (lf 53332555816989) (lf 882810541331480612) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 990868890010124300) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188431) (lf 1116999922857476160) (lf 188431) (lf 188431)) (node (lf 581699) (lf 9150548926545760272430) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1004411581171810364) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 9002956945263654748180) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 990873288862040084) (lf 90117)) (node (lf 1319055) (lf 1008919577168183374) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 8855446057362144362542) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1062972120223285308) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740061028098481635332) (lf 3293521) (lf 9003001990056021557284) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 9297942718657935556624) (lf 2751782921) (lf 2751782921)) (node (lf 61028331806795) (lf 8265123247394833252438) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960495) (lf 990907373118521426) (lf 7449960495) (lf 7449960495))) (node (node (lf 79724190736521) (lf 878285499884830736) (lf 1098971775352242218) (lf 79724190736521)) (node (lf 925737) (lf 9298023787849274884120) (lf 925737) (lf 925737)) (node (lf 47834326425623) (lf 882782499154460684) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 74773770665992) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877015) (lf 878307491728326696) (lf 1098987168514834502) (lf 14563877015)) (node (lf 12953395353) (lf 9150666010240467468316) (lf 12953395353) (lf 12953395353)) (node (lf 6510321693) (lf 1004411579561197604) (lf 6510321693) (lf 6510321693)) (node (lf 9445872510601273245884) (lf 8117540246923703418892) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1204363) (lf 3326245) (lf 7305676355290286866468) (lf 1204363)) (node (lf 2214797329) (lf 1080983768276009050) (lf 2214797329) (lf 2214797329)) (node (lf 15503909063) (lf 8855419040162426601526) (lf 15503909063) (lf 15503909063)) (node (lf 1099008066820014244) (lf 1062957277017636932) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 2885787659) (lf 3490139) (lf 846767996390572070) (lf 2885787659)) (node (lf 129204361715851) (lf 8265069165716397735952) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192783) (lf 122605479125012) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194641) (lf 1099000919121363032) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013707411) (lf 963877532305375248) (lf 891816087292264508) (lf 12013707411)) (node (lf 16308920467) (lf 9298167903037351002136) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 105012756545548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018073) (lf 7231862344203410636812) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537361547) (lf 878307492130979886) (lf 972892974139195472) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 9297978760649094119464) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1062939679261450276) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 8707601874500905631764) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 7969840206738331500580) (lf 4630814725)) (node (lf 303139) (lf 7895891089861657165840) (lf 303139) (lf 303139)) (node (lf 58829174300683) (lf 8043708263219759530048) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196226605860044900) (lf 122608834904134) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 86321394720907) (lf 3211625) (lf 9002983976757023670310) (lf 86321394720907)) (node (lf 499749) (lf 6420169582758764707864) (lf 499749) (lf 499749)) (node (lf 133605092909203) (lf 891817738707189768) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 6272523563778688778248) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 864780748853870616) (lf 1062952873401057340) (lf 10537312403)) (node (lf 1351829) (lf 7084333436405832597532) (lf 1351829) (lf 1351829)) (node (lf 14564384921) (lf 1004410478975811604) (lf 14564384921) (lf 14564384921)) (node (lf 16846315707) (lf 7231889365801174908940) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 927848737836482614) (lf 9003074072938827055186) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 8265105207707556298792) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441441) (lf 1004423674323501094) (lf 141302345441441) (lf 141302345441441)) (node (lf 8657838145) (lf 7231970434992514236436) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 8117477209723059650596) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 6862945479326081286160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713357) (lf 9298239982621621616704) (lf 13624713357) (lf 13624713357)) (node (lf 15772246187) (lf 122609103339594) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3187075) (lf 8707709972986590625834) (lf 11745239183)) (node (lf 131403384971407) (lf 6715398552731947221016) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852417045) (lf 1062954524547579912) (lf 7852417045) (lf 7852417045)) (node (lf 16712114405) (lf 8707601867903835865096) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 864776894657355804) (lf 107759119499332) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 8855301932278463594524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1099000914557960212) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 9002857861673805905932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939732) (lf 1116999922454822970) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 7600923345159537033262) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1004410480989077554) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 9002902902068126203924) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 90119) (lf 3391773) (lf 6272640672762163413028) (lf 90119)) (node (lf 1269903) (lf 1080977173353726030) (lf 1269903) (lf 1269903)) (node (lf 1876165) (lf 9298239972726016966702) (lf 1876165) (lf 1876165)) (node (lf 7852630117) (lf 909834883244310596) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907719) (lf 3391829) (lf 6936741474914936373286) (lf 9731907719)) (node (lf 7046766629) (lf 7084387473004291375120) (lf 7046766629) (lf 7046766629)) (node (lf 100948774286038799349235726) (lf 8855446079352376918102) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194319) (lf 1062964968028889170) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724123619464) (lf 878294295977984016) (lf 8117414167024857743410) (lf 79724123619464)) (node (lf 4362412049) (lf 8855364980474223640600) (lf 4362412049) (lf 4362412049)) (node (lf 119311441748167) (lf 1004411577950584844) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 9003074032256896827400) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14563877013) (lf 1008898686447255592) (lf 9002983994349209714758) (lf 14563877013)) (node (lf 1116998272919339160) (lf 7084333443002902364200) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 15101305051) (lf 105014366961700) (lf 15101305051) (lf 15101305051)) (node (lf 1007735) (lf 1062926485121990668) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597587) (lf 3309863) (lf 7969759141945038684196) (lf 1597587)) (node (lf 6510092321) (lf 1080987066810892384) (lf 6510092321) (lf 6510092321)) (node (lf 14564253893) (lf 7600923351756606799930) (lf 14564253893) (lf 14564253893)) (node (lf 7047274567) (lf 1099000917779185732) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3408225) (lf 7969876236634862157862) (lf 9597722763)) (node (lf 1053944578863022218) (lf 8265105194513416765456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890756686) (lf 12818645087) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663541484) (lf 1062972122370768988) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013756563) (lf 1080943082922598416) (lf 8707773033276978577468) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 6715371533333206204444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401625) (lf 1062954524816015372) (lf 5973401625) (lf 5973401625)) (node (lf 8389615723) (lf 7748371178268217606156) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111123) (lf 981891932828155950) (lf 118754235842640) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9150422822457658785832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 860280998456541222) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 7231871355800711905300) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 9002857874867945439268) (lf 13221568645)) (node (lf 1351843) (lf 9150269686876188377104) (lf 1351843) (lf 1351843)) (node (lf 12175328519691862294538) (lf 9298086860234290741312) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196226605860028456) (lf 1098987168514752575) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9731940485) (lf 3195245) (lf 9003074048749571244070) (lf 9731940485)) (node (lf 892989) (lf 8264843990133075312664) (lf 892989) (lf 892989)) (node (lf 1089988771729391762) (lf 909801897895477256) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 9002641686692668473352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 963877532842246168) (lf 7748524331441874059332) (lf 10537312389)) (node (lf 16443220133) (lf 9150368772665060474908) (lf 16443220133) (lf 16443220133)) (node (lf 136904298930329) (lf 1004413777510744084) (lf 136904298930329) (lf 136904298930329)) (node (lf 2072701) (lf 8707628891700623392780) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 1080963977066709046) (lf 1062968266563846232) (lf 86322065875085)) (node (lf 16980091067) (lf 8855419032465845207080) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564941984) (lf 1098969576328912934) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 846758100785922068) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 90166933454884) (lf 11208302727)) (node (lf 100617059360903) (lf 8043537100045640073232) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 8855401038958056620110) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314408036) (lf 1098989367538212938) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222791) (lf 3391869) (lf 8707746001783609655338) (lf 11745222791)) (node (lf 1071961176664260750) (lf 8264925054926368129048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852466245) (lf 1099000913752653832) (lf 7852466245) (lf 7852466245)) (node (lf 8121147507) (lf 8707610875103090622472) (lf 8121147507) (lf 8121147507))) (node (node (lf 7896026202252887867526) (lf 927848736091652124) (lf 8117513256112264724548) (lf 7896026202252887867526)) (node (lf 2039991) (lf 8043708243428550230044) (lf 2039991) (lf 2039991)) (node (lf 8191345281055680184474) (lf 765702102982148132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 882782499758440460) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270363) (lf 981890282822516800) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 8855301942174068244526) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 122607492726834) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 972858889278717972) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 7969741127546529169444) (lf 1138821)) (node (lf 1564815) (lf 1008923975214694486) (lf 1564815) (lf 1564815)) (node (lf 56630687883271) (lf 8265006136212335362102) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564517) (lf 1004418178778546244) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731907717) (lf 3424599) (lf 9002776811174164250662) (lf 9731907717)) (node (lf 92919941079177) (lf 7896071233846752313360) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 9298239994716249522262) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1099000918718709842) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 837759150552727568) (lf 7453367414664683094076) (lf 1204243)) (node (lf 1466419) (lf 8855401009271242670104) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 105012756348940) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259515480) (lf 666609716033650700) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14563877001) (lf 1080956277062393896) (lf 945866977925791818) (lf 14563877001)) (node (lf 67624059232299) (lf 8855220874082240544808) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853149) (lf 972867685841567780) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 6936714443421567451156) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 9002776810074652622884) (lf 1409359877)) (node (lf 15100813469) (lf 1135030262339436640) (lf 15100813469) (lf 15100813469)) (node (lf 14497136836) (lf 8265069188806141919290) (lf 14497136836) (lf 14497136836)) (node (lf 16040911015) (lf 945864779774967878) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3514795) (lf 972868784883367974) (lf 11476787339)) (node (lf 352269) (lf 8855419019271705673744) (lf 352269) (lf 352269)) (node (lf 1728595) (lf 860268901815189512) (lf 1728595) (lf 1728595)) (node (lf 17181843692) (lf 129749620686943) (lf 17181843692) (lf 17181843692))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 1098981670956695612) (lf 1220629)) (node (lf 2007219) (lf 7895963154052764991516) (lf 2007219) (lf 2007219)) (node (lf 8120967257) (lf 1099000914021089292) (lf 8120967257) (lf 8120967257)) (node (lf 8255266907) (lf 8707601870102859120652) (lf 8255266907) (lf 8255266907))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 1098999263142838352) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 8043645199630836695080) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1004406082137194534) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 8707610881700160389140) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8117450188125295378468) (lf 11074183301)) (node (lf 1351717) (lf 7084252365015470014480) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 9298122889031309770816) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 945866978798223434) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3457393) (lf 9002812842170206535722) (lf 1171471)) (node (lf 7315169293) (lf 6420223625954293252120) (lf 7315169293) (lf 7315169293)) (node (lf 5973368901) (lf 1004418174752014344) (lf 5973368901) (lf 5973368901)) (node (lf 8389599349) (lf 7748299118475156291592) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 909834882237677636) (lf 5838675991)) (node (lf 1499191) (lf 7084387479601361141788) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 1004421474092253204) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 7305757406889440149516) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 864793393975787578) (lf 1099008059235991656) (lf 103914654638221)) (node (lf 139101174472861) (lf 9150666016837537234984) (lf 139101174472861) (lf 139101174472861)) (node (lf 827459) (lf 882810541734133802) (lf 827459) (lf 827459)) (node (lf 17248952545) (lf 7453367392674450538516) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 8707809048879858073636) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 9297915697060171284496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129757137682628) (lf 8855419053356566134862) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104396091621) (lf 122610311200848) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187857) (lf 3539325) (lf 1062942977796210730) (lf 1187857)) (node (lf 532527) (lf 7084369463003828371480) (lf 532527) (lf 532527)) (node (lf 6241689621) (lf 860277698176778252) (lf 6241689621) (lf 6241689621)) (node (lf 7986667575) (lf 9002776794681489833992) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054144109948558278664) (lf 1080953531236483100) (lf 972885278631592004) (lf 84628054144109948558278664)) (node (lf 12282306713) (lf 8043744272225569259548) (lf 12282306713) (lf 12282306713)) (node (lf 1810525) (lf 860290893927120932) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 7748542315054057996300) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221207) (lf 1080969474624847936) (lf 221207) (lf 221207)) (node (lf 1153027620231151776) (lf 8855364992568851546158) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 882808887433527356) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1098959680724140052) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 9002758795676143108132) (lf 1138823)) (node (lf 2214830105) (lf 1117010368419266646) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 8265069186607118663734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 1004423676336767044) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342585993) (lf 3277145) (lf 846767994779959334) (lf 11342585993)) (node (lf 1400875) (lf 9150449830861283524624) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 9298239996915272777818) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 122610042863704) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 864770297789153296) (lf 8117450201319434911804) (lf 5570207763)) (node (lf 12282388627) (lf 9150566928849641881624) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 972854491702034444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 9002677717688710758412) (lf 16712130777) (lf 16712130777))) (node (node (lf 6107144219) (lf 819750800632234030) (lf 9002956974950468698186) (lf 6107144219)) (node (lf 103916399648939) (lf 7084369471799921393704) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 105014367158308) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 7748371182666264117268) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 7305757420083579682852) (lf 2483134469)) (node (lf 12953329809) (lf 1135043458626453624) (lf 12953329809) (lf 12953329809)) (node (lf 14497120392) (lf 8855419042361449857082) (lf 14497120392) (lf 14497120392)) (node (lf 1108016365720617126) (lf 990900776048754758) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 9002956955159259398182) (lf 7453250302387237781643)) (node (lf 7315218469) (lf 9298167898639304491024) (lf 7315218469) (lf 7315218469)) (node (lf 63228026183699) (lf 1004393985495842824) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 1099008059235991647) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677893637) (lf 783715955561054232) (lf 8707836083671761879100) (lf 1677893637)) (node (lf 16443138197) (lf 9150341751067296202780) (lf 16443138197) (lf 16443138197)) (node (lf 12691900407449987498008) (lf 1004396185324437524) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980599019) (lf 7969741114352389636108) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 1135014320159031342) (lf 9002984000946279481426) (lf 51129237020685)) (node (lf 4362575901) (lf 9298023796645367906344) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095537184) (lf 122606687223846) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 7969759133148945661972) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3293509) (lf 8117459195324550135844) (lf 1105927)) (node (lf 1026913085091496068) (lf 8855139796094808195088) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314768011) (lf 8855446067257749012544) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 990902975072010314) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723143) (lf 3424633) (lf 846770193803214890) (lf 5301723143)) (node (lf 3154436111) (lf 8264898033328603856920) (lf 3154436111) (lf 3154436111)) (node (lf 7852499027) (lf 1004423672310235144) (lf 7852499027) (lf 7852499027)) (node (lf 16712114419) (lf 6936714436824497684488) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893331) (lf 878297595318222876) (lf 9002920942854914785348) (lf 10268893331)) (node (lf 12282388647) (lf 7600923335263932383260) (lf 12282388647) (lf 12282388647)) (node (lf 50033349713947) (lf 122605479460884) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 7969840193544191967244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730837) (lf 981891933633462330) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 8264961095818015064110) (lf 516155) (lf 516155)) (node (lf 843811) (lf 1004413778987139114) (lf 843811) (lf 843811)) (node (lf 3162371) (lf 8117450179329202356244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3178833) (lf 8707836070477622345764) (lf 1122313)) (node (lf 1384489) (lf 7895990169053459496976) (lf 1384489) (lf 1384489)) (node (lf 1062970471896088716) (lf 9150593980134220103758) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135039063399416036) (lf 129757338239056) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5435957261) (lf 3441023) (lf 8707836073776157229098) (lf 5435957261)) (node (lf 7583834159) (lf 8043645190834743672856) (lf 7583834159) (lf 7583834159)) (node (lf 12544308438262711205908) (lf 1004393985764278284) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16712130743) (lf 8707709954294892953608) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421438472) (lf 783718705078321192) (lf 1098986069003403332) (lf 10330573015638421438472)) (node (lf 2040001) (lf 8855419025868775440412) (lf 2040001) (lf 2040001)) (node (lf 8389369947) (lf 882795693293994020) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 76972793921548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778263) (lf 1135012670153392192) (lf 778263) (lf 778263)) (node (lf 614467) (lf 8265123225404600696878) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 103360469008444) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 8117540251321749930004) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 9003001981259928535060) (lf 155653)) (node (lf 1564833) (lf 1008919579315667022) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 9150593962542034059310) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1099000917242314812) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740061028098951421958) (lf 3342673) (lf 1062939679261524004) (lf 9740061028098951421958)) (node (lf 7046766631) (lf 7084369458605781860368) (lf 7046766631) (lf 7046766631)) (node (lf 61028331806791) (lf 8855419057754612645974) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 1004423677276291154) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 734172510832263184) (lf 9003074050948594499626) (lf 88520417976457)) (node (lf 532497) (lf 7896134288639582126104) (lf 532497) (lf 532497)) (node (lf 103366625961301253300994070) (lf 1004410478438940684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 1062924286098538504) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954912905) (lf 927848736896958504) (lf 7969939304621831503942) (lf 88520954912905)) (node (lf 16711688361) (lf 9298239962830412316700) (lf 16711688361) (lf 16711688361)) (node (lf 68725987057693) (lf 909832139095752740) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 972854492306014220) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335435) (lf 3162407) (lf 7453250307880231714852) (lf 1335435)) (node (lf 4362346521) (lf 1080983770423492698) (lf 4362346521) (lf 4362346521)) (node (lf 14430036103) (lf 8855446061760190873654) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 1062957271447494724) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3277149) (lf 8707709970787567370278) (lf 5033271307)) (node (lf 837765199679471754) (lf 8855364976076177129488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412305) (lf 105013293342740) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584161873) (lf 120953259155548) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 981891930814890000) (lf 8707755018878469062716) (lf 14161191059)) (node (lf 102816619585683) (lf 9150666008041444212760) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 76972794044428) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284696) (lf 7305649320498383061004) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550643867) (lf 927848737299611694) (lf 990907372917112912) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 7084387486198430908456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 1062972118612672548) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 9002749779680795328532) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 8117414159328276348964) (lf 9463472261)) (node (lf 319523) (lf 8043465042451602014224) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 8265069192104676802624) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282160193960349040680) (lf 1062958376529264710) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731940491) (lf 3228009) (lf 8707854085975643488294) (lf 9731940491)) (node (lf 303117) (lf 7084252369413516525592) (lf 303117) (lf 303117)) (node (lf 133605361344659) (lf 891787499385962504) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 6936606350433440595976) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 878307490654584856) (lf 1098981670956892220) (lf 86321931657349)) (node (lf 2007205) (lf 8043564128240474112028) (lf 2007205) (lf 2007205)) (node (lf 136903762043033) (lf 891794096455729172) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846250203) (lf 765688907835981836) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 990910672257384536) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 8855401018067335692328) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564942040) (lf 122606687420454) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050873) (lf 846758099175309332) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 8707773020082839044132) (lf 4765048839)) (node (lf 100617059377319) (lf 7084306408210998558736) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611403) (lf 9298276011418640646208) (lf 15906611403) (lf 15906611403)) (node (lf 1941613) (lf 1062960575552520266) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3219847) (lf 9002857878166480322602) (lf 13892722831)) (node (lf 131403384938639) (lf 6862972505321892069400) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241853509) (lf 1062924286098661384) (lf 6241853509) (lf 6241853509)) (node (lf 16980549861) (lf 9002749773083725561864) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 864780749122306076) (lf 1062957271447371844) (lf 12282159239)) (node (lf 1581239) (lf 9150449837458353291292) (lf 1581239) (lf 1581239)) (node (lf 121510733439131) (lf 860278799299035172) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180221) (lf 882782498147827724) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615939724) (lf 1135014320964337722) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 7896071250339426730030) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1004411580500721714) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 7748542319452104507412) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 6936723459416915230756) (lf 155655)) (node (lf 1826971) (lf 1117005970372755534) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 9298276001523035996206) (lf 1613957) (lf 1613957)) (node (lf 7315693637) (lf 1004413780731969604) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342520455) (lf 3424597) (lf 7231889380094826070054) (lf 11342520455)) (node (lf 57727112224777) (lf 8264979093723850162192) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 9150593984532266614870) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 1062972121699680338) (lf 16175194287) (lf 16175194287))) (node (node (lf 87970662170764) (lf 783715955024183312) (lf 945853783786258482) (lf 87970662170764)) (node (lf 7583637521) (lf 9298086838244058185752) (lf 7583637521) (lf 7583637521)) (node (lf 135804250415315) (lf 909832137485139980) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621122665) (lf 6051198665889813790732) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805780617) (lf 1008913530189774888) (lf 8707854103567829532742) (lf 10805780617)) (node (lf 1531963) (lf 7600842277067709333544) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 122606553006116) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 9003074034455920082956) (lf 1007711) (lf 1007711)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 8117333094534983532580) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 1080987068958376032) (lf 10805813401) (lf 10805813401)) (node (lf 13356277897) (lf 8265006138411358617658) (lf 13356277897) (lf 13356277897)) (node (lf 7047274535) (lf 909835982755938374) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3440993) (lf 882796793409601574) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8855401004873196158992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 860264503768612872) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175186156) (lf 1098999263142862940) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161240211) (lf 1080953530431176720) (lf 972880879511273532) (lf 14161240211)) (node (lf 1548467) (lf 6862945485923151052828) (lf 1548467) (lf 1548467)) (node (lf 66526963769431) (lf 1062926485121916940) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 7969732107153134878732) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 1008901984982138926) (lf 1062968266563715152) (lf 12550627467)) (node (lf 1548349) (lf 9297996775047603634216) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1004396186532397094) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 7748380189865518874644) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 882795692287361060) (lf 10000375941)) (node (lf 1368227) (lf 9297843639466133225488) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 8043744292016778559552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1098987168514957382) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3244397) (lf 7231925411090868355114) (lf 10537279629)) (node (lf 892941) (lf 8855139800492854706200) (lf 892941) (lf 892941)) (node (lf 1089990970752647314) (lf 1004413776705437704) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 6051198663690790535176) (lf 2007157) (lf 2007157))) (node (node (lf 702645114753925252) (lf 981891931351760920) (lf 7969885260326791331908) (lf 702645114753925252)) (node (lf 16443220117) (lf 9297942725255005323292) (lf 16443220117) (lf 16443220117)) (node (lf 16711884953) (lf 122605479264276) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084829) (lf 9002776796880513089548) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914386186381) (lf 1080971125167358006) (lf 1098997064119681112) (lf 103914386186381)) (node (lf 139100906021021) (lf 8855446054063609479208) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564909216) (lf 1099000915765919782) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018097) (lf 8707709960891962720276) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 1062939679261327396) (lf 13355786375)) (node (lf 127005875364007) (lf 8264898028930557345808) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 9150548944137946316878) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 1099000918181838922) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706439) (lf 3416479) (lf 9002893906963499352106) (lf 13892706439)) (node (lf 1071961176664227982) (lf 8855220865286147522584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973254165) (lf 860268902083624972) (lf 5973254165) (lf 5973254165)) (node (lf 8121147495) (lf 6936741458422261956616) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 963877533110681628) (lf 945863680867319876) (lf 1253401)) (node (lf 12953510057) (lf 8265069172313467502620) (lf 12953510057) (lf 12953510057)) (node (lf 9224371956933029675162) (lf 1004396186398179364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 8707745985290935238668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270359) (lf 981891934036115520) (lf 270359) (lf 270359)) (node (lf 12953559201) (lf 9150449847353957941294) (lf 12953559201) (lf 12953559201)) (node (lf 1990887) (lf 1098976173398679602) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 990873288056635412) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 8117315080136474017828) (lf 1204357)) (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 8855301946572114755638) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6778560549) (lf 972885278027612228) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778629) (lf 3473751) (lf 7231970444888118886438) (lf 10268778629)) (node (lf 11342766217) (lf 8043645186436697161744) (lf 11342766217) (lf 11342766217)) (node (lf 131405532717199) (lf 8855446081551400173658) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 990910671653404760) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 878304191582781456) (lf 882808886426894396) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 9150548914451132366872) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415255) (lf 122604942393356) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164312) (lf 7969660049559096819724) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969714099905612644488) (lf 1080971124227833896) (lf 1098989367538090058) (lf 7969714099905612644488)) (node (lf 67623924949019) (lf 9150368779262130241576) (lf 67623924949019) (lf 67623924949019)) (node (lf 139103053766813) (lf 1004421475165995044) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 7231862348601457147924) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 6936777502612443775012) (lf 2483101701)) (node (lf 10805780625) (lf 1135030264486920288) (lf 10805780625) (lf 10805780625)) (node (lf 118760544960648) (lf 8043744288718243676218) (lf 118760544960648) (lf 118760544960648)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3539297) (lf 91266445082662) (lf 13624270987)) (node (lf 892971) (lf 9298140877041540218896) (lf 892971) (lf 892971)) (node (lf 6107619411) (lf 1004384089891045384) (lf 6107619411) (lf 6107619411)) (node (lf 1990771) (lf 129757338239080) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 1135014318145765392) (lf 8707809062073997606972) (lf 15944596496403)) (node (lf 12685041829) (lf 8043537106642709839900) (lf 12685041829) (lf 12685041829)) (node (lf 6510288921) (lf 738671709124853780) (lf 6510288921) (lf 6510288921)) (node (lf 8255135803) (lf 9002749775282748817420) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 134148204068944) (lf 1286173)) (node (lf 4094124061) (lf 8265006128515753967656) (lf 4094124061) (lf 4094124061)) (node (lf 53332555800657) (lf 1004410480183771174) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067553) (lf 9002758786880050085908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 882795693897973796) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 7600761199080276983824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772377291) (lf 8265123235300205346880) (lf 15772377291) (lf 15772377291)) (node (lf 16040960235) (lf 1004418179181199434) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 3482023) (lf 7231970447087142141994) (lf 3154255887)) (node (lf 7315365901) (lf 6862945483724127797272) (lf 7315365901) (lf 7315365901)) (node (lf 7852466259) (lf 972852292678778888) (lf 7852466259) (lf 7852466259)) (node (lf 8121131109) (lf 9002677715489687502856) (lf 8121131109) (lf 8121131109))) (node (node (lf 3691175955) (lf 1135014318682636312) (lf 7748542345840383574084) (lf 3691175955)) (node (lf 65424633258023) (lf 8264979100320919928860) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 990873288258060308) (lf 67626206978123) (lf 67626206978123)) (node (lf 68726792364093) (lf 7453331359479384997900) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719763613) (lf 878307492936286266) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091037) (lf 9298239969427482083368) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 882798991828877354) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 882786896194338836) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 9002956954059747770404) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 6715398548333900709904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120959836651660) (lf 9150566958536455831630) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177957) (lf 12818645072) (lf 16175177957) (lf 16175177957))) (node (node (lf 44531361898505) (lf 3359103) (lf 8117513241818613563434) (lf 44531361898505)) (node (lf 385041) (lf 7084387477402337886232) (lf 385041) (lf 385041)) (node (lf 7852498965) (lf 738667311078342668) (lf 7852498965) (lf 7852498965)) (node (lf 16712130803) (lf 7231970428395444469768) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573015638421454868) (lf 1080971123422527516) (lf 9002983993249698086980) (lf 10330573015638421454868)) (node (lf 16711606441) (lf 8265105201110486532124) (lf 16711606441) (lf 16711606441)) (node (lf 6510321755) (lf 846766896274964516) (lf 6510321755) (lf 6510321755)) (node (lf 139104664395965) (lf 7969903243938975268876) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221199) (lf 1080971125838446656) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 8265105211006091182126) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004410481660166204) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 7969939277134040809492) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 6567806592340562624548) (lf 1204359)) (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 8043744286519220420662) (lf 14430101703) (lf 14430101703)) (node (lf 16443547845) (lf 107764958167108) (lf 16443547845) (lf 16443547845))) (node (node (lf 11342651529) (lf 3359067) (lf 7748479278952925855782) (lf 11342651529)) (node (lf 3959808043) (lf 9298023783451228373008) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998050958) (lf 9298276025712291807322) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211049) (lf 1062968266563772504) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570453523) (lf 878307490117713936) (lf 882808888037507132) (lf 5570453523)) (node (lf 16308953267) (lf 9298140881439586730008) (lf 16308953267) (lf 16308953267)) (node (lf 8191327264458147414166) (lf 1004421473555382284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 6125057699778824273932) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107127827) (lf 878301994572759086) (lf 9002983996548232970314) (lf 6107127827)) (node (lf 103916399583387) (lf 8264961092519480180776) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 90166933577764) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 7969732111551181389844) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 7453331372673524531236) (lf 4630618117)) (node (lf 15100813457) (lf 6198790635077291409424) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 1004423676470984774) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3309923) (lf 8117540261217354580006) (lf 1155085)) (node (lf 4093992973) (lf 9150666003643397701648) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020456222074355730) (lf 882810539452432392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 1099008066416705644) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182728842672787832836) (lf 878297595049787416) (lf 9002983988851651575868) (lf 10182728842672787832836)) (node (lf 1548453) (lf 9297915703657241051164) (lf 1548453) (lf 1548453)) (node (lf 15101272279) (lf 1004400583371014164) (lf 15101272279) (lf 15101272279)) (node (lf 16980599003) (lf 747674510937079820) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 878304194132918326) (lf 990907373722501202) (lf 51131384569877)) (node (lf 8389140541) (lf 8265069178910537269288) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095471648) (lf 1004418176765280294) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 765693307493105684) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 8707755005684329529380) (lf 1006706695)) (node (lf 1368103) (lf 9297861653864642740240) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9150593972437638709312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1004423676739420234) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3449251) (lf 7969840210036866383914) (lf 5301985295)) (node (lf 61026049810471) (lf 8855193843688383250456) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241804309) (lf 105012488110088) (lf 6241804309) (lf 6241804309)) (node (lf 16980549875) (lf 7231862342004387381256) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893319) (lf 878301993364799516) (lf 945863679390908484) (lf 10268893319)) (node (lf 12282388631) (lf 7896071240443822080028) (lf 12282388631) (lf 12282388631)) (node (lf 67626072629275) (lf 1062930883168428052) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672121417788) (lf 8117414146134136815628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730829) (lf 1008913531397734458) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 7084387489496965791790) (lf 516151) (lf 516151)) (node (lf 942187) (lf 972870984376451114) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 882786897804951572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 3211601) (lf 9002983975657512042532) (lf 22541666230281)) (node (lf 2751782949) (lf 8264925050528321617936) (lf 2751782949) (lf 2751782949)) (node (lf 129757137633420) (lf 9298167932724164952142) (lf 129757137633420) (lf 129757137633420)) (node (lf 1957999) (lf 134155384815696) (lf 1957999) (lf 1957999))) (node (node (lf 44532435656713) (lf 3506559) (lf 8707854088174666743850) (lf 44532435656713)) (node (lf 7583686673) (lf 8265006119719660945432) (lf 7583686673) (lf 7583686673)) (node (lf 1761367) (lf 860280996711710732) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 7748515291257270468616) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 878297596123529256) (lf 7748542346939895201862) (lf 84122774184073)) (node (lf 1384601) (lf 9298140883638609985564) (lf 1384601) (lf 1384601)) (node (lf 6241869853) (lf 1004410480049553444) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 1062926485121794060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614215221262) (lf 1135014321366990912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 8855419035764380090414) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 122608163618876) (lf 1597603) (lf 1597603)) (node (lf 3178773) (lf 972858890352525332) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 1062930883168501780) (lf 286725)) (node (lf 1826977) (lf 1080977167783411747) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 891820484734795844) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740061028098951421956) (lf 3162451) (lf 1098968476817358884) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 8264961079325340647440) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556295) (lf 9150566962934502342742) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 115455701016658) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 878287698908119056) (lf 7231970451485188653106) (lf 720655664502898824)) (node (lf 925761) (lf 8043708241229526974488) (lf 925761) (lf 925761)) (node (lf 103367511432038939215151126) (lf 891817738975625228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 9002956938666584981512) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268876937) (lf 963877533915988008) (lf 8117513257211776352326) (lf 10268876937)) (node (lf 16711688345) (lf 6715398561528040243240) (lf 16711688345) (lf 16711688345)) (node (lf 8389369885) (lf 909817291058266148) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 8707836057283482812428) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597579) (lf 3211559) (lf 765702101975515172) (lf 1597579)) (node (lf 6509830169) (lf 1117012567442522202) (lf 6509830169) (lf 6509830169)) (node (lf 15503777927) (lf 9150666024534118629430) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 1062972120760156228) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033385995) (lf 3318163) (lf 9002857875967457067046) (lf 5033385995)) (node (lf 1053944579064422562) (lf 9150512881256066826256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 120959097626716) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 122610311299164) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 1008895936393117712) (lf 9002902924058358759484) (lf 12013723795)) (node (lf 133603213631667) (lf 9298275989428408090648) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288983) (lf 122604942589964) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 7453223273088327909388) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 1098993765584617552) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 8264979106917989695528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 1098968476817285156) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 6272640663966070390804) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 846766896878944292) (lf 10000343173)) (node (lf 352291) (lf 8264825971336519286800) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 8855365002464456196160) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196222757368004648) (lf 1062958370959122502) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10537246859) (lf 3309929) (lf 1062940778773151782) (lf 10537246859)) (node (lf 892965) (lf 7600761203478323494936) (lf 892965) (lf 892965)) (node (lf 1089990970954113218) (lf 1004411577682149384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 8117197971152999383048) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537345173) (lf 927848735823216664) (lf 9003074060844199149628) (lf 10537345173)) (node (lf 2007189) (lf 8264925057125391384604) (lf 2007189) (lf 2007189)) (node (lf 16711950553) (lf 1004411578487455764) (lf 16711950553) (lf 16711950553)) (node (lf 16846119099) (lf 7969759128750899150860) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663780156267462668) (lf 981891933365026870) (lf 8707854113463434182744) (lf 85837127663780156267462668)) (node (lf 139101174472891) (lf 9150548923247225389096) (lf 139101174472891) (lf 139101174472891)) (node (lf 1013431976714764448) (lf 1062954526560845862) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050865) (lf 7748479269057321205780) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 972867685371740196) (lf 9597689991)) (node (lf 96218610196615) (lf 7600815242275805528080) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722061) (lf 8043744299713359953998) (lf 14832722061) (lf 14832722061)) (node (lf 8389501035) (lf 1062960569982378058) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222795) (lf 3244411) (lf 7748515309948968140842) (lf 11745222795)) (node (lf 855780147877691534) (lf 7084333434206809341976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852499033) (lf 1062972116733624328) (lf 7852499033) (lf 7852499033)) (node (lf 1135043461982863588) (lf 6936723444023752441864) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 864776894858919964) (lf 1098986069003206724) (lf 14429642887)) (node (lf 1499305) (lf 9298023790048298139676) (lf 1499305) (lf 1499305)) (node (lf 138003542139083) (lf 1004393987374891044) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 7969876222341210996748) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414155484147122316) (lf 927848738507571264) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 8043645202929371578414) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1004418177570586674) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 7231871364596804927524) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 1135020368882270286) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 122608700489796) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 3359063) (lf 7969759143044550311974) (lf 84122371432581)) (node (lf 7046766601) (lf 8855274904083629555728) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929432590) (lf 9298167937122211463254) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 1098993765584617535) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170760) (lf 878297594512916496) (lf 9003001997752602951730) (lf 87970662170760)) (node (lf 7583834129) (lf 8043744270026546003992) (lf 7583834129) (lf 7583834129)) (node (lf 119311441748119) (lf 909804096918732812) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 6936642381429482881036) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 119307817394313) (lf 1080956277062172707) (lf 9003002008747719229510) (lf 119307817394313)) (node (lf 33539064487979) (lf 7895990182247599030312) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 945846088077295652) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 6125057704176870785044) (lf 974943) (lf 974943)))) (node (node (node (lf 1089541) (lf 3244337) (lf 765702103586127908) (lf 1089541)) (node (lf 10805813393) (lf 1117015863829921888) (lf 10805813393) (lf 10805813393)) (node (lf 14564253833) (lf 8855301948771138011194) (lf 14564253833) (lf 14564253833)) (node (lf 6912794663) (lf 1004413780866187334) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3473761) (lf 8707745999584586399782) (lf 11476770955)) (node (lf 352293) (lf 9150548910053085855760) (lf 352293) (lf 352293)) (node (lf 1513271052884099088) (lf 630578720997998600) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541484) (lf 1099000919389798492) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 1080943082922860560) (lf 103361072988220) (lf 14161436819)) (node (lf 1466533) (lf 7084306414808068325404) (lf 1466533) (lf 1466533)) (node (lf 53332287348761) (lf 1062972117002059788) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 8117306059743079727116) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 1008913530592428078) (lf 1098997064119550032) (lf 14698111115)) (node (lf 4362575931) (lf 7600923341861002149928) (lf 4362575931) (lf 4362575931)) (node (lf 1827031) (lf 1004400584578973734) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 7969741118750436147220) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 7748515306650433257508) (lf 11074117765)) (node (lf 1400995) (lf 6198808649475800924176) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 8265105220901695832128) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 1099000917913403462) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246853) (lf 3285391) (lf 7748434245155675324458) (lf 10537246853)) (node (lf 4093943821) (lf 9150287705672744402968) (lf 4093943821) (lf 4093943821)) (node (lf 8929206034056095482002) (lf 105012487913480) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131123) (lf 6272559592575707807752) (lf 8121131123) (lf 8121131123))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 8117459212916736180292) (lf 1237015)) (node (lf 16443023509) (lf 7084369465202851627036) (lf 16443023509) (lf 16443023509)) (node (lf 1117015867454570648) (lf 1004418175557320724) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 68727329366109) (lf 8707664920497642422284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521223348365) (lf 1116999922186387510) (lf 9003074076237361938520) (lf 88521223348365)) (node (lf 12953559197) (lf 9150593959243499175976) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1004400584847409194) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 9002857866071852417044) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 7969939285930133831716) (lf 11208351879)) (node (lf 127005338427527) (lf 8855193839290336739344) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906414733) (lf 9298122896727891165262) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 122609640030288) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892968591) (lf 3441021) (lf 909820590197129258) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 9150368770466037219352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852466197) (lf 666609717040283660) (lf 7852466197) (lf 7852466197)) (node (lf 8121147479) (lf 7231889363602151653384) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 981891931620196380) (lf 9002956971651933814852) (lf 48929945346057)) (node (lf 12953510041) (lf 8855364982673246896156) (lf 12953510041) (lf 12953510041)) (node (lf 9224371956933029609626) (lf 1004400584444756004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 9002893890470824935436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 516129) (lf 1008911880586788928) (lf 516129) (lf 516129)) (node (lf 17248559293) (lf 9298023799943902789678) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 1099000916571226162) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 81370840432660) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 747687705076613156) (lf 1335429)) (node (lf 8191210140627507527822) (lf 1080981569252753494) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 9150449851752004452406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 1004421477313478724) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342520453) (lf 3490135) (lf 7305757421183091310630) (lf 11342520453)) (node (lf 11342749833) (lf 8265006115321614434320) (lf 11342749833) (lf 11342749833)) (node (lf 131405532684431) (lf 9150593986731289870426) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 1004423677678944344) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 864770297587589136) (lf 7748515319844572790844) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 8265123213309972791320) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 945832893937762316) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417176) (lf 666609717644263436) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1269787) (lf 1116999921246863400) (lf 7969939306820854759498) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 9297942731852075089960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 990882084351082532) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 7305649324896429572116) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 7969795170742057713700) (lf 4630585349)) (node (lf 12953329817) (lf 1117024662070427760) (lf 12953329817) (lf 12953329817)) (node (lf 13289160840) (lf 8265105217603160948794) (lf 13289160840) (lf 13289160840)) (node (lf 16577781927) (lf 972886377539240006) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3162467) (lf 1062940778772955174) (lf 11476885643)) (node (lf 4093992997) (lf 8855446040869469945872) (lf 4093992997) (lf 4093992997)) (node (lf 7718264915) (lf 860277697908342792) (lf 7718264915) (lf 7718264915)) (node (lf 7852679251) (lf 134148204068959) (lf 7852679251) (lf 7852679251))) (node (node (lf 1677893651) (lf 878287699444989976) (lf 9002956967253887303740) (lf 1677893651)) (node (lf 12013838485) (lf 8264898035527627112476) (lf 12013838485) (lf 12013838485)) (node (lf 8120901657) (lf 1004392886789505044) (lf 8120901657) (lf 8120901657)) (node (lf 114248065300118170422165562) (lf 6272640659568023879692) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 51129237069837) (lf 1116999921649516590) (lf 1099008059235991632) (lf 51129237069837)) (node (lf 8389107771) (lf 8855301938875533361192) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095537232) (lf 1004411579695415334) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067521) (lf 6936741465019331723284) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 11342749829) (lf 8043483056850111528976) (lf 11342749829) (lf 11342749829)) (node (lf 14698504331) (lf 8855419045659984740416) (lf 14698504331) (lf 14698504331)) (node (lf 16846266603) (lf 972888576562495562) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301739535) (lf 3252619) (lf 7305757423382114566186) (lf 5301739535)) (node (lf 1433647) (lf 7084306412609045069848) (lf 1433647) (lf 1433647)) (node (lf 5973368853) (lf 1004421473286946824) (lf 5973368853) (lf 5973368853)) (node (lf 8389566565) (lf 6125057697579801018376) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838659603) (lf 878294296783290396) (lf 7969903274725300846660) (lf 5838659603)) (node (lf 11437512784544503578646) (lf 8855274910680699322396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 1004423673115541524) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419804) (lf 846753701128798220) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914386137229) (lf 927848738104918074) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 9298275998224501112872) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 1004410480452206634) (lf 942183) (lf 942183)) (node (lf 17248821441) (lf 7748515297854340235284) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 8117540260117842952228) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 7084333429808762830864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129755929673868) (lf 9298140911126400680014) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980517101) (lf 14966128720) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140957193) (lf 3383707) (lf 8117540263416377835562) (lf 1140957193)) (node (lf 925743) (lf 7600923333064909127704) (lf 925743) (lf 925743)) (node (lf 7852302357) (lf 1004392886252634124) (lf 7852302357) (lf 7852302357)) (node (lf 16712130791) (lf 846751502105542664) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 1116999920441557020) (lf 9003002007648207601732) (lf 10330573011789929414664)) (node (lf 1581225) (lf 8855401011470265925660) (lf 1581225) (lf 1581225)) (node (lf 68725987057755) (lf 1004406082002976804) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 972854491232206860) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778267) (lf 1116998271643877440) (lf 778267) (lf 778267)) (node (lf 565315) (lf 8855401021365870575662) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 891816086688284732) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 8117513229723985657876) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 6936741473815424745508) (lf 1335431)) (node (lf 4362346525) (lf 1008926174237950042) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 8855401025763917086774) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 107759119622212) (lf 16443547813) (lf 16443547813))) (node (node (lf 6198790635083801870468) (lf 3391835) (lf 7969840207837843128358) (lf 6198790635083801870468)) (node (lf 102816082649227) (lf 7896134284241535614992) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 9150666047623862812768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722695761) (lf 1062972122102333528) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 927831143100301328) (lf 8707746011679214305340) (lf 10134659219)) (node (lf 12550824083) (lf 8855446045267516456984) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 990868890211549196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018101) (lf 6272631652368769122316) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 837765199141748782) (lf 8707854105766852788298) (lf 6107389979)) (node (lf 138001394393259) (lf 8855256902879259574312) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 122606553202724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 8117306064141126238228) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 846766895268331556) (lf 2483200005)) (node (lf 15101075617) (lf 6420151563962208682000) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 9298167921729048674362) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 108864469794886) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1946296333) (lf 3342691) (lf 972868785957175334) (lf 1946296333)) (node (lf 7315365931) (lf 9298239956233342550032) (lf 7315365931) (lf 7315365931)) (node (lf 133605361377491) (lf 882780300131205128) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 5460866824533992112136) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321931657363) (lf 878301993096364056) (lf 8707854098070271393852) (lf 86321931657363)) (node (lf 1548437) (lf 6715398554930970476572) (lf 1548437) (lf 1548437)) (node (lf 123709622509721) (lf 1004406080929234964) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980598971) (lf 8707610877302113878028) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 864791194952532022) (lf 9003002015344788996178) (lf 51131384569869)) (node (lf 68723839311901) (lf 8855364989270316662824) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471083827036192) (lf 972868785353195558) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969249) (lf 8707628896098669903892) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 9002902910864219226148) (lf 1543577607)) (node (lf 30239724216359) (lf 6420223621556246741008) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 9298167925027583557696) (lf 14832722117) (lf 14832722117)) (node (lf 16040943787) (lf 111063493050442) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3506553) (lf 8117414162626811232298) (lf 9731956875)) (node (lf 96218744414351) (lf 9150341748868272947224) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852417093) (lf 74773770788872) (lf 7852417093) (lf 7852417093)) (node (lf 139104933028069) (lf 8117306057544056471560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429659287) (lf 837759151358033948) (lf 972885277557784644) (lf 14429659287)) (node (lf 12282290327) (lf 8043645193033766928412) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608357357961242) (lf 1062972117538930708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 846753702739410956) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6936696433977169445004) (lf 1080966176089964602) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 8264979110216524578862) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 105014769811498) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 9002893894868871446548) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 990882084955062308) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 8855220860888101011472) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 9150666037728258162766) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 972892974609006674) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957257) (lf 3539327) (lf 9003001993354556440618) (lf 5435957257)) (node (lf 532521) (lf 8855301930079440338968) (lf 532521) (lf 532521)) (node (lf 48934106587207) (lf 846753702135431180) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 9002893888271801679880) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893321) (lf 878301994170105896) (lf 9002920943954426413126) (lf 10268893321)) (node (lf 2039977) (lf 8855446047466539712540) (lf 2039977) (lf 2039977)) (node (lf 68725718605853) (lf 891817740586237988) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 1098955282677628940) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319067) (lf 963883583041880142) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 9150566940944269787182) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1004418178241675324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 8707836061681529323540) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p38763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147e2d7851ea3db0f8c8f6432b84a20caa156c24f055910a62008428899b1014266451b8b5e146a28ec5af0a3917262d585c8a5f31a2c8f745718b5a15c22b6c5ad0ad915ae2d6856a8adf16b42b745c78b56171a2e2c5ab0b89172e2d585caa5c3100497052d78a864b5a954c61b24a54a4e2029292a4ff093c93f45fd8bfa4aa21e9c23107a548762d7921ca5ef1a3435852f580de09d2979c17525e322b4401c8dd10050bae13882770c660baa977c2e701d6038c04f52ed8aca085a40ac81503f94bae41e88979166225a41dc8dd10754ba607192b3846a043a7d6cfad25654b9e11883f2a5cb08dc1f952e38f5a0b9410b52e180ee18e421452df81d6039c01652dd8032179c12d52db8b461f0c2dd50ab86020c0c54c50a9a152135427784eb1fad42a685484e309be3f62854cff509ee45a2265c40509953eae7d590ab09ee3eba7d5c4ef09d63eaa7d6d2db1f5a13dc85452db89c6137c7d552d987ce038c90752d782be4ad296ac24b00924a54969c5e104b545b627b84e322d94b463dd85a7259612d444e889f11ee23b4454889124e207b428352cf8f7614cc2c192bf044222d40e1881190a62042966c305060e29ba965c19f0e6a12d42af52c98e7e0e92944d289209e3e5426e90528b7f168c2df52c78a6614a45e152c58a6e14cc2948b10a38b45cc7fe84f323894b0e34486870bfd4b0645688db91ba236a95fc5a30442160c2dd52bd976212d45d952bb98a212d462b52b980d6011c04f40578c42015a95bd00522ee13848df44cb8d92132a95ac5af0e02108c29052b39f6a42ec27090b0a563358c74984e11c5544de7e7913709c24482265c12f09954abe2be8583192d4ab63e39237252217fa7accf591e1e13847a852ab8806198c2ff52a98bde008413b43a787c60e9a953c04900d6027a952c4cd098e058c2a18520a3b32c548ec84b519194a8e09284cca5430064010809ea53f4a4494a529d89ae13846ca84311af94a6e94d84d909a2414294dd06f09ca413a94cc5af0b56153a94bc32b005a0a7c0d683a8a52b01ac13b52938b5a16bc26352918c6e18cc3d6431584920c52947c2fd17d94a36202812509954a2e39f83a6a5134a247cd84d91f3d4a2627984e120e148de3e39236a50f10142655285918e1fce45387f2a2a345448ad848122cd4a0611783cd0b3a4a021d4c3e307514a0e1f1873f07514a060d281e4a4ff198c05c82aa85db0f9c176527da4fa3d0415a8f60a4fb0b2c1588f4aa3cb0b248f2527b8c0e191a93cca5f14ca0bec53752778d2a1a442ff45cd8fa6173293ac7b30eb549ce0af851e90b7229c42d405780ae096a8f8c5e30bca1d223d1c63923e109be3d1879f04de0bba938c5330b7549be3eb85caa4db1f5c11f83f2a4d7038c08643d387a649a63e583f2a4cf1edc1f5526584760fca931c3f70c1a1022923d2470f8a1eb2930c4010b6216bc2145243847a490a419c7d724c10446471883282170444101810aa4c316ac11f85cca4bf04bc267435787ba0d5a92ec037081201fc92dc7ef10ad496601b8408a4af100403880ef085148f620085b1247a36ea92ac35b23e1494e027825aa4a316bc0b2924f805a068410b524d840a084c084524b8b4616f40e092499156202e476880aa48f1cec39c85fea48b08ec921c0e3021d096e125825a84eb093413a51f1849a47c2920c73d0b2a1dfa91fc4010476043c03880e5085148162d880ef2409127620082ed093a48f603b8428a477213c458c8b3116148e6026811f005948de34387ac83d3038c11d810683cf079c0ff81e8a46b182412a52338c5e019420d5231903e1fbe47287eea45f1a34357522d82da020a915c243103a0952914c243051a0952913c88f11ee1ffa912d21f03ae047c08180d0a44703440e581cf042d488603480670022487c1ce8216919b235c466521f83a6041406848698d4219120c2c86911c621520bec18502fa085a90ec70502d2147a90dc22103fa16ec40988f7115148660a986ef02f2485e38b9215900a22cc46f52138d161aba908c65b0bfe009c155520f8d1a0bb2906c3dd02a21bc41ac8717107223dc46c520b8e7a15b2904d209058e0b1476452099d820b347715207815e0342359c5ab0b991ab635687970d6547f619e83451f9d047e090811f042d20968fe8824a40b1a5c24e520387ce0baa3c1c2bf20591e063c087930f0547d603a802c8013002400191f4905b16c424e47eb8fd620b2900c82b10cb229c432485f91c621a23eec7dd10bd47fe00380010c5a09828fec8e3118147ee237906ca3f3218443551f780120004461c62b08311f863f088c290c31f8443051f58c9e1122444c86d11ae2222413c8e5104d21c6310861b22f10b9e1f382e68fcf1f9c43851f391c620920b2c16302ce00b20aec16502c200b20adc15d02b600b21f9c3e107e547c603b8276a3df16b4227849ca3db0f1411883f28123210447b88e881130224048802ca3d70b1c16282af1e9547a683d82cd1e59479e84482cd1e69479616682b321c52c5629a85330a4e2c528f1c201041207928f0c79b0f2606941d351df8d461a948a151dd80de01cc10b51db85f60c3c54051d9a3b214cc2948c82a3b3325c2938c869d9b47647668031006a3c32766d1d91d9a00ec75f51d9806600e401f8ec0a3af17ec2fc808d012e00b28eac22b07d5) (ReplayFast.packedGroup 6 0x4f9e396875c901b20340e453e5891a4f8e43b88aea7bb160411393dca7c305a429053df82be14829eec53527b716ec94f875a907f0d5c41f8790a7b3099c9a752a58f6a4a929ebd2df05d94f5620284030ad54f4e07782eca7a306940f153cf8de60d5a9e6d20524fe4b429e5c457035e15ba9e3c44f278d4f260d58216a78f1e4c3cb856f278b082c41653c3a66a07129e0c80f10894cde0cc872f266e07129dfc80310254ef63038408a7773de41629068a7734cd43ad53b7809a03429dac15f246d4ece0cd855ea763082c2b752d181de4b429d7c7e110ad4da61199368a75b107424f53ab883a12629d4c069013d4e9e94f85baa74b082c087531d8e7a4c729d1c1391e1d4bc6110853502724bc495f53a18f4610e29cfc1b1074d4e7615482a50cc64cea9cdd27f08e54e6609c81c0a72f11c42e55395913e22aa9c9c07b086d4e4644788a90b7d4e3e135832500594e363ea92648193030c0649250a6d706649b5538b8342068c01653898352085a9b5c3b926d549a611d9268a70f069494152f1a5e205ea9c2c6fd0f594e0e342848ca70308c49bfc7d507e54df6323937b8fc2207a9bcc79705d94dde4279375916216fa9b9c7e710314dc60cc83b103894dbe2c287b50b794b963e592e4a6db06649b5c72f07314da63e985caa6cf196c1535365858a3d129b1c7d324e14d863ea86b0a6bf233c425535d828a04fc016535b853a0e629acc879117d4d5e0669332a64f1f249935355834e4c729a9c5bf25e205e29a8c7c90b2e4c029a7c2e705da1a44155534d8cee1ab298dc5970f924c6a9a5c82310b94d261f592ff02f14d1e06e848ea68b1d1c2b85343813649129a0c13902e94cfe379933d82b21422406c80d100605d299dc1b10add20564058814a673117423b53378eba4cd640888f2a667026c085533181ca043a997c19f0e6a0e62996c09925654cae0358274a65319f435752a5a54a16f2993c2330b36172a992c5970b954c8e0d3856ea64319fc246531f841604222b0c72d0ac14c76227856ea63708fc2e55319889e481298bc0cd021949c61199270a62b113c989c1b10e8e15ba988c13903854c3e072810ca61b038c9014489881e1222985d24903894c2607192e2a60f48ec2de530583320712429c7c310a54c0e40781c4a60308f42e552ff900a213a97ec19b0e5a12d42af47fb90ea1fea971c68d24054b4634b9202a5971cb42af52ad919e239a952c75d253f233c45552978a9208e435952718b32172a937c40910b62062933c8bb115149763f488a880d3019c03482168fcb1f9440c525983fa22fa925c68b093d48f6068801b013d48de20e8520a46b16142dd52258d1a0ba2911c0bd0215488612692aca43f094494b449d87ce127290dc3e725c548660269222a423101495251d98b46486a8eac01b244142ae026922485d7093417548ff8dde4b4247ed2c523b123ee126929e91f3088492548f787ee497247ac531243123b63dd927091d7093c90848e585fe42aa471c5a525951cee39d923691bb16ac93748d787b2499a46ac5af2479230e1fb925891670fe446148a7848648d2451c045243d11361fd844c8b7b168c2de441587f2105220dc3f908350d661ee835884c709141314261848a0982224c3fb089109561218254862f092418b485387b247521f5c3d907d510261fb8408882f0fe420b441987f2106225ec3fd097915862d28560891b16a4246481790a6205a428c85310a120fe429883e900f214c40341fd916607f2407c8b3101d21e64598878908f22cc451480591662012007c847001d20c642388309047211c41147f9908e1fe23fac8470fe920de42388368fcb229c3f24883914e220a469c8d511a521de46a8876911b2374446489391ba224a467c8ed11d5227e476889e911723b4445484391da210a45dc8f711751fa647b87e8913b23dc44e488f91ee223a43ac8f710e9210647b8840907323dc41c48a5919e229244dc8cf11351cde46b873690ff235c43f486d91ae21b2417c8d7105d1fde46b87f690fb239443e48b791c622da3edc8e30fb5221e47188868f2323fc3c848e791f21e4245fc8fd0f2122f647d8790917723d43c8473791ce1cda2efc8bb0bbd22e645c85de916f22dc2ef481b917e177a40cc8bd0bbd07f640c81fc902f206c0fe4813902e07f23f4c81303f9003e3f4800e8fcb1f9400747e38fc6003a3efc7df001d1f6e3ed800e872f0f6c1cb439987b60e622afc5a50abd141e2d385068a0b169c28245098b4e1422245c5a9091512462d48490891316a4244448f8b52123a223c3fb088d112e1fd844a888b0fec22245bb8b4616ea2dbc5a30b6d16e62d185b8a5b708ac96d52d585264b52964c3e32591482e2d6920a8b9b16ac2e652a785264a9a94ac24d252949ce2d79272a557093c955528b87c64a2a940c0cd25014a8e20292a2a4ab18e492a52fb847649aa137c0eb04dd497e364925ea4670fe4919520f87ce483a174c3e705d10bbe1f382ee894316c425042a5849e0a92154c24f05510a9e12782a68ad316b42b4445d8806117224dc5b1093512662d88498893f16c424f436387ca0d8a263c405098d0eae1f183aa874b0f8c1d243a387c60e8a13bc24d04ed09ce126827284f3093413c42ab849e0aaa267c405099d132620284c884e3093413845238b5e148a290c5af0a41)) (q (ReplayFast.packedGroup 6 0x50e2661c6a50c8932f614688a6996f0b1c67e4cad99f22fcc1578cac996711bc21b4cada91e377a5f9ccf917e652346598cbd19e52fce6598bf3195a32dc0188cf2995b2fcc6598cad006600c41a18cec995b32cc6568cbd859a32f2659cbf319863324667803700820d0c6594cdd88c610da667ccbd1992330c10982051a0d0026240800923f247da664ccc317e6000467c94731b3635fca4c8d79293a344a661d47d19f132f65f98cf928e632f46cd8d7f1b4218ac6618e1d08d252643038d851b165194240827b23ee1a943ee88c10c89330e5f98cbd1b4233e4a398d7f1b361eac109879b040a33cc01e948b1af132f667c948d199e338c6618cbd006e00c46804cbd997a00f46564cc399f25234a3987ab0f36118492686b1199233746618cac999333e4a3980311991338e695803119c5333e0018cf928e6333c231846f1cf239947588e45090247dc431886d0892194ca478de0999f33e4a46949697e733e4a429279199e2fcc1488e1d9af211bc6d04bf3999e521467c8213040a2fcca468d07821e341a5f9c7ab0f3619943558ccf290a33e4a39821307ce0f846cd8d7f1af21a84231849f1b1636142408bf305e6311a683ccf9291a39d470e8d0708c6397a73ac7ab0f36199435586a11cea0f9c1f0949585ea0c145f54e7587ce0f8471fca9905e629fa683c7ab19f251cc109843d09421e6c33286ab1c7e337473a86a3090203fc5524ccfa4f2333c6834d698c561912683cd0719e63684a4a82c11ad15256a478cf89a27523c6b44d07a4f25254667c29119f1332668980ff1a0d330e10987ab093e330c6678cc90d4a03eca50c48115495256a428cf928e61eac109879b040a366c6bf8d7919e6522e230849f1b16361424092d38d62043435280fb154949e6a428cf928e60f8c1f283e704e209cc02d801b0bd60ab49698d9b1afe35a46bc949d19e6028c93c84611b1636142408653291549e61f183e719f20f9413985eb04e2006c156948525a635a402d8d9b28e635fc6bc9465293a32dc6cd87ab04261e6c1029495020e1aac93c549d88c611bc6c58d851b42193c24080a9291722cc8fc8448a5a74b4c67c527987ce0f841479278a90b101c67c949d291a522c6cd840910ae1f84a469484a93f0bf41878ae6a93b33e42039497a8e610da67eccf9291e0b14157949719fa11bc6f0549b90460952a4cc043006e32daa4bc2af291e374aa4ac0f719e5524e4328818a5a70f941f3827100220f941f392d304e55246008825aa91f0f8c1f283e728df0a9ca3782a4a91b0a4ca32548ba91618243038d78a917387430a8d9aa913054ca0f9487a42a05d2a42d4731afe18aca32827b0c8a1a946c554838c2e1dc4373547f808651fc12a548180c6020aa3fc81f0fc249eaa3ec29528c951ee44b88bea8f300d445354778ca611229bad37510794df6304937d114d51d629885391555348e5578a4b0a5e2ae2686c5a901ba07f2683c7ab0f361ac4109849f1a46341c68684810d4a2a92a39c3e507ce51c631c807704f151be2f5946d803609e26d8c1d70ef936ae31584149acb02a4329844a99f336c46b28dab1b6235946e3936719f150f636086e69b570abc6d54dc787c60f9ca1e4db1867a36c46e39367056236aa9b3c3e307ce4d9a6e3cdb10596371aa35c255104251a642d8408a87b02bc152441b8c56018c20d527b8c5649ea946c50b251933e66e382d319f14bae3798159287a4bac28454678d824a8aa32c3e507ce01ac13854398a6250e2a31c3db0e5e22eaa30c8391091517e127824d05d151763e686aaa8b71cbc3ae54598fa64c02a2bc23d0b9951563328476a70703749c1545382be0652a28c049005902d605a80ab08ed4f9611480d727ca16faa27c0cd045e0792a26d23104a947d610b941923e9512e2078436a89306c43a3856ca7b71ed49ed544781be0384016544584724c963e49324872f06643978396a88708fc46e54418f6a15dc2de543f847a1acaa1ec6f302b20d62a18c2ed269e1e5c8f6536d87820a749b6541181c650c4a089244a87716140e2543982a61bbc2835437a0920a2477d54359086239a99bc3b9266d50c61b2934325f602bc12780e3047650c41f987930f2e0bb42fe9245008a01ac94a802d0bd60aac0d49433863e0e9aa18d34325f602bc07183c3269e0aac2f59295248948e6057824f247150be110819b0af24c2e98585baa78308849e0542d82a21bc41ac542b859a0b1c7985429a10a0b147c553f583320ee439793f4a3d347a416382c51f0d509e3348760a84b05a42915353844e4d4a568c57715a1508e39692a4a843089c0bc541f8dde1c4aa0ec1512825506e0d081dea83304b40948216a82f054ca09541597522f549b68b38a8271eec113853926a530ee397872d1875504690182e7281f1a541bb8365252950361e89268a8171cb42bd9274a8130f8c0d28216a80f06941d45405834e500e22a856ea8031e4c3584aa7954e327c55e84a518fd2a9e55384a9094e31ea553cab909462a9a9ffc69701de127a9e7c159279d4ff605793f8a7f7026c08753f98cb60aa29fbc2a9016602bc0865387879a4e1a9fac84107314fce0d2928aa783066439a857907324f040e253f181d609ac17653ef808a034292ec5a30a5e054c92e85bea7db018413153d38d2e4f4a9f5c2e7041e0d8a9f4c6610555) (q (ReplayFast.packedGroup 6 0x52ba053c5ad0b5e132400e92930bda4984721807f1d7249e46ad83ff24be37ac08c86b904921d54305813d1cc6193c1fd83830fce21b440c84f508263a9c2368d27014a00e43f1407fa9161b343aa8665027a398c1fd838319521ea43cc85ab0b4216c45918e9b086233846cf8d5b023600cc390842b1cee1aa472185030a0212040318e0110e621ac3fa886100fe106407980fd01ea176c553800f0e2a029c46d88129c032c8c74d8e77027a398c2158e4309021d5432784451b36154c693846d1d4d367e0c580da9647036c1c18211040e149427f8e43085a1ff61a381948eab1d546938eb50ffa3a2493c931f1ab63ae423894ae8ffb1d546938eb508e23a9c75a87551a4e13642378e208eab3ad43aa87fd1d4e2c8c710931f09b23a22591c7fd1d4e02f409e8e6301b6085410385ad0b6239dc98f8e890aa613746ad84d11d3606242158ce10212390c58cc0f909022a823fec7fd293a1dc458c80da8eab3ad475c87551d4e2c8c93c8e8908d6528a591ceb91ab623f627b87fd88d638823aaceb90eaa52b23bac0bd08e91d56a598eb8827b16bc2d6813d1d1216c43aa845d004613223aac13d1d1217cc949413d827a349c23384630ff904f606d813d1ab6051c09e8d5b11fa3ad459187751d4e367c1c185ad0eaa0d2470047558eaa06fc25a8b7c9b3f04f46ad88fd0eea2c8c3d0879906921dfa3bac0db027a356c47e8b231b3e076ca4787751d72117ca51c4df1c41523e2d585ad0b3d367e58c87a10f320d3c3bd4b2391fa3ad41698d9e963316ac2d694a2948f16b42d880b90cc61172522c7750b3d23f623084650ffb388426c8ea6827b1384710845f09ba3a9a06dc8fd1d360e0c10a82070b5a04f474480db1a4e1ff47318b191c8610bc73b810919c203e425a8a448ffb0e0c09e8e890ffa529c3d487990b5616b42328e770d5212d45238b1696330e0c09e8e890ffa2c362408e768ffb16b42d884b5160d036e09e8e890b5616b4a5380db0e96167c23681d91c4213846ad413da94e49e46ad813d1a4e11b4586413d8b5a4a4c2f985b10b5e1324011845d1cc60fec2f6801d24c2390c93c8d5b0d823ae42658deb0492044c2d594a701b61d2c2cf81b511fa3a6c01c80a5027a1ff43ed806309ee529467048fd91fa522c1c184b50b5616b42938b1691fb14943cc87a729621c946ad88fd149b49e47444a4789462c6206dca4d1d6a529c3d487990b622c8c6ad8e770d52523c710846d08be398c06d86a31615036e10a85ab040e120472180db163e129c523842d0211036e1c1852708563a6a06cc0d901b61f6aa5ac8db0e2d2c8e52683830b5a49e47448b23096a2c72591d2791d1223f43708b2291fb16ac2d785ad0a9e23f474d4b238f421e6419f877a949b529c591846b149a38843b892791d72137c7444b239646356aa58ceb909de3a6a591d4a708d62c36a478e20949b529c73b8471042a16ac10385b1161a2c8c252810d1499529ea588ea70b5616b4a538ac9040e0834a5a834703c552d61a094b1a962356c75c8ea7296749e426d8e88a9633ae4a57c4f51d4d52ae2d785ad2499529e75387a10f3252aca5794a70ef952be3b9833f1d7252b627a8d5aa9571e843cc94a98efe0d043bc4ac9959252a458b8585163952a62bc857f1645529e2d585af0dc21b74949854f1d12134474d54a588623882a51c1470b3d525ea4b949da91e356aa4bc18b24f2525c74d54858b5e16b42ba8c88870752141c154998f521e64355549789a63a22a47c4f709c23ae4a45d31f1d1151f603f80c10fee1fc21c1d47d0b5616bca458c8b06060c1c5e18383189d522ea3e948f1cee16c42d78c6b042a081c252948b021a2ab2a47d47d1cee522c10a85af040e16c425184a9153e0264084548b9cee16bc2d8948b1d4e11c423684671d6a3884731860d292e128c2548a9f0132523c21b54978b5e16c463584a509022ab47218099291f4b846708dc5291b018447b548b8aea16ac2d785ad0b62320c64284a318cd52163d487990d6151f63d487990d6216c42d78b050b562c4458984a31ced51d69af875aa8d7134c93c8d18899f04942675425a8d2231a93cc5af0b5a4b028fcd1f9008649e467b51f9a3f2349a9f6c4df1a314c7e3609292a3f347e4303927928d633da8fcd27923f14b0609284c8a4f30d0c1a28cf109ee34ca926c40524bd47e61458cf699fb191467e80809d63342c9708cfa9cf31ed43b04e758b46160436988ed25821c4a568c3cb25152b265648ad1159539969d7864490d30a3c4344e5f83fe4c7a691d4751a4539161c682aa907f0194130468384c2098c34186f1107d387640388f29bc30d6c1d34191855217ac13a41838322060c10b4ddf834e15c26cdc0a51b35368631580630831366e32784489b1718b49f64827904e1f7a6c2c6e50ef535fe3829424905f20bc4144d2b8ac64a8a689c3eb19e61c4a683c6130d72095418a81111039340668688be99fb0bf41304cf98c2a010c2044cf390a2238261ecc3d187e15e45ac4837862e20dc40d4cb782220c52656c5f30dcd2fce021946a914f33cc6808bf3114e010c67e48a799f2523c5f98cad0c12341c453882110b6102465b8dd29a0f0abc5f94d01858e2fca679ccad05162fca676c62b19c71a7c3224ccf8c56330a664c081250a191265bc407196e2fca44cc8171132) (ReplayFast.packedGroup 6 0x1ea410a8799040e16c496941559a9600ec03f8d4702aa098c6a184b708d6357a25bc5b10b5e4b8469c842d196a018414380310706353c12280a507f6349c301864f096e23046718d4c896f1f6c25d88b684c700ec6a581550b6216bc6a392e11a72091405283fb00fe349c303803d0812216c1318d5f0c9e206435a9293096e353a131c03d0c0e102442b87e110ba1fe42d885af25c234e469385ab0b5a0a14323864504c6167c0da80c11a9a12a425380f918d232d4294842f1aa5098e303803d0812215c3f08d270b6216bc9708d39050a191c38487711ac61c3c6a9842f2532353465a816d01f252320aacd47040e083405e87f103be2abc6a1807f02aa32d42178b190682358a0aac03d0c0e16c42d78d4725c234e412280a507f6349c65185a1050e01843ef84091ac6215442b931f23e6217c3ed87e11a9e098c2258155023a191c32286510f721a0a3f8cd470fe2350c557c42d196a02f403f87a9042a1e6410385ad08d635340848d5f0d5203e434f8ab28fe301fc3f880a50c0e00f4204885510be112c3278aaf1abd2c66052803d00fe181c6a9840910aa217c22388570fc2349c3cc85ab0f4e16b4366870f0e4a190c64b84a31a992abe6a985ab0b5a167c3b884eb1ac51fc62d885af1a8e4b8469c80a51a4e328c2d585a10b5a10bc65a8031155e350c3ef86070812358c42a885f0b3e112c3b88b188fbf1814030828700620294204885510ba215c8f9885f0fea1f8413182610896111c04086470c8a1bc406e86810ca203e43869359091d00ee01d87f11aae352c6b187df09e2350a693c5af0b6218b43158d3919c34b846a347df9ac601fc3ef8ca989ce354a3efc7df1a9e154c5574b198c9e357a557cd4d017a085410385ad0b6210ac2188d47196a042458c47df87fe02941fd85af0b5a497c69e9293099209242f68113003a10c49308cb51a8e3534018848100c61f7c4308da08fe300ec05e82150b56081c2d685b10fe21dd493c8aaf195210ac218810919c239bc71a8cd3090203e455185751541338601d87f10eea2abc65484db1cfa02f410a8207085610c47278109027a33aa654d279195213442738e92999b334c2168e3499533a8c26d8e809647062c2a74b0d83164a62557d2791caa136c7364a4d8b5e16c4316862b1b724b847174a438b5e16c4316862b0aaf36d49708e088aab155c2aa925891fb16bc2d88dc125c238e23fbc5af0b6237349708e4e899f16bc2d684ce8fe300ec75792791d0a397405e8215040e1fc470d8e7309aa3a5c218842b02122c323f8c0bd080e11d23f1c5af0b6218b431585039b864b8471e403b8a0600ec3ba47558cb619ea01dd31f017a16ac2d785b108f21f8c526803b1d2e3a1473987550fe210b471e84ff090231a23f8ce73017a08542d585af040e16b40848cdb01f22ac425a8aaa8eab39cc74b80bd00fe08542d782070b6214d429385330eaa38f4970842d1b86042466d828701f229a45218389155d1d562d785b1081e120421c8187160900ee98f807f00763a0473785b51cde029405e82150b5e081c2d888fd090238d4970842d1b7a04246698061050e00c407c80810eaa1fc42be87f7018123f62d58207041a16b42d88c710afa15ec5b68c7d0ee6079201dc5ab0b5a16c42a984d11ce200ec07c8cd7085a38e42408c710b0212a463b867718e500ee73880a5017a08542d582070b5a16c43aa8109085a0d3c71c8d95090200ec63884470b0621cc3fc80c08eab16ac2d688fd0ea9293672a8e5909a239723f1c0bd08f24c7c10a8207086204245268e551cba394466687e301f216ac2d784b50aea2aaa526c0bd042a081c218810908564c7c5268e851ce62c3666d813d1c79293605e8215040e10c4084842b263e16ac2d887e30aa639bc6698e3501f212042ba8aa28fc702f410a8207086204242d585ad0fc602fc47ec58315611f8e1a780bd042a081c21881090b5608342d685b10eaa0d340f28b6b16f212946c682cf1bf91d562d58207041a16b452b8ab103ca16043b98ab48a074c7c05e8215040e08342d68d571a9607846a785530a0613642688d431aa610c465a8d4d021203e452b45039a96355c98f8d4f0aa602f405f931f1a9e08542d582070b5a136426885831a86354c55884310211029e3f0864280ff029c1a3807f1d36029c98f8e8909ae356a09ec0f9090204f2280c0650c5e106203fc0a70b5616bc03f816d02771c842a740a7814e04ec71043838b5e16b42649293003a17b4930413b87fe3ae403f85af0b5a0e0c6ad813b09c613bc27a81371d123a6c753925f11fa37ac236842b08623ad4124845f1a4e39dc7218ce11cc60fe403180a509021f8c209c86d1b350e0e75c8215040e49e474484db09aa3a9c74d846d085610c46938e770212390c67080f9027a120422f8e62827b16bc2d685b1153e12d455040a7814e3ae207ec893102503d60a982270a5e1ed497985ba81b701b4930407f80fe3884a4b80da814f13dc26f8a4d1ab501fe0538e89070612d407a80a71d1201fc75c87550cca04f473180db0f5208543cc85ab040e16b42d884e309aa356c74d81890856390c73b86a9090231c4639846d0952042455040f5814e3a2403f8eb909b63a9a053d2791ab604f473185af0b5a1324949801d0bda498472180a7161a01fc75c8755027a398c6cd8d2708da)))) (q (q (ReplayFast.packedGroup 6 0x98e2d785b104c5036e06d8b19099e1fdc16385f109c600ec2ec8d768be316bc2d88682899f34e406d8b19096e138426e88fd0aae10ac26740db8b5e16b406d8a4d006a05542649293003a17b493088b88aaf16bc2d88556899f382471e846d08d635dc1698e48827705b409d44b789de135c6b340db81b612da19bc03f0fc5036e2d885af25c210b46da842f11fa036c27685de81b7036c0998d3881b7036c2f785af0b621fdc19b84cf25c210bc21688fd09d636d219bc5af0b5a1adc35c8b1924be0cda267cd531b06090c6db806b0fee181406d85f10bde17b42f581551b3e290c01d85df1aee011c2678811163238bc1fe88b70ca63764057802d0226048c65d83369b3f230440e8605051609540218e090c0a055421888fd0e1e191a6a9cdb701b61784663c2930092096a65dca471c5e0fec0578111049222dc18b864d1c89036e06d84b7896e290e5218d83068a1fdc27788fd086213dc7044a43896e00fc0aa88b99c621f8e304828b119a4dec12a44b78076029c6bb8d830bb20b1c72443378b5e16c465d413b8b5616bc09d41558c5618b42d585af0fc623f46638a43086229340aa803b014e177c6bb84b7031611bc14680350a9e0cdc38488b882ab18ac31681550fee18943f188fd198e290c2158db707fe173c2eb87a9042a16bc2d680331b3e12dc914881d0222354c2718b1924be13249498de50226008c00e85f3062e09e41c68db38556480a6d7c2910b5616bc2d684c9003a36b613b836906d6153a6cfccc7148618ac31687e311fa10ac6db829100ad05563158cc7148618b43f188fd08620552663c62b0c5a331c27b84e11acf1fdc98f8b189aa70d4c1ad8de502320c52663c62b0c5a1f8c47e85df24f2351c58c84df0fed1f8e315862d198e1fdc98f87e31632134c5214cc78c5618b426a84ef163249e42ef47e38c5618b498f8b1909ae134401d87e308da35da65dcde525c236ba0aac42b02a92c662d785b11b7a4b8471a41558c564c7c71a862d149a1ea410a8799040e138426e8a430fc611b42358e311a16042419b86a902a929362d785b1198e4b8465d48b98c56173c12a8821103e216c3f0864b0d3e22e4521842b1c6122e62e784088bb7090c41b88b7000a48aa2ecc4690bb2354c69c80a700fe1ea410a85af0b621fdc30285db0cb602bc154846f11724b8417648b99b0638c4704804308124ebc46645db80fe1fdc30280a70b5e16c42ed92e11b0638bc6f28dd904860fec35c865311721f844668e308bb701fc05387f70bb618142ef8d671b7236dc6d78dad04860fec93086530bda133c6de8b19071e0cfc6d9481b851a51e22edc6050b5e16c440d92e100d6360c7178de51bb2331c12183fb0d72194c14685da903718146b38db91b6e36bc6d6824307f601b435c86531aae32ec2edc81b104651e22eccd530bbe029c01d807f0c4a176c2ec862d0c5612dc6bb8469149a367c6db8daf24c2016c00d806d1aae32ec01a9479103a20843f9808101e637446d680a90fb6047493c8dbc9ba301343d0820d0cb60aac90381d7074d367e03f87a10b5e08342d892e11b3e196c05782ab067e0e9a6cfc62b1bb20cfc15b8df89aef16bc2d88eb09adb0a5494a4d5f80c2020c1308d5ba3e61fb26abc281051a32ea6a9c3310bbd12de2d785b1096d352e05782a89a8f1c845864d3f8fea219a69ec58118ed349e1458d269a730d1c2ef4ca3994601fc693c60917e533868fc8d0499470a2c03f45df814e00ec03f8cf11a4e34dc30485df1abe11bc6a180430812215c3f08d4d119b18241458cc2902316b42d880b108b9177e05382c71a6d029e1a283431ac60d0c69e807f0c0a349c65188110f521e6423384711a96357c3548d4d07f6193c34f88cd1172177c05348cd8b5e16c41228a071a72120467045df8bbe2334369866a9a7b16bc2d686b70d72353c9268d3c9a7723043214ca380760d0c6784c9b83124a62408c343102130f60ba92ff07d520466ab88111abe0d146b1874f0f421e643bc803b19e230f464d8579194603346af807f0f5208543cc86ab0d422afc17a830118162f5414882ec9947357c03f87a90f321aac3508b849937357c03f87a90f3216b435586a1193530f66af807f0f521e642d586ab0d423282408c03b068633c44088345065e358c69d8d570f42083469e83ab187a0cf469f4c3d8f421e642d58207041a16b41d68753071e078c3be8c3c9633047435d88369023186c3d0820d0cb602bc1558811074e0ce458c48118cb602bc15587a90f320f2c4084b19815e4fe432d87a10f321df497b867a90231ac433d403b8076291c1628811056635b41a48ca290230acc69d41558d3e03e40aa47df90221e4219bc5af0b6218b4315868280770b1401d41558b5e16b43ef403b82aa0b3401d83371b4914a62188476866f0b241a48e02807714a4366803b02aa49e42d585ad066e0b246bb81db0eee167a19bc7a1041a1e9c02983490c36096c19b83a70d962c64651c2c90566374258cc7a9042a196c15388eb04d20bb2522c0a109762912557c4810a01291605280a31bb514a601d815505922914294834f1aed29166d483491c091fc63168061050e09823efcab3096a2ab2341ce4925c23722294c1db0b5616b452244bb8cb60aaa25bc62d0c56098e6b392e11b0505566a581551a9a12046a680bd00fe) (ReplayFast.packedGroup 6 0x188414b91651e0a4e4601b8cfd9cea018442a885d10ae47cc3fa87e119f944ce300903f226218841488297222a426c77b862d11864ebc4344cdd99ba442688482cb05923df2884cf57059a44c27e2c2e104ea006c1544cdda72233749e4838d22120b2c84d82851f89442683686210c3e45948db834309ee3fc27e2c601213640fc89882450c5a187c350913306860cbc4c98bd51f8a442433393dd82321ae441b53c98bc636bc86d53918f3e1e5c6c24cdd8bc617849c882750d324cac037807719ba126a9c8c2e121b7436c16582b121e5436e89882b521b54b3606692cd25ce2edc9c7c30914c9127692b849ca6e714c4a4453718f3e500292ec22724b94a4e128938ea4234a4c90850ab804642aa683c5751a0d338e3018ce2a6df00f42044e458f623912434c60310d14d662bb9422a6ab12949f2531da85650a297ec7b3284d4b4e110943aa58b1ed49ee48ff8a5a23fa47dd46511f53a6e17a8e9a929708844a54b15a58a2c526a9c5791aa5133e29684ce99db180c676529d8b025212686c3df1a19497e2be92fc91db168c4764d8b850e362a1cbc3b9072d49362c99404a45708849b752298b224c728fcc59326a9237611d88dc9b8b0394925413b8276371275cc37707ad3ad60ff820b02193ac616182af21b53a9e17982f113013a6e17889089d13406c7c784f7201d39de00b8019258539d630388c29cc7114c074849a9ca31c149f04e458a6639d21abc6f106ad390e2c793689c7b02bc05592029c6316f49f1848e9c5f1ab4237810a9c43069c2b64e058466171a701c7a50f3e1b2c9614df98e8237e2700c209040207826fcc1a7097e164c2b6465d8cba11726f5c071042d122e06b84a50915124606e86850921379e11780e1042d379627884f72005376e31682609bb30cc419681e29ba316c407282169b9b08940ba494b8af216ea4a4c949129617fa41ac52d1069372611582251641370e2d185a7191936ee29a85831ff536e625a857d1fed2c5658a8b21162a14ac6464db78d620a6434482788d1f1a3c2ff4db58b16113c9e385cb03fe080c2b7879f105936be05782aa9b5b1f143924d9f8b5a4f226bbc23d0219359e26b84ef09da38ac98f8e129aa7066c6734d078a4e238c9ca85b899f708a4252944099cf08840e24cc7843e4dc265dd3ed1a0920d63dd941e899f1eec1139391287112de34f848109fe31aa221c11b0232379a121c01d1a7104f63dd942e827704ec6e0801d0076177c67d92791b7a351c6e684df09b6090c6da413b81b614942078433027a33ec09d824388da370a09dc13d19f604ec6dc80db0b5616c42378dc9293236ec2da869f090231e209dc0db081e149409d8cfb027b007401d413b88c610ca00ec13b01b6512c00e931f027a13b4270803f1d0104f600e931f0276384c26b8e17007f16ac2d787210326153a00ec13d007e04ec06d81550b5e16b42d8801d1b6a38ac2718e13080a497c26492931bc6044c01185ed0d6a17cc22e8e0d048633046b683530516341a00ec13d007e182409d813301b605542d585af0b5a16c427b84ed25623734751840524be13249498def0226008c00e85ed0d6a17cc22e8e6d096e0c541a9827704f651fc384854f0486027467542438c12090c1fc8063245220743ee87db116e110c6d044b7a8d220d209ec13b027a12dc2678d7d148713dc6d444cf826616ac2d785ad148613dc27692b11b9a3a8c26492930522133a521c5ab0b5e16b46da8e2b1c260a4427784c92526385c267c01d0bda36b225bc13d263e0d146c8413d8276036c27084e31afa36d4715944b0c3e331a09dc13b0862133c235846d096e04f452684ef09ae290c98f8b199a660b4c75e4a4d9a3a0b4c74f4a439a320b4c74644b7868a1ea409d87990862133c23586a908be11b406d83f902aa1e9c2d88725096e18142778e591a3a39c474f84810d3e193c6cd8c7f0d9e281c9b944b79b9a098e1498056827b4a746ca8d9109de4c7c6d4413b8266036c10a82070b62098c09d846d08be3b3423594990212290c09e8cf71b12369425b8d8c948732e43fb8cb0917332c423587f785a6339a09ec06307f21824146813d29021fbc40f9228827b0a34304824302aa05b40b8813704aa207440f87db0fc2191c38492991cb2029468e413b899e1fdc45c813d09ba36446698e6f0c120a3401a806302761fb43fa87dd1192368467684811d1a118472a413d899e22e46cc8cdb1ce61824146803514861fd44648ced0279290e66d8063027704ec04148b991723abc2718e84917313d426e8e928fef16bc2d685b1263e132494980230be6117445c84f51b5233ac73687f71cf922e66cc8cdb1ce639743fbc28d090251e46d088651041133e267931f0d063abc2778e968d0713d42748ea2899f133c2ecc4e909ba3a02267ce8509ae3a5a131c34501b6098c26784e309de1a0c7428dc30bb23a5a341c1330f421e642d58207041a16b4236846b067a17c60ef877b0b3d133e3d482150f32081c2d88ceb1d5e11b422f846b1a6604247368ebd0d5239f425bc0f909021a7c552426389ea13a426e8dcd1d461764749413d842a081c66d8e851d5611bc2308d211cba39cc084813c81b7036c13184cf014e36dc25b88fd068a1fdc2718b190bb34a4c2f68dae899f036c13184cf068a1fda267c3831632036c13184e3014d)) (q (ReplayFast.packedGroup 6 0xd941e183d1065a34a45df8b3917aa2f4c5cf8ba9055e16a43d8936b07ba1bc4a934d298cfa546c16382af23d60b1418495131a5a34a47e28f4f14e6298c53087b91e7e0d549b595278e5e50d2a92c1990e5e531aa91d521079e2392a90c2c3058e0b147b054b5a96a1882a8ec83b06ad52d69c788e50bc21e7c3cb8365296a004400982772a3a0d0419983f303fe080ca8fc3a7269d54764728365271e52d402882530c45546e1818309149d52d62f185e12a360f3ca8180d10036039ca5a551b8f561e5c1f992e70406481c06882e700360baaa8cc4370876150ca4ed2e124ae0b9a648cc9f164a14bc648526b8bc61784935949caa0b02e423b54ad860e0c2454d40698f561ea4a5b8045295a01a434b85e70bc61e7c17380af240e541401681dd08ba50642b6551781721172a8ac7bd2691544e538830917a5544653384a314d9543e1e18dae9c7f38fc183830905ee29daa86cbaf09462ed2a85c13d18ad54260398276a9f72edc5e68b3929f62f52a1dd43b05fe0c0c63054eb860e0c0c3348bbaa9cf539ca75482f9bb620bc18855078bc6178497d949da93a04329a4c225269153f6a7e9056a97b02b4a5e5505a7de077423955039b5e0f149035501957a0c1463054d9a0ae0b347915359844e4d62a3ccadd0a6a2f329c7d4d906120bdc1818a5e91cb51e44728307271d53fe83682cd1e5153f615a9020a9f7161491d54d1a9a253e618382f706062e2a406c0e50682188c215880ca9ef537c5928535193d53d6580853518b953ce0d883aaa9a353445db82f317253b8603b82749daf3b5c1428ee0a4b7496c04354bb80e652eaa78c539149153be83d82b5205553b667983eaa9d740c41598f32a95f039ca5754e98c5a1fc44128644a9cf0b3415a8f1ea8c31ef41129460a9cb0c1462384a518b5538e83682b5204d538657f923b163d307e0a98151183d537e29b8533163d53763788e44a9b70c1462d8c4718c208a406b84a50f76123c9f185bea96f082ca5b82e6a9b3536453782f114fd536617a83011725535e62b857b18c54abe9578b82a9ab1b4c39692c4a9a7316c1798c02a92b200c6e64e3fa92a38faa68c2ff05e22faaa3cd47911ca29ba7e1c0331f85533e35091649fe3066c9674fef9fe23fbaa66c539027952963cf87972949532e8d586a1235937967ee8de520113fc635286a3200d3fbe7f886a11fdd532607d8f2ca98f1bc40a89258a98b41e41429012a9870d04a5f54c18f76089c29c85be901b042c231849a8c4318841a0880d297f102c31154bd839a0342033c067286121964158865246552e6a5c88d2a9770d7c13b537784564ddaa5cc39d269d521629f93dea8c350b4a3083ea90e308f42f185e1248621c2a13d427290a4212a5bc39d016e4d3aa5ac27705cd509e3509426a967039495954b1841e056ca57c0af05cd52b610181d3240e0b9aa53d2f30b7d52962cb8778a947083c083549d81ca1a6291dd2db2476214a9bbc7c326ee214a942d2850101525e39a9266a663178c2f0924510e34cc434c480d867a1882333c21b1019188633388710c42187ca47c2cb208d18861658620a91b1bc438b548b915a522637894b4a90b1a8c83546218c42411a468c03711a152060d88570a8ff03fc81f5479860a0c045db5265860e0c24334830314e649945dd48d18102496c46146218c420d0c16588d0a8d306941d348d1a28a447427b8fca90e3199c438861f21091a9e353871711b62342469c0e305cd21c63338871210922be45788d30d4d21c68e98343200e13dc4385465860e0bdc5f6543b97a60c1c5dc54278d4a41b299dc0e323fb08bc0875107806e3f0e03087f11ab7356c0404d85845e077a66ec15326a5199e2f285e30c021e7c3cb8cdd0d4a199c13d8d8504b24f9416582b5203e02bc15482d70d2e0b8480686d12072187423684630ef6412c822903d0e9e320427384f509b612048218f9320824a3481d4d8584f61a942f1860104b2412415893e5206202bc15482d705c24064368840b20ad1b463168fc28ccf33746c2866705961a942f1860127ca0ad480f8fc5015e4034154862d050a0b5c36890391f87191446088c723e6216c8ff84088da34f9423684632675199e165879f0f2e187c3bd83430c420ad4a138667050a4b32333c2b5059a0d0c31086a50c02264c4c78bd50cce3f0c79c8f510c5a1b427e1c3430c3e18842f18601065e4b3431686d1224243547e191071b5e1ae408c838d106d1b4632288c1118e22dc42d926300821b448fe54278686187c3108fc521ca3edc27b90d4a59b3ea484a84f7214d3616352879f0f2e509c82482b127ca40c47e29019050a4b3459c83c11b0a2f52a13c6a50bc61e7c3cb86210c3e0d0c3bd942705620cbca14943b1b5e512e93f8476a8771e7c3cb83a703fe06941f9942fa8560bfc63183c116c550ae5ea83bd176d50a67df910509ee43aaa13c3430c3e1884a11d11f228e13dc7e65405807a39967328408a7db18b432253e5a7ca0b2c1648f32a7cb3c8416690489f8b178c2f08fc4a7c30f0459c53c9860e0c2489983f304764ebe53983c1149d4cee3cf87970efe411482486a1056a407c0578daf05520b848068285259a2f5459c857f26762f2a899cbbb07822cba884c22f020d33762f18cdd22660b2c86d9109275e0b846a553af84f6180485b906d0c5a) (q (ReplayFast.packedGroup 6 0x7d66bb8471260105ee11e879701ca4e5c086413d81ea01ec03486170f2e1e94183830902f638fc54b86970f7e2a4425181f5295a0dd43928389150a149409e8a4083eb0c241838a971c7e1a5c548807b03ea027452041f589460c24183941d0c5d05ee04d80f4827b05449a940f5827a239443880f503ea05ec09e88e501c601a417f8619021e10ec117852524d72ce41dd867929f5312618c8ad081eb04f4472887103ea04f40bd88e501c601a430b87970f4a316c624872502164acc33c80cd15fe15046318b6318a2161409c80f4989307d462d817b027a239407180690f3e50ec08592b3021e19e4066847108d202f457f81ff18c62d8c2b785390782542a614c31918462b420fac30703e9308e104836296b305441ab41f5827a2394438830302f604f4472869700d254345da8697175e038c30c867d0216043c21b843b017a0864117840f0a4a312459788a9115621d4405848f03ea19e45dd913325a5203611083b52609166e2b7856903564a1a09ec37f027907e63cf8797075a0eec3be859b14b504f60bd81f9027a2034182950100d2186c14c826505ca09745ac837d14912d66182946116a30ef433c8abe901b07e409e817b00d2186c14c86970c322034564c437087614f4970480d9532186c14c826505ca0974a72837d26e90b965448305182904f60bd80690c360a6434b86190c2e1e5c3d2880d10e207e40bd80690c360a64172826505c2097430c879f0cf249ac08592b3021e10ec05e847108d208640ff85250ade04f45a88ac9075a0ef41d783bb07522d62564cac928c2327c957923a95932b24a704b5198c2316ca6e8c62827b30546138c2518522d4461183bd02794c1e3e1930710a54dd66308aff18b648363dd8e308a131bbc28441f986fe01a40bd86970c360a640fc83070612099454282e10c321784a5687b904ba10dca8c843b25c22904292853d241a2a5c3528e31844e18820fcc17b00d2186c14c86970c32185c3cb87a5101a07e2624c7bf0b7d20fe7e082af1f4907e6034861902f61a5c30d829904ca0b94183825d0cfa042c43892b3021e02f410c822f087610dc292840f107e07e45808c5d18922d940a887bf094616fc09c92f283f31ee437888f915ee2b1457e8583094607e42df48f98f720544a16920d107a1a94402862102ea04e45b0483f95e6304460b8b4f18261ee42c18139094623e40fa8e3086b316342b740c98bd2179c06441f99c6222b40fc883b06b1203639284370a824b82310d42d0a724dd20bdd4d10bc6178434c80690c32186c14c8437084254e2034c5e902f601a404d86208fdf530c17b830715cd188640685e90c420abc163806901e605ec13d825305320974a6982e1107e440401a80870fde207c65e54d38bd21884129817b0532203415782c700d2178c2f086992a7a52cc0858d4b220243cc35294c395fe0bcc576480d8bd21884163825302f601a404d8299055e530c2f4862104a605ec034809b053221c415782c70586178c2f086992a7a042c6a590e3220243cc40686a521f614d4a69553fa50a35a2a9ec23b052a4cc2457c7bf115e16faa9dc41d0d3154e61b38278a77f4efc0ba526b845e0334935412b8256085aa9bd21502f154d6251941ca96b06c40d484cca8db1fcc040406982f6188403482c7058a09eca948253263a47aca368f7d0c020a5479f862d0c8a23048f994b505ae549e1bb8e3ea96b18b48ff87e2a8db178c2f0829905c238fc154836d28d9526e0bc92150e253baea938f8a80d305ec1bb8068907f3bc41708eea80d354d40bd94b51c7e188415782c7058609ec205883f05ae1804a4d82e300d254bea9790a4a937424488086d121d520fe205827b0c020b8441f90eb10ba010ca4d55359c7e188416382af04a605ec14c94c385c20b0ca6190e2a96b18840bd82c7081609ec3008bf322ca1a948bc483f881633e4875462f86ce2a120f6c62f107d05ee0f694b502f608eca834fc5843e0efc46b417ba96a18840bd8fc4aa5b227c4254fc5a9a2188416394b503da1884129860105ae47ac1628fc51e7e54b42058f6d0da24c72a96c2c501c61a5c0868f7d047a5432a95c22f021952d6a5a81ed0c420abc163952b01e6178c2f094110d32352c23f90f3081612bc875887d10ae33e2a95c1ed296a188415782c70bc650446a590f30d4a4402a5ac621055e0b1c16181ed04a654aca96827d296a438c7e290a4aa5b07b4a958621058e0b0c3cb952d176e08f405e80cd26024c9459c85730b162f5410f8bcb0f6e54ce0cd93c327cd54b60f6862105860b1ca958797060e4af611e80bd019a4c049928b2f0d6615cc2c58bbb17661ecc396819b27ce23c44078847038e157c09c92bd0a7e2b5aa95c6212a5654b412994c2aa6300d4030944da89a0202a96d4d10d2e0b5c15782c70586438c7e290a504fa54b45e68b392a621e7c3cb877f227e16145ea55318c0211b4a97d11f0da2450aa96d1312a1b0c1ca865359860e0c0c5da8baf15ae2eec5d984a326b154ae06681eca96b0d043cb930108da188a0e3c1c703d607223efc5a30fbe4b4a694cd2923be44ba694c6a10d4a44c20f6c621296a34a40bdc27d058e47ac1628fc51e7d05de0bd81ed02ed54a612982c7058a4c74a93c6a51ef9548e0f981c2aa431e5c7a7c3cf25cd34a6a909523271e1a5c472867d06f6) (ReplayFast.packedGroup 6 0xf7c5de8bcf0b521ec4a8c836507862cdc5ce9525174d4e9e9d3945aaabb557417f82f115cd557656982f315ad556e1798bb4aaab555417f82f117d955565ca82f3177142d615782c721f53ba6145827d1dd141aeaaa906b04fa42d2aacc72f0aba22f2a92c0dd04365492aabc199298d555614582852021539e0cc815123b1405e14782830512405a564cac9053147ae8f594e6aaa7089c72286d30f164b12aa8ca972a9f0bcc53e554d947e0bcc52045958b2a4c8a924d4870e251d860e393350ec11fee29c87bb0b7d04063fd810082df07cc0b781c1249216e2aa5d2f30b71552633a86acaa8f551caa482ff05e229daaa4d54714be0bcc532554786020c1417a8b8a907f04e4369883eaa8b05a41b1554380d21ab433a8068aa330f3c9c054d3972e0bd453954b3a6563b8421b4f17a74e39e2064c099296501a606483791e2e01a4064935528220ddc9eecaed05e22b729aaca4906020ddc56e4f1781920de403480c91e2e50441bb8f1b86060bdc5694f1780d203244c7c37710530c0c1848a3c8bb705642834395a95e4d3a139c187031610ea034c3950f2e01a4064926d0c2e176c93882730c3620a41bb83d1067e510c238886513261b4c4c78139151f534c59c499397aa0c0455f498f9f4a0b1478d482980d20e543cb80c924e249b4139861b06ee0cfca8d944308e204e441445db8f2e1e942ed482990521a947d082c51e2d20a678982c51f310e5613980c92a7a54640648273072a1cdea61865186ee2f321cac0c906ee546403480c906f609cc1b288650a721eec11385a30d2e0b5c30087970cfa0e54a898a6f15120f743788679157e157445688bd0b761cbc2c28a8f23da296a2aec1511006236c4c98178872b089c2d187bb0a7216fc45688a91076236c9ee8b9f177e29bc4c783dd02a25074718948d0de2035c9aa874b06ae1fc438988bb0fd2194435c88290aba0e5439b53dd844e1eec29c85bf115a236c1808a89283a264e147948c931f089c3dd85390b7e22a443a88ad11b620ec2d18b9f177e264c4c78a6f17aa0f740a88e31291a1bc406b848d294e0d5c316871328c622ec32893dcaa8301f4a0e5519819209cca8c953d86ee4e3aa8cc0c906f609cca8c8377060646a2a8cc69704e60324a8c84a909460c0c1bb8a66aa33546434b82d704e6032403486650cfa0ddca9cc2270f7e20041818539266205ec1848a6102a254d47188fc39f86529aa8cc3650191544e180950b894a2efaa83c07b0531538681982b31e69534e1808a5aa9870c0455b53318612299a8d4c30914d93fae113822314d92006181951284e70324034823b04e6510c238950684e71e5c064823b07e60eb407980690c32186c33285e30bc246a41bb940d06f60d94a08833f0d3209cc23f80e52662541c03d846908e2126c217841d183e20045e982f11811200629b8feb095e21f442b94c3179a2f54a1086d31001530ea62828b19f245ca98bd2490b7546a6064837b0f2e032411d83f302da01a430c85e30bc2504419f869901ca4cc4a83846908e2126c217841d162a3fac35291c49fd73fac8d484f322bd4abe2978bc69a7f018c20d8d3f010120063d88801100a233c46f87590f161c4a432cbd306022af20fcc2b31e4504f643281ec81eb05443dc941d28421a9440288df2919032607a813d03f22394064809915ba0bfc57f40c983f2534447280e300d21e5c0fa92af03f204f407a807b00d2185c3cb87a501921c942a0852505fe2f345e287c302a6530c9a4526b845e4c5a064d2af03f2239407a808b29a2038c09e807b00d21eac17f943b179a14e4a698153178a032493554d38a725454a61c67928554abe07a81f911ca534434b80e3027a01a43cb81f500f6185c3cb87a518b6089c95787250a82149462881532842200c456867918c6505e3da85810b754abe62d808b02da18642f0943b255e10a49a9c54f08654abe3dd808b00f61eac0648cdda5e22d8a0fcc13d01ea026c04e81f916a329241828afe83f30dfc07a809b027a01ec03486172a0233741828b5103f214dc18292af2a292d46182809b00f62d44957c15106ce2a225a8c305156e14e45a8951499bb04f407a809b2a0201ec3cb92af24e22d8c29b809b153238fc34b8c4700f61e5c9a98cdd0446035c2d483dd02a205e43ff87e90336315c9cbc58b0b894d4e111807b0f3e1e5c29e8c5102a61bbc0bc87ff111e141c25992bb0b16172c982c1ff0ad94abe54c8e3f0d2e540462d94e5283a33761b38c1483f30ef40fc8abe90e30b0c1648f2c8e53489c0bc462f8b0a0efc91d413d860e04f447294d101c61a5c07a807b00d2185c3cb87a50606026456b81f5176a543431787bf0e4a15042928cdd176118be1818bb90f721eaca86807b1772026456b8bb5011618bca0b8bb08c5f03249788b2e819308bc064810c82f7128c11388ae827b0c1c09e80690c2e1e5c3d2817b0bb7151c392417b82f638fc34b813d01ea01ec034861b0cca18043cb867d013a0c24a568a9114821ee42d4867924e2294c10d85370bb61a941b38a8502a254dca4645db94a6086c54e827b06ce2a14378815107ba1ee448d862f02f218f43ff88051072518c45d88df06ae1cb439587290e262a542ed874d0b1641a2353c2c51eed05ee09e80690bc617843cb817b0d32038c0fa462f8f721a9a1c4c1630999))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac1ab822f020e030c4b18daf269e0a448184963864251a2395c3c11f8518f618380e30d6a19f47f891fd06af089c3fd88ad11b620ec45485390f7e168c5a7896712c62d9c1ee86f102a252341ab88bb28c6529c31e863f02321cac41b4ff18f7e0c1caa98fc3ab6e30627a2c2270ff622b446d85390f7e2ebc5cd953502a23f0a38ac30706060364aba86910f4a1c54a08891b15ad1c56aba88290e29245e36e86ca8e2b089c2d983030d2e1e941b3950d0ff622ac46788ad11b60c7429c87bf060e1e7c3cb9265176205a41b1871505c22eec36e8917075a0ac4164877d0ef611c47a2491786ce0c0c18385b30d2e543411387fb1156233c4548539122e3fc45975265844e1fec45688db0a721e7c3d284cf2b0e507a48bc7bf060e0c0c2d1879f0cfa56a45d2891707aa2eeca7592ce922f1e7c3cb867d122e1efc18383030b462eec93292cfa8c61cbc457870b0eb13fc611385b306061a5c3d283672a1a1fec45588cf063a14e4183879f259e0d0436584b3099e2ec425f8ff117654b3e3df86970f3e1e5c96786dd0efa15ccad552cf8f7e0c1c18185b3177649949ac858528b64e7c5d2491b81360c9e071810f021608041934829a8220362310c139259d0b962d994de81b31a3441480d905ca0ddca8042e581b2522c414827b2aea1a34a8982e50de218845248151044e1eec3cf87972aee391452d8abf07aa245e2ce86dd0ef918863dd85b30d1a1a5c16b867d060a08a4a728aff26ea1fec29c88ad2b7e536a06cc82901b20ddca5640d98f7e0c24183948b105209ecaba869705ae19f4a898a41150a245c548891b044e14e40a8953509461fec31094a700c222b445480331076563443a808106ae04f424787ed02320362a89c3771051522e1b38829aaea1a3440095e5105257dc34b868d2bd6544c29c87bb0d1a1a5c16b867d060233cca459599173d544eaf18a88a91714e43dd9513060233cc06b8b9f115238c443a959490531a3440087bb0d2e0b5c33e830306124cc44148a610946089c29c95390ff61a84a4555f794920c0456e55eb977e0c045525575abd657dc04d95432ac249dc07187a52aea0ffc20085b30a9e10d2abac401080a55d429155f78d1a550cafb927706ee57c2afbc3772beb57d4496830513e557d61838309123157c6af889f52be70c1449855f1860e57be184891cabd71a34aa195eb2ac249dca0895edabda27d417f8994abdb0c0c1838982abd7550caf5868d11ca550c3cb8017049e0934012824b05ce080c1f983cf07a20344ad691eaabd749dc950c40107fe4a8421b55e992160c244ca53eb849e093412893eaabcf0d5c41e88391162201446c88ed02ea13d438955e58d1a0d9447255e38f762394113815129ba55dc4c983d32bc3546c547480190022192aefc7a502d2577c6bf840124ee09341288362abbf1a4434a87a5080a55f493b824d06c5264e4c98303061229caaeec37b2a8d576e23786acabb30ec491d4cf3845212942df48d7843e0efc46b8cf32b25568e37887b10da6568aaebc19b0fd157562d4872f0de24ab43ad55cd843657341f555d38b1615b2ae8c3ab041607d435655c58d0e1e7c19095c4ab9f04e411283bf0b0e235cae6c84d109e548e401880f2a45572e0a886f124915726100851e811303342ce944f034606840448e5ea73f0c849cf55c7a4a6096c024810aab7306941e495b8ab8b56e41d2951d835a0aa2409d51d102515762c2855d115a16eaae1c20f0219570633286acab0f12ccac355bfab1a04f2adec797078656e4addc1ff07e556e6343879f074e0ea412883210552009c96155b782a255daadac20f021d1a662fa8698ab67151ca1f55b1844e3912ad7c1392491567636981392b3956b632a867aab5704e4ad255a9834a0f2418c83a6ab4f197c6a555a5843616ec45688ab1006202ca91d52302e9222e29b943909f6222c44855a3a8c61cbc1dc88e90eb556862d3925f0e5a567e44f88e6ab3b40243528ff28e2b1efc36985812b261c543c586a10ead1a3e349868eab371a6ca93d527271d5666ac688acab2f0c841d35595827a123aac9c7b10da61c4aac8c5992601493e3d587a9023e053290ac15b249d373690a8dccab1f026c921558d91b64f3c366941eab170d143bd432784ca0d8c46983271b5d5626026814cab0f1b343655585813609940b488d306c60c9c6d7810aab071014200851a81eb054407a8fc39c623f0ca46558188e2042aabfc31d063249dc013934eaafb094420286c90bfd3fc609c8ff0aaf7162c2b453cf8de605643cf87a5112620ec9e75579864e0e9aabbc535044e04e497992beaaeb08040875561849e093446954c5aac25312ab9c1650a4155861459560a79f141c9e784b306261b2aab0c27d217d1c668e6828b20f91c5638c87870e2953beab08bee8b9b08e42e654e3a9de538aaa8d55105ea2fa2ab8c0f1042d55be2c8856eaadb01dc21b556baad60c041788a80aad72e5417a8a70aad30264085556784be3eb22e6c5490b990e2629083890a35559605982a8aabf557c17982f11775557e5f782ff172d53be163955ea16b42d4a77554b844e0544aa555638e5a066c3ad9335a66a070aab0c6d317d9451689391452242429c0f6882524f5557e87982af20d92bae56d82f115d5556eaaf82f12ab5557e5f482ff172154961de88d6973b) (ReplayFast.packedGroup 6 0x4d44425848905ca03643469543193e316c17f8bcd01361ef4ab0868d145a49dc34887a529be0894071810f064e08bc6128b7f02a20eec09c8c3c909709ac24482e501b21a34a80884b0cb922561dd81390afa5732426c01b01d64d3a425c68d0f2e212c18287bd0a6e08942cb927114b617141dd81390a7a0fac556884d02a65252425c68d0f2e2a6411185370b2e49c49928b630b8a07fc09c853d18a2054c0ba87ff111e50e4259920b2575197662d8305156d09ae172868d0cba212c547868d0f2e0b94244865d1096225417f943f2b1e149429e924328562f1403d826a912b1a34631868d18c219f43cb879f0d2e1ec462385a9047a038ca1f85250a7a04342e586d318a2119c377941f11be236444b9463287230bc25994812575212e32e868d09120b943cb9501112a0c1455f82252a4a212c467884d11b60ef43de85370da6573cac9941f14b61e2c55682330eb614f42b985c8912b19743cb92710d1a12241728c6311ca54045b18367159a305232ec48905ca036434686912a861e9464f8a2d1456328462d87b124ee0ef418282ff044a2adc5e683eb109a236c3d894df0da6564ca0f86f11916561461244898cba12249a895430912558418382e501b227c493b8c5d06062ed432e86910f4a14dc071809b064e042c0878c13019a0314065821903fe23e412e934f12c62b42244c2e5060e0c24a5680d9152e19743cb848924e2294a244c307061214dcaa1868d2bea57c493b87b911ca1e9410d81390912529436686c32b964dcc5428a9304ca5512244c30706121a3447295432bea57c493b8697091121dea43871689131e5c2cb85c50a7a2a4c99281ff02722a4424486a510ee2a542be84b520064b048de4877a64a07fc2cb879f0f2e482c9e5856f0d821314230877d1bca475c1a48ac889132a4c09c8489152a15f425a8fed25824692244c79f0cfa482c9e5856f0966131421e84612872475c44a843710ee122232ec30706060b9406c8797131e1974ac88bb5045e038c9fd465d85ca0c1c184898f01b2197454b4af9876e05bc5454a8fab1e50ea4c7c0d905ca0c0c183898f151e2be4ac78bba95f303641728303060e263c54780e30f2e2be41d6958f0cd24af46bb4af985ca550c34695ad131e03641818307151e19a43cb8af92b1e4f2257cd1df22612a3e62e8b6118be086c1e0853702721b4c2c392fd11de548c478498f86120c1c17280d9295a2a5c54e8a5304360f0429b81390da6161c97e88ef11e2223440784fb038612cc0cc819b15162a542c5944885cb5044172868d26aa263c172c68d05ca50441bb88008e6f1e5cac842e5aa42504417280d90d1a2a3c98d8736951f0b9406c868d15f20d945474acd8f622b32547d26d075a20cca2185250a7a15cc2c58c1f06ee0f0c54789931876086c3d881390da61d6c70e817495f31a3439b4af3858e0b1478c4acd843614dc09c86d32b950b96a0882e49053086c9a047158e5a4ab2172c37705c919763cb927085cb1ee4184830301b21a3434b867d266246a42d4926d075a0d9453083d1079e0f0c37889932a36298ca31866911d2161ca2d426b82a6545207ac04f240d036634680d901c603d41358b2510522bfc17f8add0136043c11782e5159a0eec2c1923a84d703d406c80e30d1a20a41358c6128761f0c04d8367184e0544087822f2aee2e0a135c82901ea0364aba826b01360e2c18e95430d1a14e404d809304b6022c03d80e30bf617e42d986970f561e7c3d487a515e6041406680c5005a0574a0c8d9f06c61b2c32e82e10dba56b42cf871495ef10c42394af38f76038c346810d045e2bcc17f8cdc95e71eec5db8b39077618f2135c0d92aea09ac071810b018a032c4b1810f03fe1e7c579833d0522547a579c0e3021603140658963021e1e942d9879f15ee0d0436582990216032c06285fb0bf21a5434b82e104ce2bcc0164af792c607fc2fd85f90f3e0e9c9a78267005a2bdc360812506a12bde10081ff0f3e1e9436583470261258e2fd85f906460c849ec802c84d720a41c5882901ea14e406c80e32aea16cc3d2831d021e08041b182e104d6038c087822f02161a342fd85f90d2a1a5c3cf87a5018a032c016896306821b2c579c4c3293a153c21c4963aa86494c4b189678dba1caa4b1d5432b5a258c16582c3056240c24b1d4fb286e0b1c48dc2b5203d1fee8f2927c8e2b11cc21890b481eb0364181830701ea1c5456f934316011cae3cf87970ef611c43be4715860e20a407a87a50d2255d406c868d2876246c60b809b01c647f45b281510f7e55da0b7c3c912c503d606c830301ea0c1c4148ad701361a5c57b84a30e2a2bcc3df80e32aea17ec2fc872b01122b1429982210de20f742d1879f0cfa16fc45688a92b1a22ec57c810f03fe1fec57d873502de2bd23fdc4bf0b2215b2395caf316060d5c8fe8ac486af0884a6e40f58e2a1efc183830301b2038c2d986970a7220a407a86a509465434608809b291a043c46f822f11624afc5ad416f86422b4207ac0d905ae1a5c0798303060e1c544148f45044e1efcaba85fb0bf21e7c3cb83570dba022407a8b4f0c7a0eb4164877d0ae655dc09c816f25e103d611387fb115a236c29c87bf01e902261ea80888c7b55dc0f9862086af026c3df830701c61ad434686912a861e7c33e95ad0c7a0eb416582c30562)) (q (ReplayFast.packedGroup 6 0xbcc1ef80d911f2557c62585a901ba04e41b38c1902a205d43ff87e90336162c62c4a61864253ca47cc1c305e6550c06c83270436071c0b994590ae61ec4530823d0d0e4fdc178858b11f229dc0e38173047a036434393f7036a550c73b86e72586092c014814d107d29de3d8821b13da04e4369956291f329f456688f894c34db40cc888b108a0b3498148f9974a0d9c6074651880a100c4f6948113a905ceaa180d903860bcc328832702e51d86127825113d653cc4e943278d0e1a241d683b5078227f44fd8c312b8a17fa0b9c1c70ca2086c0e182f301b2550c3cf817318be27bc4f8955b0f62161c36992c30272558c62a9373189e12fc04d86ad021611c453041738a721eec10d8139257e160c31088ad115607cc401880b02e61d840e441c3838e070c06c82e5064e2d2460487972b2223e49ab94d08ec301ec911432783860b9406c87611816071c9a882e501b2070c1938c088ec30f0417280d9038630243d8821b038e1e5c2c38b8302721b4c5f5956315f62ff42c59300838729dc0e1940d038d070e57381c714ee03646068761271a0eb410d858702722cfc602945928ae162c5ff819b0386202444e925f0a7a2fe259fc1390b0e1ed429a95a495cf29dc57d931b038e29dc57d94570a4a51642b9938d075a03649b1858b15ce2d345a287b10da61cb43ad88ef11b6564c3788365167d2b9e0e38a7715f651649c6833f0b160d042b9823b01b21a1c9fb83ad2a8656f419e832d15ce550c5a3883f096626ec4dc8e02968f066410d8139107e070c60088090e6a22742af4ae7907e2f8253bd34d038e036453b955515ce4d5c5a54ae7981a2fb45738c0528ae1494ae74ae78a6a573a564c2012b8529de53b81c701b22b24a2c93630ae6162c5a68b43168a1ec411283bd2a4a1b4c39694749593071c53b80d9168e2b9c564955e968f071c06c8b4726ae556a57cd35712f52b9e53b80d92a862b9c1de955295cf1e7c4d089a329de2d0c9618a8302de2f72541c72f076e4b1253bc1c701b209ac53b945928ae14942b9858b15062fbc6008ad38f7a2252541c3c10f62086c09c86d31706558c5f34a7d8f3e1e5c19095d094ef2fa45c18c0694c311a42b441c781b2071c5288a6105ea0bc41bb8a3c901b16149b6888b108a0b34407880c94c303640e38a3f06022b4c1bb8a51aa9a0bd41828ae691bf575c3ff488b87824db4425c09128b5071e06c88df038e212c5304761aa322d2a0e3d5430f3e1e5c71f8a810ec20bd41798a9d123a24643d892c3038e2a5c9b18a530782086c09c85870da6558c54a858b0b9607fc2b684bf0966222c54941c7aa860bd417989191c7e24749618a9d0f3e089c29c81c714a62be42c086d327b61cbcadc8a8a838f14e411387b1078216142dd88ab1016233c09c86d3038e0b3473c47619c7e2a043b08a7715060ef4aa98a7d26c629445c1c5372b9d1d8671f8a81060a2fbc3d88b8317d24d8c5a183c1017e1ab43328bef29de04e42c3876097072a0433e8e3f0d160c145f18bef0f6214e467988a91156202caa185a92a8e2e0c5a195b917ba518c378836717b12e0e11183c1017e161409c81c891bf036446f934d1c7d2a065c18a81060a2fb25c1c2f505e62a6a46fc0d911be29861bb956a91bf4c6c57d484b81b2212c17882f506ca1e5c1bb94d314c23d3c5668a4e90972bec06c953d26c60ddc06c8afb2a7a49b4aa1884b2b7a0d0419f833d091220fc46f4afb8ca2503447c82f505e22e0c32888f907a60bd4178826b15f52d062d194971295194647c82f10cfa2d04328868b17124e341bb8b9d17a12e2617a82f117070ddc5364651968223e417882e50ca12d0647c82f10f2e089c1358f4f06ca0ddc59594dd16792bee1bb8a4e957f3d3c1bb8b38951f15e40cd91d8820f1eac3d482a9015e037c10b8107029e01ec0bc498f880a512451448f981b2263c1e9940d06ee212c13588f8931f0b9406c95430cfa263c5478abf2a3256f41b28377167e2d345a38b2916820f7437887b10b46089c29c955895934d5c5a64abf8f2e08ec1f983cf16912a3e06c836504d6301c5668bda931f0b9406c8797131e2a3ca8c837710952a3e7a78b48931f0d94aa1867d043654f434595bd131e29f46038bf117b62f7c3d8872f0b52035c1ee9556931f0ddc4c74a758b0a4c5c969498f8a721eec10d898f14be2a0c2ae8a74931f0c045cb8b8d170e2e242c280d707ba539a47cca7d06022e4246fcb9706022a0a425ca5106022ca2193cc0304d71eec13542e581b2566c172935101b20c9c17b830705ca566c4258b43060e0bdc4d189a10d360224a68484b81b20c9c17b830717d22fb43dc826a864f0b9406c940d2b350b9606c82f706060b945ca837728c90b9619382f701b20c1c3cb959b05ca2fbc98095910ae6162ca778b4317ce086c1e081392816066c99a44898cbe0a9a193c2e524da1e5c06c959b2b220d0419f837705ee0c0c5cb959d16510b9606c959b05ee0c1c1728be917de1a6ca68809b05ee0c1c3dc810b019a2d0c1e0863c85cb0bdc18182e506ee2e42172d59b0f2e08ec1f983ad05ee0c0c1bb9553172d09ae29c82270b0618f409c92bf2aee0b2445581f31016070206cc68d01b20b94135832715fe2c7c18282ff1492563c56e432784d60b9406c8303060e0c2456b8afd2b1e2902135c26b1096) (q (ReplayFast.packedGroup 6 0x36b2603c03528992e86461803724b5259e1288ba084b3026c085809b180e032c062896718765584071825892c70ccc3bd42598d22305c236825912c530ee4b38c17053211b41b3956d02e530c601a8086984f3bec8a19049223e309601b8e75269632f260cd4ff058e3df416294fe84b30964565c6e50c450d5e5658356982f1e7c3cb94a8980b092c12b802c91f353d429b8c0486af23e41ab4c139ec2438c15c904898231eac3d4816925da35fa5abc3bb075e2d5a607c2590c4530367fb84df1fb52f9e57f813916c5259e5f380e32ac219e432a809b021611bc06280cb12c71a5c34a879f0f4a10dc21d840124ee1b744b3896307961b2c6d7850b2939302ea0c86ca97cf0df433b93510caa026c085846f06fe2f9a603c33d068a1caa602c53315f9300609c8dba97cf10dc21d8be70a9d2ffe0d9821697fb4b24a8e928a97f310041ff8434959723e4112821f15952d565fc83b3077e2d525fccc3f07622e025f6c72f03322fae99a875c97cf18c4a9d4be18da614cc2c093da97bf054ca9b941e97b7161c9884bd98f6214e491a484b90964daa5ebd2b50bfd2f067d782d91f752eb623793529747089410d8a52974304ac0164b9d8a864ed25c4c12f09992d3e0ff85ca969b1ef43dc8a98969708cc3594a7b969a2d2c53d4b4d969a0bf417c8c50969b2f941878bf696972a4c17d8aac968f2d1c5a58c6105f230225a5d1db251d2d1e5a38abc96932d24a4f8a4105f628fa5a4caff14920be45764b47a3b62a6a5a2c16d1a452cfe79d82d91e8d2cc618e86ca965b16149d3412b8f561ea4093812a962708f49874afba7ea2122578c7c107d52bbe3de83ea85cb10041724aeb96c230b41dc8c5e95d304940a64ae799222ba45738b1e95d314e42988c8a95cf14b45894ae58c6210a2571cae30d4a1a847824ae39e061a8c78442e588060b94561c0e509352afe3dd87bd18b529f6a6586a50d46472a47cc22b11f129de62d94611849298608c87da91f308841138ac49117430416c90fa908b43dc16c90bc8b9308f42e4483f8402528a3b0d5832ae51cde10095b48d334f8c96d435795fa086c5b043278c1a2342172c5ef0d3105ce3d5879f0f521e5c0b940d98f561ea4064c0ad0156085a044c0c901b20224172868d06470de447242e58192036404483792a8d032604480d901320324974837929a109ae32f82a881930224ab4823501320324344810f01c21ab423781c9886e10ec2a18428838f02dc10b41c38a864f7a0b9d29104f1041e16390e281b30df4044c0d90112041c0b98f1b27b905ce06c8089020e0ddc3f74107838e05cc04480d9020e55749c694590ae6070c345867d2a320f0ca06836503922ba45788ac315ca2b8c2d495a2839357041788ac115aa2b843d8888a82e70364044810715d6070c0e387bb2aba4e34a8c83c3281a0d940b98af115860d5c57141c395de0bc456f417385e22b0456a880d15c1041e06c81c72a86041c04d8e2f021610ec21b80cb018a153c20087970a1610940b9824b258600b419183451c0505ce1b38db6820f071ca2c809b2b021ab2044c1c701b21e5c17281c305e205cc04494d117a608ec1f98abf0786503419e833f0682122441f8bd4811305cc0e182f305ca071c1bb89f313ea072404481c7039205cc0e182f305ca03641bb8c6118c61ec4117879f0a6e1b4c39b8c5b044e160454185bb185e22b40d283c9280e200c32f81068393070c0e3837702e60bcc1728c6116c607241358c5a83930bcc3cb837716c607249a88c62839304e410d87b107821b4c2c395632602162c62b417381b205cc0e483272a325552193c1c926ae071a0e4c1730d16070c17981c701b2550c3b0837716ca026c10d81390d5a042c237843b0a4a19dc05e8c65064e161c23881c928b2202c62e88ab0f6a4afa3b0c2f12aaa2cec5e0938d281a0f0c10d836517ae2eac5d0936d0332054468688448ccf3ac481f82b1204d05ce9a681728ca307fc9d2417382e6070c17883df038e194457d93630cce0ddc59e4667a71a51642b9868b0cfa199a343c20b0755199e3d883ad07860ddc1b28b2d16622cac36995d48ca305cc0e182f3038e0364328955f26ae2d9a328c17303860bcc17881c701b2550c328823d0d0e4fdca2b83df0f2e49c429287b10d161e7c33e8b5b165e25944b486d30b524b0c1b38b4f0de21c4c46c88bb28c61cb45a98a6116bd194632883b7075a070c179817305e2071c06c954314fa25944b48b532b8a4b0a328c17303860bcc17881c701b2550c3288a7d16c253545af46518cce070c29b8173038e03643cf93cb273a19441c6829d0ec243741eb822f019a069c7a381e1058a0d24815476181b2070c17882f3038e05cc333879f27964e74328838d11f22b9c9ab858116c119462a882f305e2550c3cf87610ca24b0c5308a7716a52b9e06c86670f3e4f2c9ce817303860bcc17881c72a86153c573838d053a23e486f935707ad2b9e2a8879f0ec219449618a611bf22d4a333c1c702e6070c17982f101b2550c333859f14fb56e453bd35711f3556c5d286d31505199e2c9955316c105ce0e3817328ae1494a2c8573047a036434393f7038623e49c6833f14ee0eb417883c306ee0d9419e8bad174604e414e81511f220b143334a77a71a0d0419e883e91f3071c0b994570a4a516410d868b0386) (ReplayFast.packedGroup 6 0x15ec3ab414b8286052c96f46f7874e04c43a38743098d1bd637b86f50bfd3f1e37c8fc3883a48dc7ddc20f093d3d663e986b08a13054c29885088b7f1efc11484a90b7d021e36c8dac810b1be42904001810e00040424f098a421d8406391e2828b05145c98a6f05f22eda5c5c65908b9068e31a87ac828b051418782fb14bd05165c582fd14c904fe0a2813f07ce4b7c10b81a326b93796a2f802d25be01ac17642e585ca45b46f242ef849a0bba782c57b096a46fa77fd2bb18c6535c36991be995b185c656867a9dc3100c1ff85f50bce19ec2394ed78d82131a55ec30515790b96172917a9d6352b46304e1d8b3208cc2a485c69a4717842f5867a989715ec36992b6987f08741e080bf2a6530ee32b867a8487090c03f454b8472152c615c7cf0d6530a63e686b0982f033490c4b5b80c61a84301828f2a7d12e61fe844910e61f9c00784b91031197e200865e96ab2d6c61583b918952bae5aa8aea98270b8413a4c0b8f7e1ed46314b5f8b0615d45af4b7b8b0615d45bd4b358b062cd247fc57511fd2fce30a8e1c978707646914ba384462e8a55fc7b9157d0d6639e8358975b1a149a34b9b8f9e56ca0b7c74302dd165639e8594973318e47704b338e8a4932595c3cd27e515562d2855492c710048fa4837849220da32fc6310bfd0e863dd85ba817701240e5406981761ab4034416985aa304a05dc67700d33ac40348697017609643cf87970ef60f44a6840698cbe01a404c80bb182e09643d283a102d230ec4b1846d281a2b245cc49638f4a197c034816918760e843cb80990176305c12c879f0ef60f445cd846d159105a605d87a50cbe30ec1d080690116026412c940d17360e2c0b48ae508651f0650c84b514490b5616a87c08cbf1e7c3cb80bb01121b843bd83cb04b201a43d4836b11f60dec2188b2b0cbe258a595c79f0f2e1ea447d8b2b28961e7c3cb87a911f6258a595c0e30729258e46994d085ab0b5415f82d11e3d1f063e08f2105763d023e0c2d312c51b7688c86dd06a2410a3d5c17f042d1b965e78bc30a622b6a05dc0bb0f4a30ec04446dda272427c1409042891349fc23a427580d609d205dd40d01750d4630a8bf281774d4405d42bd9e3a0af480542e5a382138480440bb80d2064c12c87a5074202ec3708b2a817702ec12c94d082574bc456b40bb81760dac2a08709074201a40958eb5085e024c21881930a4a09640719561021a08bc16b879f0f2e072c1728331065a132c3be85730cf21644af6927706420d4418182ff16c630bc95d8be7076a3f1a1a8c7c106a23b5c16182c90d4a3cc21a8d1451eb20b1482084df20710b960e592ef15a24d3c93f8023029a0d443bb847481770e84034812b15923ad4049808b032609643cf87970f4a0e2c614836304a20cb418d877d0dba0b94a23802d0912119405d46dd81c6094433c957e874301a412c879f0f521e5c47d835d86d602220e5c61b04b504ae034940d04b24aa40828103008a064c3cb81cb0a8e172c993858d07161ddc3b8924f02560d441ae80d8839709640348103020a5034045842f0dba064c372854106d6072c104816b024e2b441ca94d0839701a408281030dca1b8412c940d011610bc36e92a903265344034810501b21eac08187a9042e011412c92ef072a52e41d081ca8dcb09640348103020a5034045842f0dba064c1c586e502d22eb2372c7a507162cac3cf879706c60cb418e8b330ef91b76954804503261eac3cf87a90f2e093447d8633297609d41ad836b042e036436e85cb264e16343bb877102551b761b592a90dba302c0e5c3510396493a36ec6e50dba577c2a74c0b8ee619e460584051e1130461e8938c97370e2c1b5879f0f2e1e945cc8363065a1dea5ccceff07152e262978c5096670e2c3d28f051e12153c6088b8896570ccc78247c186ae1f0456d8ac115ae2b541d893768f832cac5da8b37179a30fc3e04b2b8b7222b45958b9b279e2ec2595d3770f862cac0a893cf2aee2cca595cb9907622caa7a5cf4b15be14b456c4f4b8a724aba7a2c52f17893bf62958bc28f831f0477e4f09871635fc2a74f05871655142a742cf859e3d2a781c60900c6301a77fc33306c53bf609c95cc97fb1e7c3cb833d2b15197e3cf87970cbd258e16082d5203d197e32f84890796258c5fe4ee98a1604c276bcbb707762ce276ac0a928ed3b4e16782b71e6d3b46819902109be40a2034c06902152cd62ba8b349ab71fc401880611ab51f9603287e480d34d340348eb18dc2022248bd0171dd23b5a034ceb1182e01a4a0682590f3e1e5c3bd83cb29a21a4407183951b5e11b448b843a9d630964a06808929a21b84071872b08de0f2c1ca836b1cf31e8c21b4e7786b60d42605c7ab0f3e1ea43d2802d181649da48bc633086e245ca594e1d8c1a181c842460f8c12183c30a917884eb18cc13a4e038502010c9be49178d2e18cc126879f0f4a1004a4e87a324ee142c18e89169bf314642b84dbb850e441a6dbcdb71da23b4c26f8ed49b6f36dc27b84e11e0d36de77f84e31df9367e13f95309a4701345744d0d9a1a3be476d82811dcd34366869047050e4032686c27f051a428a66ec4b502723fa265ec2f3171932465d483b116712ffe1468c0682571eac3d4924f06a204ac1c5831906ba2ffa61fcbb5166e0ec45d34c3d87160cb4aa24c3b8dc2)))) (q (q (ReplayFast.packedGroup 6 0x21fc4314ead81f212b2726c43d1c9931fe30285a90b463ab42d485a50b46000c2238c7f10d5061601e8417030a102232cc4eb09ee137c32c4eb79a1232bc2178d1a99d3343c72d8e531996395c6748d488cb317cc32c8e531c5a395c9468d48889b16a42d280a90ca61132750c5a90b4a169c2d18c83083a31c2748c0c32a5539ae34f85a90b4612ac442882310352c2e2d485a3161612ac43e886a9bdb1f3437c87249a7736ac71b4d2b8b52168c23184ab1cae21ec42f8b0a981f36ac431887f0b52168c25545658c5636ac38787dd1a75016e205805a8897217c225405b8aca016c6958c0f08ca382a607c61b1af6303c70f4d2b8aca016c2d485a31c4a34ac735887b1bd939ae42f8b0b1b1f119c7054d2b80b6340c1668e248acb016c70f805b0aca0012692c4db09ea38449468d408acb38642b284e71c29159670c856509b6384267ac86119df36ac7034c0f8b5216942d186a5095621ec441885f118e11142ea88cc8acb179470c85651c4a186c6bd84f51a824a34703862b1b561f7446088cc8acb16a42d1869f09b612ac708887b0fba36ac70384f509ce35049468e1480b7001402d8565181e33bc02084f10bca3aa46aa812109d621ec74a87dd1b5638ec26f928d1d0533be60786010812215c43e812109e23aa2090c5a90b460482607c61b0b52168c750862399f213c46cb456580b600142f286010b52168c6078565007a13ac26f840910aa215c3ee885f10fa36ac20b84ab0d3e33bc30d8d8f1b02361c3118d9299df3a2c7238e671d3a188e2b1850b098d159600284df000a016c607856508e2188a655c8630fba21b442a844700061022311c00500b6303c2b28573195636ac27584f70c4532ae30085a90b4a168c43187dd10fe21b442a84ab08121a7c00184471c99188e2f285a90b46188c255869f1d16357474e928d1c8d188e2f286010b52169443d887d10be215c2048003088e188c69584671ca64a3471645658bca16a42d18cf50c3634b434f84ab10f61f746d584f709d6137c2b24c0f80b62f5e3528886882f16a42d28bd680b7001402d84168c47119c6a445659a2e33bc684928d1a35105e66f8e290c02137c74385e503a24a8c27b8d5883a316a42d285631cc2230c42a885f1616111c75980a508e2349202dc0050bca168402d84170cca32ac311804909d613c427b84df1d323a946ac8e8703124a8c5748565181e07449d44d2b89d613c474a8e7f1a56395a720c85710fa37b635184aa882f37b420b4e2989e23a926cec27b06a1105e759861b1b39016e0798e2900b601b42d485a70b4612b443d87dd082e3902714c0f30c0216a42d18e2920061022726cea91a5a119c7334e29808200f401785e90bce16846558d251ab20414081811f018a00b26e5c1051ba1369e058802c9ac302bc0164d3189e213dc71d8d4519d306245e14005a3b638a42d485a51d2221ec002885f19d234c46b08bd71cd535862308ebb05a6015c6d34ce988de3aec58584631cd52c2e2d485a50c9e1112002c27b1d6e39346748885104600146e582911036369a002ceb71106231c44287f5000a35847268ce90066476c71480610c5a020467180f9161547f604087f511094796431887f23bb03fc2564e4d9d6e3a4443d87dd23b638a46d5842d1c9936ae2d485a71b553a467488eb6a3b700146b080410b52168c75b86071d5b1024750c85718ff21f463f4bd7814a111a002c0051d6d048634f84aa800b001471481211cd62f5c43d8e918b52168c63fc6a509552f5e2d485a510be1114223864f014a2c2e75d846f1a6104860028e2908be048222ac125005904868ed8ead000a38a402a83ff0b52169c2d191dd08ae11542278121140631a40b28b0b1d42134474884bf16df0ffc2058bd696173aec0028e290b52169c2d18eb70d3e10c421584ab19d2393443d87dd0835048675d8ead000a38a402a91e51d6e1a7c2a491e50a4a04cc3c785a903e207ec3c4812126d249c458587cf249231fa090cae9029a04842b6920b0f261e7c3548b6f0b0e32028f2c5c5238238142e3879315d24c128eecead000a38a402a91e523ba3a848e08e0515d2134474851dda3ca16a42d285a723ba47d629e8c66a3bb476c75d8eb70d3e47942d285a70a7a477464251e5a3b63aec2d285a31d6e1a7c3568c94a3c71f4c2e251dd8fa6484a8edc00508c238a2462c87f1189400e42c84ac800b00146d38ded8b52168c67c888710ae21f418484ac910f16a42d19002800b16a42d285a70b46092c02991dd1a623adc30391db19d21a94255887b10fa1f7442f888710ae1024001800523ee111c7268e6b080201b4058802d024a048c7488ded0d7612f28eec03d0b52168c07d84ad10fa215c9de8eb6a3b716a42d180ff095a21f442b8e751d6d0c5635d83148897193c22545458a8a0212409c7bf0b79045e1159306822b045c08a811910251bee1f286fb0f5947663468c28a38308e42e351bd87aa1e027a6d4e1058a0abc7a651a9a3ba09e28b6c7d525ed45163808520a20f0e7c9f450178d1a483c80b82e8a1f70d843d648f5844601f447a50f785d2480c07582768d8b1b1c36287aca17b136c827503389e213dc7cf501781ce0aaa801ccf910b212aa1ccc09107313fc63d8872f26d602443ad485990fe21627f6c6bf0d7a1eb20e2c21d078202fc0e24fdb8e5a) (q (ReplayFast.packedGroup 6 0xd646438b0f0da632249938b73027216221acc53d037e00141ac8db50b52169c22243598f920d622eac053000a10bc20d8e1f03a2337a058c5a90b4a02c21acc58d169e0d62256c7410e8a17fa226c68b105906fe2d485a70b46113422784ad18d206fc2a38c6c837f06fc0298ea5089a113c2568525000a169c2d185a918d21b4c27a8c6f288a162458244ad895a113422785a90b4614f42b2c54118f512b6226844f037e014c002853d1d4a16a42d185430da613c426d84f50aca31f2226c1bf089a14f425645898f1e07c40fd878910ed12b60df844d0a8606fc0298ea50b4a168c2568c97000a1b4c27884db09ea32642b2ce1f1d0e3564230840d237a2ba229dc0e5093d12b60df8541089b169c2d285a31906510c626852500a600142268c870b4a168c2d38c830f1e07ec3c486d3191251149938b0f16e604e46e68716889b16942d185a70a8e320a0dfc0050b4a169c2d181bf089a320c2cb8c890da6151c643444d8b52169c2d1858b089e31a2222cc6d0da631ba20dc42b0836387a0dfc1bf088a149402980050b4a07c40fd85a30a7a13dc2a18541162e325c0ba878f0f12485a222c053000a06fc2b1841b89be3a1a0dfc05308be387a090c01700520532058cc750da631da029c12100a6001420d80b1037e340c6c7869f161506fe166841a824306fc215812080a706fc090842b000a106c0588e19000a106c058874f037e048434f860500b616a42d184ab110a21f4441842f1046232c4638cbf103619ac6bd84f50baa3504322805304f6096a0dfc005083602c434f85a90b4606fc2268e06837f106c34f8b0b088a048400285a90b4a168c21884ab10f622043ee88a51b5638ec6628e2d0e9e13d473584630b1235146c08d09037e0d246fb4445800a106c058869f161614ec20d869f181d0486002841b01621a7c2d485a302422c2c25684450a7611366d5844d10c514ee703845f1c5912b634f85a90b4612ac43d87dd1b56139c71b44458c0a3a542b28e3a8243001420d80b1024214ec256844509b6139c73f453b9c2a135470844ad8242106c34f8b0b095a117c72b44ad88361a7c585800509aa117c729444d90fe12aa222ce9509aa3a0a090c005083602c434f86050b52168c090870f095621f444188cb118e190c32584e70baa09ec3358751088a10b402b844d19b239ac6cb444d800a181420d869f024216a42d184ab10fa232c3878883118e190c2ea864b04f602c4585866b0ea2111402b846d08be361c1698d0e888b13bc6a0833f1be504860908005083602c470a869f1616395c801845f1d290486002841b01623854200869f0b52169c2d18055024a10b466a8b0b1a5639ac72b8d1b1b260b0407c824b1bba198c05c802d084a10841548057153e563c63440b18d3e18140908887161613ac43d887d0fba215c6d584f724c6230c27884df005e00f475b8ce9080602c42228d931c6e354466a844d1cfd111626f84f11186111425684671d0512b6058840309e2230c27b84670c46355466c844d84960494036802c888b137c7198d311989106e00286050836111471284eb1d3a13c427b84df1d523574745844d0a16391c6d587dd10de21547338409007a3932226c1250b4e168c26485630b16164423b8c8f178615343698c8c888b1964238841b0a76226c70c84691c1600142d485a5089a19342f984451a4a33d4435444d883614ec32c889b000a11c470c84db1c2213d46a0812508d2382c02d85a90b4647946ea844d10d6218443e8dab095a12ac70380f30d363494285867b0d8e13242ca93cb276d226e2348471000a13c463f8e5a90df16a42d28caa8cb314ec20d80050c0a16a42d2886f08ea32bc32c889b1b56218c3ee886d10aa1024001803d088e343a32cc0050c0a137c66585250b52168c207850b0cb21a6c255887d10ae1024461803d1d6d1966002860509be332c63f800509ee016c32c8d490cf604942c884c89997345c0c28e52995f340c705841710d6218443e8ead197e10bc677489b9a120614716486f8a76106c002846510de386426d8e1109ea35040928d030b52169c2d180fb095a21ec3ee8dab1c0e142c94684c90bda113c2178a9f18d208f40848071085121be30284f11a3e00f4204885510ae1f7443e8dab244610bc71d453b88360014665853b08ca339470a84f11d2914ee30285a70b4611d4657870f09d6340c705841710de21ac44d886110fa14ec6d58ead09de13540b68e07197e3504708804715d2164c2cc8ea0999711c42348ccb19cb13ac2738e189997385463f8e56995f385468d81851cad106e6968ce508de118420d8d1b1cae105c435886110fa3ab466a842d1a75106e657887b0fba217c66584170835332e21885a72416332a657c43123ba21ac430841b1d5a10ac6d58cc4883710c42d38caf083610ac68451dd88624772911cd1f1d5a33628eed1dd1d5a105c66551dd8b52168c8ee8caea417106c2158e2c9d5b16a42d18eaca3cb16a42d285a70b4636bc6a59313240a319c29e8c7099cb34b474e85a90b4610c4672842b1c8e47946d54d2d800a16a42d1920b09ce3aa4236845f1a5a399c20b886b10c221f46d584ad1c8e03e42168ce4a41711bc2358461000a16a42d184e71a3e396c20b886b10c221f46d584ad1c7603e42168cd8a3b735542778e94a007139c27a8d509d77) (ReplayFast.packedGroup 6 0x320c3c681f703e2322c64786cd089e4c543118c370d820ee437383890c3a1dd202dc0530b4e168c1098c8f0b4a320c0908709000a1b343c7878d03e21e242b981670cca520c3ab86b50d7e1b0447788e911b621040e88b75089e11ac23885710c9a082c61b92f907724cdc5f683971916016c27684e10e22394c31f818483a31afc2d285a30b4e07420b3c0530b4e168c1098c8f0b4a320c00286cd0f1a07dc0f882fb0c3a484c6458573089e164c23b8b75017a0e241d683b9186e06c432684cb02cd0e269e1927485f715cc0908709000a084c02985a70b46323c2d28c830d9a1b9c360844f2632164c3268bf516ea30dc1dc829d1fe1084e2d285a30b4e014c64180050b2216942d185a719061cf4227859b0d82188a0b3c747074d048609085a700a6168c0b38741162107468fc8c8282cf014c0908dc3000a169c2d1816716ea284c50a85a519061b8c36d868f1426285422791f90932107c25641678b4e168c366878d03ee07c43c486e1191e02c61e080b08243014c2d285a7024217146da85890b2e3222090c5a50b4e151c6da8c8681db0efc058405380a6080c10780ed02ce04842d285a3192e1be42a0923682cf03b4029820f000a1e3c2d281f103f61e242d181671442287c20e8389042614940e842138b461694002805301da059c20e80ef17f6039455882130406082c2d084170a864b5c17d8e5123523084a338dbf28a6097c04e8bc8882f0014366878f0b4a07c40fd87890b462c5c07f949a87131b3430e8433086e14942a1807b29362c5a0dfc6170d51059e0298203024314f435940ed81da113c9d540ed80a6083c3d284970a4215043d28053041e125c29184c1000a1b0420284950cb203b4074820b290648a409086e7005a187423b8045086d04862f485fb0dcd02c62c393b917b5014e0298541083a022424f405b8b4a169c7058e111a06047425e8889082d014e0028053275a016c360841d05f5016e3d2841d0711014e8f7879f00a608242278df90935014e3d29236800b06fc0588167272e10840b380b1037e014c02d80050f2a1e4cac18493238238142e381ff040215bc2b692b50a4210942a2845b02421b5a249c0b10b16059a222c7970f2a3f0a210c167016216a42d38421088a1f3c6da8c6c888b06fc0b39397016110860b380b1037e00142d485a708421b4c22285c50d66163410191ef18dd111600286d302ce02c42d485a70f921112210c167016206fc3cb939682cf06fc029800502ce1a4c002805b037e02c4249851700a6108436bce9909de3562210c44f07fe169c2d18055024a1b5c32c841d0842284c01684ad27951b5e02a85a70b4616442c98ae90dae323c36987418702370a36bc41d173a1e9424c4693800a014c36b81bf00a63a6228bc4930162107c349844f0931124e2d485a300a606fc05885170926001474c8e6109ce3a9423585911d6631f43348b0a8daf135474341ab835600b2249c517092616a42d18a051406169c63480b1037e014c02d80051d3210e426a842508463a1c22dc4c1097e158c2ff845b005a015480191da8a8b151427584e709aa38642b18e108a8b385426f84f11cfe158c74a4517837e10ec249c00500a606fc058849302cf059c74c44938b52168c2d38c69085a012c74c84e709de13547528d591d0e16442c98ae918fa057c2a286d318f504a610584930ae102c60df85a90b4a169c2d181290162320c6388ea105f7147428d820f0f4a127a058c1bf0b4a169c28b80b119120bec64387cf0b110bee2d385a50a2e02c464486d3000902c628b8129037e014c00282fb0c221074058461198561be4ae44517837e1142094c1bf0b4a169c09485170c22114464446118b4e145c2d28005025206fc2c487cf0da6321a2c4c8330b4e1694626878d0f121714a1f8b4b0ae62aa45b983bf0b12203c478875d061e19943568c848b1316942d39297161e07dc0f88bda8a2f06fc0948053000a0bec20e85170b1202c43e787248b1306fc09484518f92165c2e24359861e31ca17dc5a90b4a0bec1008203047208cc29080850f4a127c63a8b0716d604e429b858885f730ac35987950f2e1f242908fbb0161059e2758e1e825306fc02d80050b4616942d48c711d424ffc5fd85a7190639446108a1f080a398c0e8820f025205940b3849f099a10340b9843523ae011c5e4825f1f5507468a292370f4a1bf424c84510bfd06fe00285a90b4a169c2d181bf06b207446418c71240a2fec308850b0932126c3cb868b040632542a08c970da60bec64c8c5507a20fca308c1bf06b216a42d285a303a231c42d38c831d42159624c849b0f4a106e107852283a306fc02980050aca074420d849909361e7c2eac20b0ae107462b281bf03a212640df856503a219642c885d483a3014c002842b085e387c66f861109e2074475245d58aca0d640df805300b600142d385a30e82323c36b87450856387c2ea8e288e8b1a2c2d385a3191648145fa8ac305fa2aaa3a0c405097e15043478a2f0da628ca335c73d0ae1196624c849b0f3e4ec2311c5690ad61e7c9e2456586b200142d485a70b4631a43118c7d0da61592326c1b12689188e1ac81bf00a6168c2d4859516da169c63485430b4e168c2d48c690a4a2c2409c85410b1231ea2f9c5910ad111166da8c6e86b3151c29e852500a600142d285a70a92))) (q (ReplayFast.packedGroup 6 0x38120c2cc6f0d9a161c07683bf160a152c1c48c6c82cf001435e86c10d7e015428f82092ba503a602a80e902431f242c685c481d3001402a86e70f9e4e5a058c56d0f26171202ac0e9000a1b6c2d485a300a6169c63480e90df20154211816716da04845028a03000a1b343c685a103ee07c43c485ff030a2c2409c8347194a35640588c7d248e1cec32a8c790d3e35720c2c38101d301542d385a30b52014c634842502ce2db45028a030b4a31c400280e903fe06ac0c281af161202540a49452835f16a42d18c7b0d9a1e3c0f881fb0f120282074c5a90b46014c63d81210b4a31c45028a030b4e31a402a8423095a059c5b680050d9a1e3c0f881fb0f1206bc2b6859118fa1b9c35e80e90a86028458440e9a43a49cc0748c1a835f16a42d18053024216946388a051406169c6348055084612b400286c10bfe500c00281210d821b9c2d185a900a616942c88c70835706bc0d54085808a369a02ac5a300a616a40b38b6d0b4e31a400286cd0f1e07c40fd878900aa1b0435e81c30a362c242a0820480ab168c02985a902ce2db40908a051406169c63485a518e200140e8818500aa057c0e180850f2a1b9c96b879d0bfe164433883410efd01562d485a316da1b343c781f103f61e245848055040b31ec050c1390a6e492202ac5a30b52169c6348b0916da280c2d28c710df202140b1813900aa351421c8d59009636ac3b088630142115c43684471a91015602a814c830b169c2d185a918d21b343c781f103f61e240c241d18b46014c2d4816716da169c63480050d9a1e3c0f881fb0f1210cc0c2c5250a82150c63d95af1611059e02985a90b4a168c6388593000a014c2d485a50b4631c42d38c690242059c3c781f103f61e245018a0503a2061459985ff0e02103421182050a423c241a68e00840b280c0c28a05166617fc96b8b0903a21b3429285410dce31ec1ea81e7026649220e8cb33030a118c02880c70b2a0594373854116dd059e0b3800500a616a42d285a318e211f40e88c33040a0f240f342058e8e069c1a6833b074d07462d385a30b52014c6348a03000a169463881850242281459985ff0e02069c3c685a103e21e24137834d03ca513c10282311546311415f8c7d0ed21cf43d6927703a10afe1d980fb19fd09be33286cd03c2079c11883ad0ee6311463e8759042723cc42883ea82cf001402981670cca11cc16385a70b4616a46348a030b4a31c45028b33018e033c0b281a70b4209bc3a3944909820afc109834b06720e9a109cd97042635ea15fc3e3019e031c60b81d725be5594a03426fa4fe0d146cb8d7b1ad60afc6ba81d7042713cc69a41678b4616a40298a03000a169463881850242281459985ff02ce0d142d485a3019e031c2d28c711666069c5028a030b4e31a46d18469264615ac98984c118660aac0168d6b04de0a745f84167800a014c2d485a50b4631c40c281a70242281450185a718d22ccc06380cf0bfe059c2348595264615ac98984c105561b9c016837b04de31140e8c2f317e1059e0298e250c4a169c2d185a918d233e421188551c8e1f7420a4121800a187430f861702423acc7128bd71b4504863518053000a185c2d485a30d5a31e2074cacd1611014e0b3812100a6001407493c70ed61c7c37341298f9a1f1c37340e98252059c02980050c3a185c21d87970f26113c8fc882d08ee039407493ee825307440b380530f2e1e4c002878f0b4e168c292871d278e113c8fc876b093204a42858b750a9e3234647837911ae313a0e8cdb502cd06fe1df838882cf06fc02987970f2a0014366878f0b4a07c40fd87890b4e168c0b38c83083a11145ce849f0a4a2c5c072949b01fe2ac20b3c5a700a61f4c2d28167190a1a8c00282130c2e0742109c0530f9206fc38481210dce00120dfc053037e16942d385a319061f3c64341bf82ce014c3cb80050b4a168c64b871d1f8d059e029853d0889048602987970f2a001436686c30d82059c0df87cf0f921f5c109852502421e3c2d281f10f12169c6448c4d190e0e5c689421380a606fc3eb87c90fa61f3c0b380050d861b343c685a503e21e242d382131912313464382fb238215cc1c483978b4a169c1d683bf07662dcc8f08c3487131d6c9af8aee85f7169c2d28c85190e2c3c29b86a51d31084e02980050d821e5c3ca8120837f059c00286c100a61e5c3ca85a50b4e168c6418121883a04820b3c0050d82014c3cb8793089e04a624c81291059048620d849e80b712b42ff84590add014e029805b037e4c9c0b380530242016c0df8213000a1b341c4879f05f6172c0ff8239082e4f542b686c1250e00a4347861d072d105e3c785a503e207ec3c485a72b5e2c3a1cbc0050c3e0e5a1c4c389037e001430f861d072f185c5654389837e016c98d800500a6016c2d085a705f6172c9808203040a20b424f841f0d6229ec7f692ab25a10bee0df859700b5084e2d285a70a4a14dc35985c50472163458741bf80b649c402d8053037e059a0e8c6a51d6506fe02d8db50242016c02985a50b4e32240df8c4d252e2c3c5668365183906fe5c19297161d059e2d285a71b6a2dca02dc1210e12014c00285a50b4e168c641821300b6059c5ba81850dce187430b844f08e5061635f86c11c41059e2d385a3191e16842c38ca702ce1a2c7f681bf0dcd059e2d385a30b4a) (q (ReplayFast.packedGroup 6 0x1d8412594508a5714aca138a7d0b1211dc05c86110d460acc8804611a2c613b42758fef069e46d22c4cf8b0d463dea295c6ad08ee11f405c852b0132026c6bb9479172642fc16c90f88a57162453f8b930b8a027457685370a5614d46048bf718061f3c37c8611092a1c922c4c78f056640bc87490f909da13ac2c4478f9e7a0b647a4478d8ec210b403684010496012405a802c8f0f10043c387610496012496f478785da1d84024954301120dfc12d45c58b8a46aa3b0d08500da100415a931d205e0114057824f00591d663ac842d0e7610bc3b094c48f0b1e14142828b20311e16842827d218d1d66216842f0eb11df61a290ca8eeb1be428f47598eea1df43ac87848efb1dd43be878586863eaa3bec28522e60d0c2778fdc8eeb1dd43be8285068a45ea3bec34521611dd63ac877509da0d148614775868a0d0c7da4759850a1d623b0c4ed09d61d843ba828b1f1e0d1c80d47758ec23ec41a390c88ec30a1413e8fa1068e421a3acc3430ec20d143ac476189d613dc7fe4759a01213b48e640558f9a01523a7c3c9240d1d16176920f0e83550cad645a18cb6168239dc73b201e0a1482a473b851609f4856471f850a3cc238eca970a5a2a4a380c20305d91b5e5e682f105fe300ca088c5a8d872b7417882ff15da504457f46bfa9e22ada35ec66f0d27100421181630d250c5e35c83168d67181c36846938a3e130c2ff468f807a181c3168e648c4729b429c8a3c8c3f46ac9f690b28c3b20cc5e645c581f63e122d0c4bb054e02cc176459b88e2078a2cac30306a1163671e8de48b13440c1a78fbc8a8f419c35290788a6314c40a987290a11151607182ec889b0394226451b8cb636ba28bc3dd0de222fa281c7052a8909be13792e0897b187c12d4233806208ca24bc06f240507de16c81f6892b1b042b184cc8927099417644458afe54ca210c421088a2c9222dc5af2709108621084578f8e19dc917442188ae2c042108305149510862108acf08b3038c9354421888a1084592444588ae1112210c459164e115c58083bf08422c842c28dc90f6a116c04d810b017a124c58d95c12a65124e0ff86ad26e211c4234856e88b7115c58082ff15bd116622b8b0101c60bfc9fd8ade88af115ca088a4a88af0c24592845581124d82210c42114960c24592916d060a2c02210c089089e1084592444f81c635dc3e9945908e21aba222c30716011086ac7830315bd107e420858503324dac1dc945b05824b4a20dceb907e5105e05e8cc6808f011c22a439787ba054440b4389871213d4274907c8713420c277907686b3015c21b433b8e86565a19cc3c707e50c5607188d32406085c34a950885f71b343be41c7854a02cc0e3411d823a0c52177c475171611f215fc06d2716146410b41af835e4532140c24f05dd09be90e87a283f74e2c0ef41f7904e09820f8c1f103ee371c1f1944a83ef07c471182b51ba507c60f893670562374a0f8cdf126ce374c157833d1af107460e88cdb03e2366414b81fb03ee07c46cc805724a6178c408847283f707c46cc81d119b6012414b81ca83ef39cc03f86a50f521e6435881d119b608542d585af040e348408680fb156e2ab423e843104dd07460f88d99014e00cc0fb807b03a201fc0aa8e730f5208543cc82070b5a16c4358810f0d4a0a3c07f8aa5125624bc0408ab30fda1fd43ed885d1192110473a886903f63972137c5271d2d028e12380a30fb508e612287e4846703dc5ad4205803a01fa0fdce1b08c23aaa0fbc5af0b620184031850283e307c4121807f050207dc1a88e1a83ef07dc23781fa83e307c40fdc2c51a4107c60f882c708de3aaa0f8ce1b03e213dc75741f180fe00ec69081f103ef0b1c75541f182aa11bc70d8e7300861f8a0e8c11b023237a4a558e84837f1ed478b41afa316137c8c241858faa1aaa0b3c58504424f6a090c57b11c503b62be93b281d31e1c3c284b50a0e157c058c89f1121028646f8174810b0f9c34a87ac80ab4b0c358405384424c2a002c5a9000a014c2d2808500aa169c8fa4005810a149402a8053000a1b343c785a903e207ec3c485a70b16510c29e85470a9231046368b05014249243898b69026623841198e43034e078c4288c6b075a2bc2042c055000a0214074858b024218742e385c503fe1f3ca1e80b081d30014042861d00aa014c3c685a90b4a07dc0f887890b4e319c074883318861b342cb859918ee2dac0b380ed0d6630ac58387950dce1b04939408580aa20cc02980050d9a1e342d485a503ee07c43c48085188603a42b9818518ee059c6158c750b3206fc5b541858b2e01520b3c239160e08cc0768b6a81d316a402985a500aa20cc62185c70b8a08f43e983591541021602a800501d2179c2f48617030a06bc0ff8201047207442e280b10f2a1e4c2b781670982148423e843b084a02120e8c58b00a906be0d78054830b01540c281af8b16171a0c2c00500a616a402a81af087601ec2d38b690d9a1e3c0f881fb0f1207fc11c8ac7030a18445b88537293506162d38055035e014c2d48b690982162c00280e900aa10cc21d806d0c2e17a42f385c50f2615bc042847c82cf0154090883300a60014366878d0b5207dc0f887890b4e310463780ed160903a602a81af024220cc02980050f1a16a40fb81f10f12169c0748167188206145b441af8b1e) (ReplayFast.packedGroup 6 0x1a8c8bc434f9c7a4fba191ceb1295a2af2055c0490d5a01b414b80ab057f0c8c04f40ab81560d1414b842f08961e8c1b082bf069e4c3215fc0ab052e112c31c94bb0a3e1e8c1b282bf24aa0264024824b085a10bc036807b18260cf41a1825b06d6178c18180e3021a08f411782191d6a18e493087a301e61ab420784010d861b5c34c92e1093a2b9c23f93cd01722b440168131096614142c48b7719260efc6284699883a487423e84770ac6545a323c8f914f916267ad912d223244e4257860710b24dba282c1530a5e05e491385048a3f01b431c926101c60f9c024824b085e100408280c9042e00b4096849183524f3413742bf80da112c31c9261052e49543d18099015610bc1b5851f14fa0afc9708253240a2c4c11e84670b8d0afe1a28297089649543d180ab00da18e4930851f085e29f41a18fef09220cf4694836b2976038c04c83e70092092c200921d057e1624a0c8217021a02b40164589820a08f42c481b9166e2cec29c8ac08a3f0dac19e80e307ce0d1414b86ad085e103c03d8bb717a6114c1128531178a487415f8b3917062f545fe8781261a15cc24a81ff047a2b445e68c910a7248ea24ad4190a56043215fc0490496100411782be89231a9435084ef236d112e05580e3068a10bc17687a5069f1e5c392808881570a5c02480ab04b5094e7a586e483e3027c1bc814481570a5c35680ab271d058e5ca82fd14e102d62998527178d02ae14b86ad29a201b42f092610bc60a5c5cc800300461d64216842f07c220cc11d8343067a0aa41f99269065e0dec3ca8793074a02ac105820f01ca040c098842909824ce2055c0990d5a50640558a7d162a058c28f40ab979a2f545d4845321522a0a003c0030eb210b421781f1000e02d49b7400783e202ac204804104a6001c83d8fa309a6049483940078082001c1a784d309d6112c0928fa505960d047c944538136026456e444b9f360d1c83a434f87ee404c7968f9d0c5a0494091864520de40dc46086bb116e193c233906084a7094c7ce9077024a4a6a129c4d309ca41c40928f9e83e3415c82882cd1e4607c482984e9253604947ca41f19afa07c401182cb2072228c85581dd1f2a4fbc26b81032832413a05ac2cd10ae40643f093ec8157215c3f086450c9618b480990190e1e406c16583412019000e3ac82530ec20d3c22982cd0c0e0b1c35280b5015613940018f2f202a14ac36882d92059000e3b080b509d613b4269834f08a61d64129860701561a9416382cd0922498c00186471e3a3cd47958f0d0c5a1254a3386451e4e154422588c08c8f1d8405a84ed09a60d3c229875904a60b1c05586ad0a560ad435286071f22402c81486d117860b5c408449190ae1f8415a86450c5a3c74295900a88a7094c1a786a501561d84303875908a640643168645118e216c9b78f330a5640c416c86d088a7094c1a786a50ec2181c3ac8cf910ae1f8416282af0c8a18b479f852b21210d3e05582530ec2181c3ac845320da42dc316834f0c8a0b142488eea869f231c42d834f092314aca7144538c0e1d6435082c7202218b432288c710b60ad4813852b26de3ca205ac42f14fa02ac1298761016a41ec1628f870a5642d205ac6070eb210bc16382cd20263cb436882d90a5640aa055c0b5013a1df4055840100da092c024802d0ec2094c3ac842d085e0d2c16686a10c0e114c931804109221b4479d8faf018e0532248cb3f018e05345e044538d42215c3f082b50c8a18b484740b58efa02ac12986a1080201b41258049005a1ab43ac842d081e02d4323809f018a11dc23e810d1aee10f405c84530ae608ec5e682e7177e2edc5c986990921191e216840100da092c024802d0d5a02d404c864705ce4e3a3bec0ab04a61a84200806d0496012401686ad0eb210b43be829717a602d43c38099070e191c17381448f0f027c5cd94788c6b18d437c84288efb0a5c129870f01561d84350840100da092c024802d0c0e1ab43ac83450efa1b4416c84ed0a6e191c56e81871f811df61a2870f068613b47da4647885a0d2e295950481571004036824b009200b412987610c0e1d6421780ab216e46b4316877d0c8e231c42d834f015e43cc1589131069613ac8db477d8e1e0d148db434f8c0e4dbc7be40ab880201b41258049005a094c3b086070eb210bc352834f027643043be864b118e216c9b78f3f015a02ac3c3477d8e1e1df23c3c8a709da134c2728fb321721e3c862434f84a61a94200806d0496012401687610c0e1d64217862d0c8a231c42d936f0f0e02bc368840905b2222c0208fbf09d60d3c88247879f0e13b42758f19069e3e323b0c42d00da10043c3878d21d6093c2958f6d058a1d8482b478d885a1e1c3c682af20ad1e362168787215e0b6412991650d4a1d643c682b31ed91e36200806d0496012401686ad295e0a5c5c94787885a0b1c16682b505961e1ca7e833d21a91e1e216806d0802093c2958f230ec30124a82802c8a57093c0368401008a3582129c52b04a64c74295806d080201143c3802d049e1d823c3c0af0ec30b1c308c2af220114ae3ac842d085e1e1c3c686110a561d8405787e5104e1f248bc82b521d1209e3568811813a02649c747e5815e472c15a90f88f9302bc00984ed09ca13ac3e48fbd056a401a3e4c14d03b20d3c8e8478f82fa2f0a308c06d0802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45b41209473162a04ac1ce94bb042d0d2e54d82ff14e104ae1a58301060a04ac5da434b90e21622137cb990d1a1ac4137838925c214643d1879322da09043e394731cee122c24884bf17160d2a24ac4210a6a2ae2248c3d7296a085c16f83aa89170c641eb43898c2e1b0409442a38156094e47283650f4505165e68add18022ce2096c7930d95030e9c5822f042e0434061815c81b32b9c18182528157000c04d80bb1732114c07187a3013201b431c926128e60934216842f081e100403d925529760d84055802301b24c3425d81a9042e086411d823d045e04b4970849d028a04c462486f7075a441c3d6836b0f5e1f6424592f905450afe1c48f9c85470a8c15f82ff15b62c5459b889517910afe6278afd0a623172151c2a311f20afc095448b8ac6167a0a2c0231732100412686390f460d8422980d9261a12ec1b58125035249545cc8ad1068e0cfc1d393710e8e167c0a2848b181604ac1818eff18c1122e17f830728560a8a096c06d0c72498404d94bb1732038ca3980ab0006008c200842f049a1e8c1b0845301b24c3425d81a9042e08bc082823d085a04b2229c6550cb64c32096c023083a1e8c90e84c1171604b41b08b990c72093420080d9261a12ec624834b8b3e11d215fcb5f238a0a2c83b42a385fe2cd491d85350a661082055c09b0f460d845cc809300da18e4930824d000610bc200802d054603649868e3d0172127497d80aa81b31e5c34680892a8656b42828724815710bc04d87a3243a2e64200806d012609340168639000602ec071809924c251cc216807b261a38f414d829f0172125410c823d045e03640a280ab05fe0c1c3e18add25e22ce2055c0ab06061efc095c12b165d02ae332840116c62bfc61783b5057e318c5f380ab0a6a30043bb8fc8857f1ed42c2884a828b03c462d8303176903c617f83071799036697b91d90f5e1f1c1eb80f105fe05145758b3717a203645d3414585fe051459e8ac116760ef429c81f1a0860b147ad414587760fac4278849116221040a292f115c105169b58ad517b22eaa078c665028a03c45818ac515ea16141e0884a828b2bac62f8b61185a212c2b9847481e34bc45978b6716a62d941db853922720a2c82140d995f60faa055c02d1d220532003d10707de1eb2001c0ab0d5a01b400380d91832011415f80ab01b2538c60c852b000e03c41f3842f01c60414001825d0c7252ec46a82172832124206cc00701e20f9c30780ab0d5a10bc0368401028a026404980e3000618e4a5d80d9083a1a5c9e6882d25a202e401681a91b964bec58991e9263a1a940f882ff15fe2e2462d41f188a63d145e640d981e2051407180030c72001ca5d80930c1e02ac216806d080207c4016834b261a47ac08280d885470a8c348930c83e3001c21780f1028a038c001826f25c201b431c92611ada0f9c055842d283204148f586990cc611da001c0f10c1e10bc036800327a60bb43d28ae50d22550c3494145800e03c4356842f00da239441981f1008a027c1b787a30eb24f4c0a283092a2107c621786ad000e239441980ab23d24c7435281450c7235b41b7837110022b9c35f841d06022efc2528bcc828b03c4356875927a604065e6950b14dd001e07880ab085a026c14a80030202122c0a2800718310516011829527de07740a28472800f03c414a93d302020e1421788330d5a026c553842d01560efc04e827b05ae147c8f4931d0d7e001c07d81f0891703c414a8101070a10bc419842d01560efc04e827b05ae147c3568595000e53dc83c4101885e10b405580f101360a5400183bf27a6027413d82d70a3e1ab4207848b0202165404d82950006122c207842f085a1ab404e80f127a602ac1df81010a3e001ca4790848b2b0b0c163952e891710b405580f1052a0efc13d82d70a3e4c7400382c503e30b1c7b686d11e7d04061d6802300f602f49f788a303ba171c239843d02022adc5248a990f8607c49a4815302a22ab42818a8882030c1457f8c4718b61b0c06b84a50202122a0f8cab70a6a29220a2c385078a022493f82e881e3183c05586ad085e01b42ca87590006005401181f1284e29f417b83092a520b0c69488a31022051404d8e3f147e4fbc1f08833070a03c45a241458d5a05140b1c2f729a220cc5c8414594fa00543568145013214d478d4145828a027c1c3853302c507c62ca8003002a1d64356806d0d42027404c81f08d43165400180150eb21ab4217806d0d421b7c04f86d7179a20cc5cd838a8daf10bc35685950eb21b7c56e861d0d422e7c207807b0e522f1429786d68e5316543ac86ad0dbe1a840368003172610bc20e8bbf0d0a534456e861d002a027c03d86e506f62f4a372c5a315ba2e7c0a883dd0a721eec3788179293650343ff880317aa22ec456874d07411b7e1bb86de81e3100420e80f124a11b7e356809b1c7d1b5e37981530e524cf2361c225044e088c55b883315311a862ca80030d5a10bc207807b0a061a8404d836d06ea29ec5a38b490a6208941118a988d4310bc2ca80030a061d64356840f00f62b745e2861d06d614c45e945038a0604bc90e431b95ba2f4c298831b0a062f1230ec225044e18745db4595852a2e621dfd4270b2a0efa307c24d0052000a28fc60f17e6415c30190548a0b1b6436f85fe8897080c90143bf877e1a94a6743bfa2c6) (ReplayFast.packedGroup 6 0x51742ce89fd0d3227c448e82290c1e279c252859313da510445588cf0e5a1ed44fc86d317c20b2c7ed46a1804e0ffc00c840301a211da34cc91d0fa6197c91786918b2e27f42c589ed0e5a4d8c4b4819b0ae600ac1ff80190cca11c461f83c1017e07143d88809101e27e444e88f10a96157c3af814d09c6137c788465fa6c618d601383ff0032100c06884748c5f57bc4fa458f8b1e069a2a1c401080a057c2a1851c8be7100c202873d0be5188e2c981a68c1f1a5c307461f93aa1cb432689ec8c3b27b40d389688c1f100420180ef09411736104820103c517161ff8405237245c426f91c8856f0adc3c1908085a30ffc20291b922e213847fd42b7856e0b4487e45958d1612620d3c1a727a9162648e82f51345146618282f3121d14269b18ee08a0708c46ec44bfa3c24b9a248cdd90745122e116814703c506863328472828706840a181e2883b1b1c26343e58a8237b21c3c87120850ce6116940886370ecc5f0426f8c2e0e220b1c859095d04fe82382852019030e2c28221254902ae8058285205d021e7d084f7210d01b6036827d0e3d01b679e828b1e39000e00180c3085e01b43e686b10f4a1c9430b8655080202ac3ac86890d1a021c36d85fe810f25ec1bd8ea680db058c061813f0f8a02ac001842f00da10049e986351b5a021c30b87630ee609bc1c3926907e6027c1018207002e02141c4426f800610bc06180ab11ca5584071831b05d904fe055813f02c609bc472431b8f4a1e5c32a87250c2e1b6c32f426f8006038c3a24163a9a204fe1bd80c381561d64001842f00da10040b1813f04de024c75a8ac90672264420e80c307c208ec0868dd1288e0c6c2818518863702ac3ac833902c609bc06183e1027e2b2475a823b1ba22efc97d8b930d0a10bc4198bcd01322b7430e8bd300f61b92061c41d085e02ac3ac826f0132058c19c8add0c3a2f4c4c8809300da01ec20784010a622f142d7838b07ca0c6ca2380c309151076055826f0672503424894d08673000c33b826f01564b6404493612aaa02ac13792d9085e515c001808926c2556c04c955d0a72089c3588795017604fc438833904de02640558759085a10bc03d840f0a621b7461e8b8e867302ac137809925b2000c04493612aba557c21794572ab61ac43ca80bb0b020bcc2178539027e21c4113826f013202ac3ac842d081e0e8445688930dba142461e8bb0854714e40a8942084df04fc0b180ab0eb210b4217841d012a012419c80890d624d843e987c72a8e09bc16b84bf0c460a8a25fc595097e14e42c44595860a2b5a2c4c5c5092a18242ca80fb1ece1b4479d433995ba2f4c53788e5271e20cc9e98bcd177e14e42528338883b058c0558759085e10742c48bcd106623922c4c0ab0eb2058c20e813f085a10bc2c48a6f17a614cc2cac5c51eee457c303803d284a187a2c4c0ab0eb2058c20e8a6f094a2efc9e9938e883b000c055875900da027c2e6826f027e10b421784012a9219dc33780bb01121ac49b087952a8e4f4ca2f93d7202e1a4c20e8a6514da29cc53483bd0a5a1b741e4862f149d107620e84bf860a2ed220ec305175e2ec4252852d06731a9c24a426f94e202249b0841c83f70324ab8413f867201b4022826f013e02ac001840101121ac49b087990f8e551c3a294af05d2517c1058203041e4fbc28d813f079207ea19cc06d008a09bc04f816301561d64001840113222394044938f046e0bb4a5794b105d2082c10a93ef0cb611c409f950303c509be0558103097e02643ac842f011209bca6894570d621f1caaf955b2aaa557429c926b06720bcc3178b28867302ac3ac8b2f22660ce2137c0890132058c0558759085e20cc9b08add17a62f340b180ab0eb202249b0842f0006026408184bf106609bc1d6940d01561d645ea8339019a2ce219cc539044e1eec05e807b17b229d445681f310065082137d3fd24d24e345ea8add17a62e4c5e680cd08e214e459c85851089058e055833904de058a25fc08905d9058e19c80990d3602ac3ac8003085e02ec78d82f702c62e5429c8547055e0b1425f86a51eee4ff487844bf9f0a4ff487c43398d364e3c25f80ab000616243e5808905da0ba410183390b41162634d89930d36200405593d3085e12fc419869b0eb2000c04482e90cb619ec30b830914ce29b429986d3094646ba2b1c70107e514ae100820f26f20fca28ccd23085112fe055869b29f21246472826f811215120fdc59b03f504ae16f9389097502ae3d183690f460d942488b990d1a1ac43e987cd0d3601b4055809f008a4a9c137812a893b0eec52e426f885e124403680ab013e0114953800317321a3435887d30f9a1a6c1374495a992419a248c0ab11c9122e5ea8bb717062ce21c4d2770bfe196c901426f973209bc332838922da0f4c65688651326122c369871914dd122e180899310e21b4c5e68add1fd616040df4389973209bc04488e50d621f1c332838906961076180830517710e26151830110e20c145da8bbb0b0208a436981be854721c41518a971482554c54e42a385fe29b451e955314e509bea7b916d11f209bc24a82ff0a6629b2137c30511f104ae03680ab013e004c95c8b990c724984001842d085e0a8c13793cd173201ec217842d000601b431c926101564ae404f8013054609bc96880ef083a11fc34686b10f5e)) (q (ReplayFast.packedGroup 6 0x25a43a5847b8b3214220f7c3ff080611ca0e0c5910186268c1ef81c113f215c43d8854b08f627c40f7861f11ce210c9b6461f8b4a16a44f68db513cd07be23d89f103de086c4a2861f13d214760af851c8c3f07044fc87b10a96030c4d183df0ae2101420189d50c9a56844f641ef8b22101420189d50c9a27b40cd81c113f21ec42b880c313460f7c2a585a50f2211ec4f881ef102e187cad089e88c3f053c20084051afe14742cac9c102a225122c8c403080a1cbc30f447b8a9607044fc87b10ae2030c4d183df080610142d182210b0a11ec2dd88a9116222fca31861e8a97030c4d18401080619f4342849913cd11ee296853913d2150c4a244598a4a0e061ff8401086507be06189a30802100c06a80dd123a2b0c4f341c1838227c42c282210f6a100c20281ef0c9a27540cc83b90c3a27a429385bb1156202c5ed8381128907be0e089f113da071430e89e8838b161411087b50a4e497c9ca85ba838307044fa8309173624720e0c0c313460f7c1ff8401080610140d9854b13ce25142d480dd04362e6c48e865f0ae6162c34889ed08ee066c05e81390382202444e87e924be05440e241b38802100c2ca40c38366030c22c941113fa07bc2c8847b13ea183c4f385e70bea100420183d70cf619a42fed1252256120489841ef8b2206cc0618459282227f423d89f50f66183c4f3867f0b5225a42f385f507fe100c202864d13da066c396857f0cf619a49f388f111d2203c23b80bd19ce54cc4f881ef043622ec4a285710a9627e22c8c0c308b206cca0889fd078225a223dc1b301861164a0889fd12d20f0422c80c3036650444b4844f13e20884984829b13fa038c201840523b227e4996894517b222a4420847b26d627b432689d488f708845ec88ab119e16143da83ff0806533405e8698889f1a3422743c78d421b744bc41b388b2030c23d85f324d20f1c01385f505564c343d480e3269e08ec1f3802b0bde06cc10b94bb052a043a23dc47b018614fe1ff84010cee57b4295c09b086d11ee06193510bfa02f44f8845912d2160c110860f13ce0ffc20184730b2227b423d8d53101622ac47689f923b227d4251881288f7030c07186c708b225a41f383ff08020eb41da89d500d20bb421b8069005600842f780190136026496e8277029a312473b820d0ed643ea22cc459018504d61ff8403019a167423d40c3818618d429f81350c7d12fe1e284be826b45b409a87590e6604d42b983cf06f60544111816d07ba0d4c30780210bde1004201840524da4b9c38f83770f2a1e4c3cb82771bbe14ac176852301a61b5c2d186f70b7a22a443a87e90ebe2654aa08a368ebf0c344c289871312265c990855b099d1d6609a837912a20ddc18689388e670c244ba463f8a7e030c31a813506ca257411883cf06ee25fc186937f139917561b082768a7f030c2ea863e8a3b1004202853f0a391be633d84768c7f45b431f46d1929a19344a0463f836a009c00c80d10c7d1b0e33484448c7f179c2fa867b0bfb0ffc20184768bab030c31a8135036a17541bb86d08bab0ddc3e580270bea100c20285fd07e60f1c3b382ab0d86175497145fd8d1a0f9c10182070d8e483c3d683610bf9145e40a939888371004202815102a608fe4e48d7f142904d609a892922da08fc2cc8906847f49b411f83d1126908fe0138019036a034493685e70bea1d2c33d83c30fae08fc01385f508360aac96e91ea826b04d48b68930826b04d41bd8932883f24446bf8922826b04d448a83db0f7e15cc37c89070442183c49084a30b7a22ac467880b116222a433f85a90606242c1b68911083e1bc449a88bf0b221cd449241358f7e15cc37c89070442183c49084a30b7a22c433f85a9026a0c0c485836d0a2e244209ac40508061934492838d0ae61ccc398836512221efc11085bd115a236c41d83f506f2240c29c954b1c6252345ac81350c5a18fc41b46f98c1e24842d48573080610141b2891107ba0dec49987bb0de21be4498867f09461d3445488bb0e4e377c492872d0b3a24d23a6c7bb298216dc481852d0a86248a37cc7d523da1be2394c83b28591be62fa83770bfa405a31ac0c30df218d238fc71f14621efc51b471f8f721eec51646d7931a28c4516894f0dae285238cca3913ca283c5148a3b12aa274433f87b907b6067c2d480d70e6a088ca6346f986ee00842f786f90e030d9413b46f9804e50c410582310bea3d3c1e78dd90f2e478415582e88dbb1b7451a46f7894a12a450546e592ba35fc4b646df8f260fca36ec57914511b5e32088f48da30c04af446c7804e17d43cf873f1b651b0e0158021004e17d42f79017055606cc13b92e304060854107836124351afe3e583c72b764a2a350c6a10afe161451046a192e215dc4b7462f8b0e16044b840c381861a343174699a8aa4f9a30ec5410df2560a2b8c401080a1bc437781c5938235fc4f440c38c5e247430789e707fe100c34c89f1094a0714239822907fe1014332867713fa1ed42b888ab119e030c4b481a713da15dc396875722c2137c8d240c38b0a030a2b8d22b288218720e2c60f13ce2474317869913e2129411485730d42199433b89fd0f6a16f445588cf018625a43538c2913f1030e11487b50b7a22ac4058403080a0f040e28c3f0186065c4f687270ae11a9e2c989ed0da63f6a350c6a10c5e) (q (ReplayFast.packedGroup 6 0x17cc4f18a3b0f6a06842c9897704424afc1dc819911522cb453a884105824daa0d0c5bd146207bc2f98a3b0f6a1014201864d13c611641ff81a712ee08841dc81a1165907be0d98a0d0b7a28c422c802707fe100c51385750b1207bc51d87b50e5a16e406181c105de11cc33293fd092223c445892bf19e625dc0668932892316f451887b50eba0eb41e083b712ee278c11881a5092116e60f78a3b0b1216f45188a270aea11641ff8403034221a20f7c1ef0b1316f45188a270aea06cc50685a3080210143ab859d12ee08840cd85b9115222d443680c3038226dc1bc83df01ba254c2c487e890db16f45188575033606cc50682210b7222ac40586770b7a28c41ff840308ee02f41dd8ce68b7316f451884590b71216624088588b734b6c2dc81c1094a0f449c689328eaf16f45188a270366283422c85f90bce10143738a3b0b3e21b44998757094a286c25a91a310ca153c0a3884a90db28ec2de8a310aea11641ff8403019a11dc332886903820f3c9c648698f6a0ef496d929f27cd21961ff840522ba13dc8d34757880210146bf89cf0b7a28c42ba81b3141a24cc252875710ca469c2de8a310366283449984a507fe10147f484f722b921962de8a31139e116409981472a96254a3abc1b3141a16f45188cfb1156233c45a84a50452035c39687b50aea168c1ff840310ca076423b86650eae137c0a3915312a6156c1cb4865836628341ff84010806219427184e122a121961ff88459fe6137c7ea45bd8bf2179c2de865f0b2e162c3738a2710ca211450d465fa8b2197a432c5bd26c6116401580190a3a053429e859090b30ffc2008fe309be3f42422c5bd26c625dc0d98a0d0fa612d4422884b02724a5c4a9484b8802100c2028fe51fd212047f048458b7a4d8c3e9802b00321b1a3d9c4f71ee607647f246dd8a3a05322dec8450b2e1b7451d83c11096030c4db83df108a165c51d858b144e1cb42d287b30dba15cc51b85bd0bce17d41ff8401080619ec334847727ce02f447888e9088a211c45d821b24be1ba44a994851435212e1838a36908b0ffc20184751dc2210e0138019264e4d4406848358c0a53a2419c227294d209e0448498902b1eec4a54813915a20ec4548907102620543f480d701aa25ac307895a902b065c0cf896115a231241898b5912b9204e1ec83df0186256a408c21b0446241a3c1c401080a1bbc3c1474b8806101445d94630e5a1d2a407c5f90bce17d42f78401080a1bbc37889491afe24fa11fc401080a1bbc378823e8f671ecc3d88a368fcb0f249e845a78b4e169450847d5a6c628e23e4d4591dc11bde06b80d50ded1b4620184050da11efe2008405138635fc4ff441f8802101420f4589872e054c2c489ce8f1f19344f2478d915a200c0ba8571880210140a981510ae11e1e45688db0f76116420084050e2620d43c1c6f10ae11e062008405133a35fc4d3477d880210144c38d7f12fd1b9620084050dde1bc437247738d0a34023b5c459080210149b995cb0ec728446bf89c68ec30f4c0e0475f92e2331c4ee475987b20f7c06189ae8e97288432689dc8e670bf449446f98cfe1a0437bca050c1e26ba36bc30f05fa1b5a36ec59912ed1b5e06189a68d8f4a5c0a646a7836628e2350ca19271a248a34cc68114151a4615782c51e8d0b461ff84050d220b4426e84f322d11a461ff84051fb23fd426c8ffa8cd706941d1463f818625f231ac7b514e9105e20b81c08b7b1a0433f8a0d0c1e26da2cac3ff080610148ab84df232d16461ff8405215245d480084e1237516266bf8a1a8ae327446bf8a1c8a7f1674239452f804e0ffc00c8403094a06cc507867708e6164423b451787ba0f7c4ce41c18b7a27c42d18589038227f406189a307be0ffc201861f13ce037431f85710af225a4110853f0a5e11dc4f480bd0a86165428b89448af317cc01383ff0b3a0334177452f8ae218d4454852e8ae307044fe80270b12187c2f989ed0b7a27c41ff85730af215c4177452f8b7a27c433589450a5e054c31f81c113fa17cc4f680e90b7519ae0e089fd0b1217cc4f685bd13e202645fc854d13f215d447646358b12187c31f80c31346279c06e85bd13e2168c1ef86350fd2054c4a2463f838227f42f989ed0b12065c0cd819f12d227542ce83cd289d18d601085890c3e0ffc2f780990391187e20084031585165620084051afe150c2ca45bd8b1207049a889fc8b13030c2c445918b3a03420f7c67703dd152e20184050cd5070606185890a9619941ff840308ee07042b8c0cd12d1152e30f89f1038225a434c81a713da15dc31f854b0f6a168c2c880c313460f7c2b888bf117622c442388e90b7a16dc3ab81eb09aa157a2b8c61f13e207044b48699034e27b42bb863f0c6a27d43da85910dd215c434889f90b6e22ac46787570d9a1b1a34cc54b0c6a27d430f89f10f6a168c0e089690b22030c4d183df0ae61a64353875713f21b3435088a911761b1e36383e513d11b1e379836b13811a862b985910c3e27c43da86990eae18fc1ff84050b6e13ac26a915c8d3315cc31f854b0c3e27c43da85a30b22030c4d183df11e223a445888bb0b6e1ba4348c5250a4e560c4f4463f8c6a27d430f89f1038225a406189a30366279c252891d26ae0bc44c146358bce17d434d874b07fe100c0e089692bde033437c461f8382) (ReplayFast.packedGroup 6 0x1d6c11588e9018621049ad87808727169c09a81a1076e23fc37786d30f621cbc5f0875b045208ac47489250186518c30f89ab0d0a280209ac0e900a60684200840512f204d46bf8a1d08f628d447f8623145104d60d083db00a603a44bc813513a20e4c51a858f14520e5c1c68e1d0b324d8c3e4871912690e5e2d2878308b2100420184050c1e06cc4dd8a39072e1ee445f88970b72159450e43938762014c0748979026a06843c183db0b461eec1dc8a290aea23fc50e8391115222ec2488a0f0c1e0e4a248c68513760ebc06143b180a603a44bc862307610ee602980e90c4625e21d8c05313a203a44bc81a1076228d451483b90f721f521dcc3b913760e5c2d281350f060f6c22c88bf112e16e450e853d07010ee63c1860f0186283c1dc884907d6089470e89548773169409a83db117619fc3ea43b180a628a42d280e912f204d40d0878307b61eec2ba88ff143a0e4445488b511760e4c428885301850e4e1cb89ba872323b4113854312a904d620184050e4e1cd46ef8a2881d317e42f380530dce0e340d084590056009c2fa8199026a0ee40748a350f7608842dd88a9116a214424883b101860704156853f06560e44310837912a90e461ff840507260e4486690d309be433a29fc3b106ca07021d8c1a100a604d40748a35044211643dd83b90b7622d442883b089231eec2d1878307b622ec1cb89bb01860ec61d88852872f1a1434080ed8d4e283a074c1a107b6014c09a83b9033211641cb80ed0f121ee43de8a39018607040d9865f1376283c2c580dd145203a450e851d12aa15c410d8139277d03a622c80e902b215c44e8836f12a90e5e20184050e4e1cd4abd8a2881db06841ed8053026a0ee43c18401080610141cb8a0f0c1e06cc6da89bb147215942d38a290d0203b450e43978342014c09a83b90f06124451c865f0b1628a41cb89bb0186113c1828934872f16a40cc83db0802101434280dd0f2222fc42388e3143a35fc28e89d112aa086c1cb44918b5206841ed8053026a0ee43c184590cfe1e4445f8807108e124449a87c90b1628a44718a1d0a3a25542b88828892316a40d08053026a1e0c1ed867f0332087406b92590ae2255420bc54907010ee620184050ae615f42c18a29077228d209ac58702690ee69ea856903fe1e4c2e541678b521dca09ac3b903421ec439781b50bf2179c02986e7071a116401585f507fe006420286d30eb6059c47788e911b6210409a8491029a4ac489b83d707c20fa406184170b161f5c3a487130dd202243d6449183421ec41dc872f0da61d6c479885106f23f140e04417a6da26ba09ac1b508b200ac1ff8019080a171495b818b0299014e2f9805281db567c471405380a603561ff84030b2e210c23a4053834203b406a8a210f7611641ff84030cee105c4928477026a11cc05e896f0ae606641da8052882f0c1406182f513550af676982bc81ab03b40d080d5047e19dc39a85a50f8e0e341ed83ff080611cc23b85730b3a02f424887bd0ebe105c404449188060ffc33b84730b3a11dc01380190382304406840d58cee0ffc201853f0aea068447f87bb036619dc39a85a50f8e0f6c22c80d50dca25ac4b684910186256c34288bb115223b41138543126d12463dd92db1152105e99488ba81ab15d422c80d52bb2030a06ac57508b2068440a88ab101623fc0d9867707fe100c1c08417044206843dd819f0e6a16941ed80d51822124206ac4590342205445a8221033e169406a89a50f02035c1cb8379127903560d087bb07b61164200840501aa2a3c0a785890f7e1a145a086e90a460de42a7458988b2205445a82210f76067c2d283db0de20e5c5a0868506f2251a248c921121e107c1bc80dd0d0a531c48140ed8342100420184050e3e03b45168a2511fe15d450c84910b12030c4d986850aca282a2c4c459075e48ea248c401080a23fc50c8d7f139a1bc439a85a30aea0f6c22c8403168222ec4ba88a911da08a42b28579126103b638f80ed14421244500860f0c3e26ac17e89248923168c1ed845908021014251849112de08840cc92bf116a0c1c06181c113560de406e894d24ba0e5c3b14491860e1d82076c71f07b6068420084050b4a1cd4248823f0df222fc42385890b7e27246bf8a15096a03b42de45bf8b4a1c7c37c81a1047e22fc44b88bb0ffe11642dc8a150b7a150c4a78151105116f64b88579061224a22dcc4b50bb51626307861f0e6626ba248c71f0342116424885890c3e16e433f8681134a23fc2ba80c30f7e4b6c456869d291116e638f84910b1216e4251861f0e6a16941ed81a108b223fc2ba85b7115222ec37885790dca16f4320877d0a570ffc200852a8b7b088422c85b71156202c1ff8403115e1994a068417882e11da2dcc61f07b6068422c88ff0f7e1bc45a0857912d5162639a85a507b606842008403080a23fc2ba8923083e1bc42c488bb11521d3425185651241162633f86811242183c4874491833e1cd41ed82290952341c0d085a50dae11642df88b5115208a42008405092216e445d86e90a46053c40b80d501ae16222dcc67f0d0216263df860f0f01124622c85bf11521bc445d867f0d02124418780c28923100420184050aca26920f7c67f0d0a26ca0d0c1ef136e068417b8a3683df068451b8307018506862de8a3108b2100c20281ef0c9a)))) (q (q (ReplayFast.packedGroup 6 0x11648dd81b502da0c6c0c98f0686371004202918900c60c6c7c084712386183407f88f68637029407c947c831307ac20085f90bce1b9c20281db23123a3c22c91bb036a164c2cc857303160ffc2018ff903b23e0423b80a5007a199418d816d03123c1c07c806328f9076e2c9859903d6062c2fc85e70dce068427081db079a12d41dc41db8b3215cc1ff8401080612047258fe303b2076c23b91270cca0e445148a21094a128c4928a25271a0ef40e04391890600142ac84b507321e0c51a8a1d0f76499c1c84399800a116420084050f623f6c47888e9116222ec378823f094a128c96d841f03824e343508d7f139907ae0f583990b260e640f5818b0bf2179c37381a107fe100420284910da628a42cc8a350a5e452c2408a0f0c3e14fe0d98935095228e2297c6d30ae61004201840509c612d450e856503de216450744918bf2179c37383ff080a45bc0f58399080610048a883cd096a06842cc83b9877206cc24243b983420ee4242ca0f0f7e27fc502832b0a86251a1dcc4010806101430f856512460ee450a43cd8802100c2028a010b32187c0d98565144224941dcc4a90f810e660f5818b0bf2179c37383ff0802100c20281a707320ec48bb915122de154c50083b383663b821d8c1a503421b4c1e4944f071f142449a8ee10a5e28d20f5c18b0bf2179c37381a107fe1004201840503d60e3c1cc83b10da625e44c7857d22d6453c25a8481143a159450743b187fe10148bb916f0aa625bc2c3898e873317e42f386e700a606841ff89e513b61b4c2bd9176871f17e42f386e700a606841ff840108061014326865913ca275c369915083d717e42f386e700a6068422c802b07fe0064201840503d645bc8b486d313ca25e4326859f0a9205344aa81391fad07ae2fc85e70dce014c1ff8401080610140f59151071e167c32689d713ba0e5e30f81b30727245425489e0871f11641ff85f90bce1b9c0f59175080610048a88053034200ac00c858b055a0e4c25a896f0a9205341c786d0872711641ff91750bf200ac2f385f50bde00644b68549029a25241c7c1391fbd0ab62008403080a13f42b2851d0f7e283c4b58acd128d07ae0c585f90bce1b9c02981a1005600642008403080a1b4c27189e50c9a28a42cf84b5143a159428e8a0f029a21620c5c5f90bce1b9c02981a100560ffc00c8403080a062c8aa915b0da6136c27189e503d63f4c3268a29096a28740f786dd0b3d07be22c8599028e28d44aa8391044e1e320c5c5f90bce1b9c2018405055a07bc8cd84d903d6164c2fc85e70dce101420181ef233613640f582ad0b3217e42f386e7080607bc1568405233613640f584e11fce0764200917f1cd211648ce83ff08ee19940c5831b800a06842008403080a153c6bf856506361ec41c9823f14420e3c502439383421ec41c9893f138e089c7ed929f11d90e4e0d087b1000a014c378832b128e1b441c7c4850e2a3f6a195c6f12b610c6e22c8a3512aa27443dd82272b9507be15685f90bce1b9c0d084590802100c20286d30daa13c42ca84df09ee07ac8be8fe50b3207bc0a38a3526de25542a7885509fa35fc1c887dd13a222b49198728855b17e42f386e708b200ac00c8403080a0ab419584f10b2a137c27b81eb06363f92195c2ad0bf2179c37384590056006420184052336467426c84e103d63f9c18dc1350b3d0ab62fc85e70dce014c0d0845900560ffc00c84010806101432689e50da6466c8ce84e11fce097e0a68189086d07be201840509be1eca0f5c3ff080610148ac919909be46820cfc7bb0b6d057e1ff8403080a454c26f9192826b15240a64121834a0f3424540e985524e1a058c401080a27646bf89bc80a7014c058847b0162068409a87b101d21164372812103820ecc0af8937044a53b4ac9415f80a617e42f386e702be11642a4859082bf04d409081c10766068436985f90bce014c373838d005600640a683d708b2152489e4121805600643eb86c701d20fa4061895b0bf2179c02986e700420ffc2f7840506ca257413c8fad04be0ddc4ab40b1816203a40d0813512e21b4c31787b10e5e04841db8be10eb607ac1cc412181d2068409a89710636030c14e895a816304d405881a7024228842bd819e824302c40d381a1026a17e42f380530dce0e3401580270bea0ffc20184050da6160418d92b7072e030c19582ad221e43fc1c7914103ae11d2058c5730b2602c40d0813508021014369819f02421ba4291815f1506203a090c1210b460ec2090c31b018610042018405024215940f786991349048618d81c1046215cc3978121075a4dfa090c6d30f6211643ad812111dd0c6e397822b0635067e09a81a10da61cbc2fc85e700a61b9c1ed8401047e28842d2819f072615841dc8a2d036628141d884870906460a1d8c7b10e5e0f6c22c83b0877308fc3d884590df20ec609088bc872708fc22c88a10243236cac940b1872e04d40d084590726285411f8a21139216e40588120872704d40d086d30e5e17e42f380530dce17d41ff85ef080a0e4c1db8a8317c22524115814703820f3c89b4397880210146bf85a7034204d43d8872f0bf2179c02986e707b6100c3698397142a08fc5108121096a211c8cd9189117e121c37c8a05036628b21cbc13503421b4c20084051afe0d4c3d8872f072628440cf83b717c2) (q (ReplayFast.packedGroup 6 0x1bbc449889d0a0e07cc2af8731026a13dc0a38ff68243034c076859d004e17d49c382a90186048418289028243048406940ed81a617cc06a80ed01fb03f42ba858312dd03f64b8857d144103b606985f301aa068422c80ed03121d6411f894f125225c451086f702ae066c10e85a506d227242dc815901f9062622c87bb11da4afc114890682bf034c2f9805313b6250425a854313b104d646d888d034211641fa813481db22b446d80d5034211642fc802b0bce17d42f780190802101407681570f76057c4a4880f029a35fc38989030d9a06240c5c3050381062649f802107fe17bc20283e906ee030c13b89392ace24f20afc0ed0a86248c1bc81c106160df44c3415782be253a09ac71109f613e43158607008249ba076c4fd01aa0e042a783ff0802064c21b40a18272028206ac0d501a703b40698157026a28d2069c0ed031625e40ab8a350312034c2fc85e70dce00ac1ff80190a3a25540a68139108a212a0c5c15701da11ec51a40ed83421b4c3d88157031216a406985f90bce1b9c22c8401080603b43ac823f2b2623648ca9183090e1d2a0afc543142903b61c0853d0a9203b20abc401080a16cc0ab8d7f06d2153c1c0415788b20684069815f0b02067c45688db00a6055c0c589bc82af11640d080d302be16040cf88ad11b6055c0c5c6f12b25055e20284030c9a11640d080d302be16040cf88ab119e055c3dd89c70e5a1d6c0c583bd0185062e2fc85e70dce055c0d087bb02be11640698581033e22ac4678fdb0e5a22a443a88ad111a22c445a81890b5200841fa85ef0802101428b8279133a1a1406e9383175a22fc220843f0dd21bbc37586ed138a150c291893f029e089c40b855b033a13e427d90bb0c1a010411c415f82ae068422c80d3080a100c02989e50c9a28a42ba8787033d055e0d087bb0b6606242d480d300a611641ff84010806101436986d50d9e27943c1864d145215d40cf88ad1162224c0af843f02ae27441ee85b9143a062c26f85592292121c45f418b880a100c02989e50c9a062406985f90bce1b9c0d091a510ca167c0f7884a82af101420189e50c9a28a422c83f5080235fc18c8a1d096a4604283910d0822055c41b41898312034c2fc85e70dce014c0d0845907fe100c202818b22ce469c8d784d909c246cc42281a70f6206bc4eb8a050c9a067c500859f1156076446784770cca3f6a0d7c401080610142b28b22834f1004201840513ca283c3268565145212d450e418b83421b4c507860f0c3e06cc4dd893505fa28e20c4c1a1026a11ec1564135882e03b60698053034200ac00c8403080a03b436989e5143a2554326847b1452053466e897881db034c2fc85e70dce00ac1ff8019080a459c8d384e109b221148d985990299034e2fc85e70dce06840c581eb0312069c0ed80d309c208b42c5813509020ab420b81af0f721ec407641af80a606842008403035e28043688ac310221daa0d7c5f90bce06842fa85ef096a28744b6894917062b340e08365138904d6270845900560ffc00c8401080a06bc09a8fe2845b07ac06984e103b6069c0c4818b0bf2179c373805308b200ac1ff80190802100c202859f0c9a27741cb89d7090206bc12f8fe281a7076c0d38189031617e42f386e700a61004201840523121204069859f0c9a27744eb81b315860e4a069c1a101a607ac20081db0bf2179c37384052312062c2408459237606240d382ad0a9210140158019029a3fe402085b303421ec4200918909023a3c2b980530b160c6c396822d0abe22744748fdb1c82498a18dc96f02721b42116c7b1000a1004201819b0e5a25ac49b86e512da1264a1c867d28f5034e20081db0bf2179c37384052312062c24081a70312014c0d0840313ca25e4326859f1452066c06941db831206843698979080a100c02989e50c9a28a40cd81a70b3e07ac27b84df031617e42f386e708b200ac1ff80190802034c240884b026a06ba069c979000a100420182ad141e28743078ac3093612644dd893501a61e5c1ef821d252e25542b88898834f06240f5818b0bf2179c37381a1004e0ffc2008403080a069c24081db063608b436984df09ee283c7fb847515864eda116c18903d617e42f386e703b60c6c202822d237d0c6e0298403080a0f1c317878e845b07ac0c4818b0bf2179c37381a70902076c02981a10806101411689d70c9a0c6a116c4010806209a0edc5f90bce1b9c22c802b07fe006420281db045a13642e28135256d08b622c802b003210148df91bb09e604d47fc41db8bf2179c37384590056006420284f109be13dc2e281351fed069e2008405034e13c426f9186834f100420281da8313062428481a683b7462426c918e834f062411681db034e062c2fc85e70dce06841ff8401080610141c78759144211d4239857b18963c140eb8665237e28541c8856506350e3e0c4822d03b6069c0c585f90bce1b9c0d08401080a16048c791bf09020ecc18dc485096a2802116c3ff080611d4066838e83b7062402981a10da60ec44f2418983d6014c0d085730b32062436984df09ee279451a81a50792076c4aa822d028e212c0ef8a0f019a14fa0edc459044e15c497988ec831316640f5818b0bf2179c37381a108b21004201840503b646ec8c4848103120c6c2a784fd0aca1efc5078a050656251a18dc041080a) (ReplayFast.packedGroup 6 0x27ac2bf8117137e07fc0cb83a50f261c9c074801f07be093423885cb2216437c85089ef06aa0b743da87de831304d4074c15f01ae094412783bd078203a4335896482bf007c06b82f313f5056600f824b049a093c80f82d92019055e0028dfa81bb3a9c00f40d781ba0ddc06b938d003e0bc44c8411784a2093412783a507461e7461140efa116403415d90a481db033409a40dd85ee007a06bc37701ab3a6c00f407d81a204d200fc01f00fa035cab080ed01aa12940ab892c81af03bc00f80d7049a093cab09225121224b41bb83071231035e06b80f301de007c126824f28be48941738797040603744c083f3049617a401285f7049e005c7a783d101a219ec8f540dd803e035ca2f87a527d603741bb89be81bb01f406b8377049609341be837f128627dca83941c81af01f400f815f061e0e341f480d502ae037406b8229049a093ca2f82e70f4a19f43cf820b041e4fac4e587c307b2214c08b9377109e15cc2928879091e1234207843d0a4215bc50b8a230de605642aa415f803e0c3c128824d049e517c91282e70f3e1a1c4ef40d581aa09341279225141101f603e801f01de262c0ab8a2b2ac2249c187837713dd055e126824f244903be00f824d049e489400f80d52ac203bc0ab80ed125a12945044157849a092c83540ef803e558403e8a2b061a249a076c07d003e035407780ed124d03be03e801f01aa12a42538a0281db128c48f40e993f60edc4e940dd93e60ebc4ef40d581de1a5c140407d803e517c3cb9271003e5584126824f244a0b9c1018025002e4c94068824b049e47ac014c5e90bee19ea010c1391b71007e01080dd003e2684125824f060e47ac33b89b08043007c4d08021060a0bfc57c890c804326e403e801f134225641eb8027004226b401487d301d900a600f89a101aa26a4182890d01ba057c2fd80290496093c98084cd23d615fc0cd872d0f6e092c127866508d611145f582b3058a40a427090208043007c4d0895901aa26e43db807d07ae009c4d4872d02be03a43328213004103a606e824b049e47aa06ec15f00fa007c074815701ba009c1eb4157802e009407480d102ae007c4d0830705fe26c44bd87c704b21aba0afc01f13420894115821f127626b470e895881bb26e44d4815701ba19a435689b081bb007c4d087b7017a035422280dd12b1055e05e807d01aa007c4d0866502ae26e43db80e912b20f5c10f8027088a26a20abc01f134219dc076407d81aa093c09a807d02ae0abc08341578496093c48d9048826b092c12780fd02433c84159901e81fb0abc1628f4080fb035400f89a100fa03b618389b081ab007c4d083af077a267c06a89b880fb01f44ac80e9803e268406ec0cd060a243203ec24b004a093c00b81b501a211c433b9459137226b42c29045055e437a00fc0e906f609ec1bc893b01ba007c125801701fa0484076938d00fa2432090c0fd01ba093412782af04fa422a07ec9b506ca266c1bc893b07a20f3c4dc8acd12b1037606e899f076e0ed44dc83d312b101f604f807d1db503b64bd89b5049626c4320904681d30ddc4bd40dd84a2093c1e183a303fe1b7c1d240278362009a06ac251049e0f2c96440d394e229a42968a6c818718546cf40b1874e0e8c3308d4a814300643ba87cd07ca1ac436086ad0c2e4b0a029c57d0b0e160c64c402784a2093c3a383aa804316143ae40198042006401383070161009e01082f706060c1c31f402180a6009c05080210a561462050c01901620082029c053126257cc06182f51365014e29580218042006417f837b0381008600c83ff080200842a684328043008406985ef04ee014c4ca897f25420f7400c84590802371496c898512fa16a406e80a1026a2e6c4c38939131a054c3799421044e1ffc401888f0fd222b42dc8197282e26242a5899880a701ec02940d386d60062058c3850381028630e801880a70ffc20084368057217c76a4027a3b20066202840300a6193405080ed004e089c0d087bb0b4605b406a80d308b200ac1ff8019080202c40a686e512de03f447688ad100620ec46d87170e2642a42a78d7f12ba0544a1682a310260a1c29589568163014c0698b2b062603b401381a108b202c402981a501a62cac39f95a90b3a4a04281818b122102c611387bb0de20544af34053814203b4013822703421eec0b680d501a6014c22c8401080a258407485f30b3a276c2ba88ed115a200c46d817502660b442a783d509fa173405885230de21e543ce82fb0e2503a6076805302a2054c05840a18342009c3dd80ed07fe10049c992f0804f03b406a80d308b21d6420d85f31442048449482230dee02840ab80c300a603544ee80d3004e17d4074897082af03540908305125102862d280a08243035406985f3144203b402989dd03421164940897115a6035406985f31442014c4ee928112e2066c07681390436187c50285a508361d6422c80c3135e03749df40ed81aa0ffc20080ed02ae04844a7415781da034c0d0815702be14ac49c8641269a25420afc15703421eec22c80ed01a6187c2bc8937257e22b446d880f0e2d055e076813587fe1004090c099086d03b606985f301aa014c0d08459004e17d41ff840108061014076859d024224044ee89db122a25040af82ab0f7615d411485432332461c8b590f511da276432988ad1152))) (q (ReplayFast.packedGroup 6 0x11ac0e8434d87ee0fe47044083a46200d4030827f010502d62d585af258e02d45e7431b8636010401b8cb48637350c0198cc0861b033471f430b8d960be20f2c07f04860d1412e8d57050e32e208dc1e5023613743d0830d0f3215cc185877f069a177a0ddcb7b1929046e3d0830d0f3215cc185877f03ca4c7c08d8e1309e606ea08dc1e5263e0c3408d87a10f3215cc185877f03770d346a7411b83ca046c18d931f0bb210c46698e6f037634642318e55090210ac71a41bb842a16ac10385ad017a06ec07c810914b215d452b430b82360c6c0f2931f06160d54709846f08c2346472a8e6f090238d401d842b0bb10d560f2931f061613cc2728d4f1a8e3a02185c4dd1a72079618685730f421e642d785ad0b621de40f28b8b08c2008c264830b1d261364715430b89b60c2a186c11b0b5616b4029830d0aea15ec5c0430d8b5a16ac0298b7d0b022de20f2c11b03ca0c341aa831b863615f41c0430d9cda136c18643818b5616b42d88b6b0b0631c21aac48106aa136c26884d91c9e3a8c2158e2a861b395493c830c86ab0d5427384f1061a49e47408e350856384a1aace930706393a18dc5ab0b5a16c45b6857516d507960f28e6f24f239f4186c4f50bbd079626d8e7c823707941a0830d0635044e2d785ad0226046c2648e92861b15cc1068207061a07842d785ad0bbe13d426e84f31d2638aca5584c70706118c23784311bde1ad47278e6d1cfa3af4675824907f2018c03f864f0902180c0aa829c86370c343418ca91ac50c4e2d785ad02261324221430d867e0792185c4f11c2507961068573040e078c18681e506264a7409985ad0b0215d4293848b163a0c2c3dd87c3193a0dec62c431383ca37f41868313063615cc103820d03c60edc2bd87a10b5608342d68c3906620e9a189c1e50ae6081c10681e324f239ba0f2c30d0ae6081c10681e324f204cc0f2944f06260d546ff83810b5616b464c8753068e3a4a1c0c5ab0b6215ec63e8abb094e3284a4c846f1c2613c469c8e9286ab08342b9944f061a0c4c2d585af0b5a16c41aa8c71096a31a21aac30d041a15cca27820703ca078c189831b026616ac2d6857b09b6136455884a7192a52642378d391c550c6e2d585af0b5a323c25a8c98862715d42d685b1061e129469e430f8b022ad2186c573040e08340f181e50f421e643bf846f0f421e64099803b1a7236c4670430b82a620ca17ec06100c6036a17dc6b70d72384ca558de2857b51840a8825d2a0e545215cc2bd21163ce415c900c85f319bc33a81b2831b004c00d80b7013e06343d542e7808a4ea216ec6e30db606ca16ac2d50a6614d456f42d595b614dc5e7411783a6481a06ac0d506ee045a03ac0751bd50b4605c866305510b3e18f802c857708a45f042b78756085c16f92f48337066c965952d1f890ab61458609006a0a8e03180ff250a333a14ed49308310a06a2484670c99016e360850b0c7201dc9708ed70356016a137c6a501fe00043fa88c904bf192c2e78648834718c40d14055a40207b200cc01900a9096600c838884a30064137424f80321412126c01927ad011e00c804680b7006402d423f803212b20d5c019035508e600c8de4845b00649c5422b80321bd20a5c0190295089600c89668447006460242218032511a10ec01926b9084e00c923883e7006493b41ef80324a4a0f5c0192585076e00c92208383006490f415d803205720adc01902b5059600c8164805b006401641b3803217fa0d7c1af055e4d920d7d02705663ca20cec19d23cd069e00c83e71c7a48549f741a18032024c2c6810c833f0b141638f6c833b0b141638f8c831721f42574189844218d20bdc68d092505a639e956e82bf1f0c6054159815e441a09ac01905ae007c96f4107850a20ba077c7bb0c7903b63da880c81d319fc0bd40e59b8e475203ec28d1e05009e10d8bd8804b4b44a4e4017849e092c03e801f004a0a7480f8017004e0b1c074401780fa03bc0768016804b094412780272592009203ec01700fa033403e8017004e167475a944e81af0394416407d820e01f406b802701de1f1c00b813513d619dc920413581ae03bc09a89ef002e009c125824f0cee16742ba82b6826b4d8c00b410781ae041c1d78918820f094412780272592244c083807d13a5041e0779381002d03be00b802707a657d203ec2f9003d005e00b82b1055e056200bc251049e009c9648017004b00940c589d2804b094412780272592007c03e82f51225005e013801724d2093c1258025076a407c013801f05e60bdc16389f301d319dc871407da4d2009a012c017003e009417b8972804b007c9c682f312c9005e1278027003e092c012801701a20b5403e890505fa25cc07486770496093c167903081d3009c125824f0cee05a203ec3b50269009e012801701d2062403e818901de15cc013815f003e0674a2c8107053a161c4af41078bd217dc33d80e90496093c083419d831203bc0af80d7031625942c289ee83170bcc00f418981d203b406b8117803e0bcc17a891881df009c06b801f01de0bcc4e940ef81d2007c127829d21be045c07790e2822f093c12580e9003e0a74163901e81df11c409a4027803e0bcc12780e9049609340c4802701de03a4125824f022e041e083901e822f0b6400f402784a2093c1d181a5017a035c4b2815f004e) (q (ReplayFast.packedGroup 6 0x3c9d441b9801e0b9a0d1c00f03450636007818c834f003c0d3412b801e04aa0c3c00f03f5060e0078338800f003c003417d801e060a0aac00f038d051e0078314810b003c04240c9801e032209dc00f0d89047e0078fec8237003c8d44119801e1bea089c00f02f904260078de681f3003c4b140e5801e084a06dc00f283102d600792188153003c0ed40a7801e4a42051c00f11f5020e00780e480ff003c08f407d801e1eb201dc00f042d00e601c85351df900e656c852715b50076240806323fa12ba007c039007600e4007840700fa0074678927928d632ec68e8d3319361c2403f80a7048605547018cf6803b042401c801d001e0fdc03e811b03a201fc2ef80a70c0e076423880a32b12048c0548d89023236946b780830d7610bc07c8d828153328c00740a38072177c0c3807c810700e4007811909a6365201fc5dd0bae11240058418807301fc01c8285040900e6007804100724ef403f403990ae1f8400e800f00fe05543038cc2803b0074738800f007239bc98f92791cfa13dc6a6403980fa00e401f8e7c8073137c007401d801e101c05484d3263e39ba007c11b03a2028c2358147014601f4216811b03a211b422f80db001e38e474f8d1d1cb229342408d951b3621ac430801d0a02370200ec26300f9003e00784d5001e036c051811b03a2117c03e842d01061ea43cc85af0b62393c75e8e6d09fe120403f86a90d3e31aa007c0db0146046c0e8845f08da01f42168083016a393c75e8d331cda3a4c1fc8481014a49e4a558d9b1ac637bc08988730072092403f800f00ca007205ac0b524f213bc2ef40b58146046c0e8845f08da01f47468d1905a6364405a82631b79036e0518147010639f4738813b01b639ba0a3c0a3086201f209dc08309aa39f206dc07d24f210c46a684ef1ce1028e08d81d1014611c468280db02760b146be413b814602ec03e40db80fa036c14b8d7c81b7046c0e880a308e20b1468240a39c1e020c71582fb0146385c03e842f069a382406d8e0d1c4e182c07cc64f09021ea43cc85b100fe1aa40aa869f140e206414e87e70016112206dc11b03a2291c23281091bae389c1608d04814702a4041c08300fa00fc70b83471ace350a041c11b03a24c7c03e8431085a11b4235845f00fe090ca4c8155048a020c01d8039016a028c71c8e9f1cb239c4032864f0c06029424084b8816b01f403d8ccd1caa39bc7468aaf0902104c43140a380fa046c0e8931f086210b4236846b08be01fca4c808309ae00ea041c5af0b6234746978d111a2a346425b8d0a80fb028c03e8083016a35f403f842b1b06036c67b8cb906aa08cc6d240b581b6028c03e8cf7010602d43908a43007502d6051807d01062c340a38d3680fb06e409d80db010606e403e83551a0a383c07c807f0c1202d203ec07d1a0a34bc215807f1a163454146881b26f633b203ec2d31c4e10ac03f8e4900fa39ea0dcc0db196206e466083550fed06e60ef80db007632c206dc0db037233420efc4f709c233ac98f8cd28373020c06d811b03a211b4051807f02aa0bf47078d8d00860a3440d937d10421c243f9922d2531051e2708d91263e290a09dcc2500fd042608d846703a1036e08d81d108da028c2d785b100fe10dc20792e101b6245c238851f02760d44084413b82aa028c65c93911af904260aa811b03a23304146881b103e1f8467184711c4d02d60518cc11afa0bf45ff4083810602d470b80a31b2a042468e811b03a20b4c2358e9e821302d40848e16816b335c0518d95080e10d420788fd04fe0d42041c083027633ac0a380a319721c2403f81e502aa4df402180b51981051e10885ab0b5e081c3fe8b14827704ec2778cb4827749e426a8cd2816b028c65c811b03a211b445c4083810604ec05182110b5616bc1038b15032a0df41a380b51b520a3403f413b8d9a046c0e887a10f3216ac2d6813b067e06e40a3859f0ef611ac13941b9810616ac2d78b148277020c10885ab0b5e081c0ca8b14810704ec05180831b524c7c1a38d9109ae177a041c11b03a2020c1a380a908da11ac58c40838f321e9c2ef817101061c9209dc7990f4e1b3439241199b2249e469b4109823611b40e840a99ace02a47158d6309a649e474940a99ace13ac26a8d4324f2384a03ec0f900f9020e03f82430106206a051c345014609ec0538291027602a403f86070082055467e81b8815302a408d81d108d6028c14882150f520bb43cc82070d560ddc0878e3e8153028c03f8155052204ec053827b0686046c0e887a90f42083418d8cc105fa0cf41978de3074e046408484651c1a02a42d08dd681530fec12280a903ed04266fa82cb1c4d028e1a281df01460d0c08441df83be028c03f811b03a21ea43d087990b6211b419e83451c4e37d4660877b1c561d4423386a91c1e383434f8bd5050e32020efc0a703be0d1420383430b5e16b492985e5098e13dc95841df81460d0c1a28109867a046c0e887a10f3216ac103820d0b5a17c2051c343014e0cf4954811b03a211ac08483f719c20c6c103820d03be186c2d6846500fe16ac2cf8771277a096c42a832f15a2004c1898a450976028c17e81b989ee33aa051c7db014609246e74109840e08340ef85b102360744232807f042a33846fa8cc11c1a06e40848e0f01f2293c52a8287850e12042ab43558236) (ReplayFast.packedGroup 6 0xac4050817301fa4ff48178ed9204e0a3c07f820105324e3c9c08677275d0806100836d05f508065cc8cb281fb05cc00680fd05320b4c9c740fd80aa0b2415880a11e6205cc760828f001a03f4a9e4173801a0154050817303230ddc100417387c20b241588f1f27f202cc1bb818c80cb1c3c79a400daa8e09ec71f805505920ac4050801700ca0a6407e93fd03220ac49fe90271db203fc81795470532101c30384370c7251c41a9835b203a551c13d8e3f1186234417c8855001a1ad465b40fd9e623c7c7948ec127f2196c00d80b7054e05cc3588793074e0d6c198833328e23b3479a8f250c0a0a8a032d54700aa0ac4050829500ca4ff48179027201603f40c8c46f204103f631693fd1c7e1a6caa3827b0c0e1acc32282f505e6231c441867708e212c454e858120590196aa3809d14a20a5471f869b04f6015416482b101423cc478f8f291e3a0b449fc8f27016603f4791842d1e4a126c0328481155e219c3f58ddb05ea0bcc54840fd9e4e18b479486070d66191417a88c1118e1f744418aaf09623c9429a842f070d0156050904703224ff480f8247207e1a9407e836d00aa0a6417dd471196503f693680a1271e08049c08edb0cee11c414780ff14e603f4822424781420644123828d88de40e2123c0a1207e411c0c893fd203e551c71f869b00aa3b6c14c8407086e18e4a38837506e6022452886b10f5e0a3430383f701fe38fc34d954704f602849fe901f048e35c400b86531186234417c847110aa215c02f805d0d6a411442f887d116e359425886290c4e089c2aa405584f60a54234900d207a0b643599039085a40ec02a8aae8323549c0c882d3a6c208361bd80888323549c0508f210566407c32d82a727f202dc05995470d360284159901f05a2411c81f80fb0322083414c947126e23782106c27b052a10b4806868f20710646050903f207a40ec24d848115220bcc53c41878c0e501207eca6d0b0a293a061d4e90c8a0bd494240a185a60b1c16180a106da030c07e829928e2061c9fe8efb2262450c1569124830f0abc161866721c23bb415690d681fb030c16980a1070a02241f082c70586005c022809b052a023407e82d127fa02bc90381e5054a00b425f8231045a1264093818681fb0b1c15782c321c6199c870908b08d218b486c82fd1199030e16980a106da0b1416180fd1eae3d7c1688f5501860a647629471055a3d4a061c2951e7218b417d88cc81430b4c1f082c70586028418d832501e61cdc328823b271a03246e8803b01c2030c9fe81911df644c48a19437214a00d4304862d00c24a1410640c3858e0abc16190e31dda0c4c5cc846f2116030c86a4325863649b415782c3271e1ab49bf938126c24ff40ff879f0cce438477683a90cee0a2c07f8a6314e6297c53680ed149d0c6e16382c300060804082938d02060fcc3cb849f06260b449fe818f225644c489287850902477c5df4313858e0abc16190e30cce438486b84690d4a0a2c86c823789022efa100c045271e4dfc9c08237247902861f082c5058e0b0c00b80fd1ec23d5c7af93f9003602cc173818d271e3b149bf9361055a0804044868b0d123d4c050842885cf08ec08642d3858e0abc16182d305ce0c4c14c83250ca20c6c8718efb2262450c05782ad054a4494058833986b651c218dc299055e0b0c18d432585ce0b4c1898299055e0b0c71f86ad06374ff433390e11dda0ab486b831586ce51c2189c2af0586551ca6880f30d361ab49fe866721c23bb41458609006a0ab486b8b99211601843168cc885cf0b4c15782c305ce09ec04d82951c7e1a6c35693fd08d2199c870908b21b21824316864505fb230446387dd10b62abc86b842d19f24352173c2af0586551ca6880030d5a37149fe84690cce438486b90d905160b9a169c2c5058e0b0c07e8f611eae3d7c9fc865b003602dc15382d302163b14aa38e3f055a0a640b98f530d6251c43c98de085a70b0c16280fd05a23d54304828b0d4a0b4caa382951e7218b432282fb9182231c3ee885b155e3d4c216827285e308d4086427399f23d420c7c04500d609ca0c0c181031e00ea173c481056d0b4e16282c705a2026ca688003089a0adc16093fd0bf90b067aa8f5309023d5a15bccbd175d09ce6a580af0bd609cc152429d86a23d42146c469207900ae3038ccf090200ac460428781fa11bc1a890d484ff181c24091f7081107ae9fe933329a105ce00b879f2a8607acabc817284e7005c016827903520c9405841f190e207c2131c22d0075092659782f31651090eaa495c684673cc47948f2f1e5a16d435284b0842f0f8c18f80c90059085617f82f117c506b606d802c82c306b40d4802c8293058409840a18a8202820a0c141029204d2109c23501c600ea108c61904b108368ef8644840f01cc037803a840b0d148a383431f9a081427b911e840b0d0c7e68345228e10c4277913a83f707ec1a2904883f744948a182c51ec211b489f81fb118e220c898846323be16d48958481095507ee31588cd226107de303862b24f60c0c32141e5885a10bc0f2911f227613ac8a341e5885e44ec216911f09da0d1c7e641df83be07947fc84f11fad079626c84db1fbd077e606900483b71a2c41692052ac9076629b9340800f0f841b0835f000e02dc01d41d1a3e230ea007c00f056d01d60078074838f))))) (q (q (q (ReplayFast.packedGroup 6 0x44ea033d4611511010e00680670d1a1ac43c980a102f6146c0f8920f04160e9c2348203015e4b64237869b0cb60b0c16b867508e2062c98982730532010c84a911d1dea1824a744043808633e442e87f504fa3be4851912f01fe0184040427d842a1894316957d1dce426c8509099213a03fc2a98a6a84e7005c02293ef04ab0ab412641f180ce003434686b10fa61e4c22b80a102f6146c34d865b058619d4238846908de48140c5818303e20d4488e41f1a626005c3048351222a3bd488d9113006a03fc15191110c724b8421d81b30a16445c19d85530ca20c3c558418385be02bc28d865b07ce005c022806b005a06a41d38329024e06cc0958269020a03440c1809e83170b0c13d83010516095488e912f2252000c67c912310ae12040c5417b85860b147af8f570c120b0c162817b1e7209f400680670d360b5c3598f5108c23d5479c862d0d360b5c32294e911823b143ee8aaf085a3d4a0bdc17b0216026c16182c51ebe18247ab828b02f6042c0018f53199e231c42d800d00ce113c139417b85860b147af80a1001a0b7c12e80670d1a1ac47ab9361050e1f343e9817b052a3b1416282c30c120a2c01a82a31ea603fc033869b06a23d44235842b1eba07c42da8a9709622ae4543888528c21fd4618428785860b147af860905160034033868d0d623d5c3e687d3050e3b1401a80ff054629c45368f53058a0b0c29981f108560a72143c2c3058a3d5c304828b00063d4c66788c710b609ce006800327fe0b0c1628f5719f23d44235846108623d7416081f10b6a2ef210bc017042d08de35286b280cf003403380e3002e09cc3a282ed2a8602240f986d90e5608da139c0a1001a019c1618237050e099c134809b04f602bc28d865b002e1944139928b019619e4016832903650a1e0508237001a019c16180af0a36094c328825504e64a2c065846f03de39e2139c75508de11c42348617086e10ec90292e10a160d4488d912109b6445a12ac28b05123be2129c0af0a360b8407183e7002e011408281a1035204ac0ae81272a124a2c691423780ce0b14161800d1ebe042c04d860905163d5c08586a500064ffc7a98bbf199e0b04463846110b609ca10bc74505da19e404481f30db21caa08fc769023d019e11b80a108de146c161800d05ae019c88e9115051618243528217086e10ec77a80ff29d24254238846922364c4c902911315664b842a9850b222d085e11b80a108de0b0c0339115223a1824145800d05ae085c84a862d119a230446491f3104647fc12a4217815e146c9f781a507ce01ac14a821680cf0b0c03382531a1a0d42129c23700ce36742378253086d019e11b80a1015e146c00693ef034a0a1c6ce8066855b048c0f14067a7de0f9c4728067042d0a1e11b80a10a3602bc9f781a5001a0f9c0358d9d042f4fbc4728231042d093e14a8002846f0b0c1628f5f0142196c0068f570d4a08dc7a886190cf611ac2308f5d240a093c762842d08620b040f8845104c316d463c424f85860b147ab86a5055a03fc7a9842b03e21144124c5b5156d08de6938f5e843b18ac10a4217802e4fbc0dc821d0b35080698688d30323550c044818fab5a18cc06fc24f0e55028616182af21c20a2c143403780c200dc04087ed0fea47cc42e82610b9e230a006c0df014200349f286ad284e0644328818f05620b2c8188ee3210a41b416880af054a0a3c83280b104020a64a68926917aa03349f0420181e60ce4198905d1f4600cc00e418f81be064432887370142003435693e5002e35cc824818f056a407c05782a501620ce414c94d10476032c03a82168323028400694270d5a38fc9c78299070a0db40449471031e0ac416590311dc641b482e82d101fe419424c94a0831f003405090471db6412481f903b01fe0ad45ad901f0012080206fc0df014200349f286ad284e064404d810500060fcc3cb853b04920ac4165903120da4174168818f20ca1e1411b42498006028400694270d5a4f94824903f056a407c168818f056e04fc5df41918142003406f819127c9037e00686ad005738fc04d94d0801b00ac06f93fd001a0284124823b271a49a41f98d230fa211c4237843b01fa10dc91f850b195a0ae41588ed08573411426c9040849300ac00682b905e60ae406f93fd01420924158902f00563b64147800d0cee0334aaf83bd22650926015800d05720924179c2991c5e01fa124c2b90142411c0158edb051e037c00680a10cee0334238955f0492516482285852ab50ae601594d10532037c0b9c46f00ff0c5421b402b81be4ff400680a1002e026c082808b0206024c001866702e60f849c692691a460334238846f018a11a499580fd005a01fc01582b1205e40b48058f910d4a06f41428b388057411c80f903d207604fc0154173a7fa0284a68924b08d205cc15b82b12046120481242b7a07a120481d42158c0e399206fc0a10186003406f810a8243048415882c91e3d037e04d8003056e08ec9c6926907e6348c3c9879726560b9c75a853b01be4fe40d782b907521a941428ba9177e2f541db8214856f026c00180a129a237140b9821505620b2478f8f291e4a0b44123c4811e4d0856050903f1e4240ec1598481203e0806168903c82e7085415b40fda0720ac481040c3a08e0b24798405580c218b414780370c0e030a006c00d00aa) (ReplayFast.packedGroup 6 0x38c082809b00064ffc06f80af04a600b4836905d01b6058c8328481284e2efc17f9411188d037e0068047007e0b2c1588001006a005c818930d08a60642032c0df2b59011e0358001008a003400b8047240e0b7c170813e808f00fc16582b10002011401a8047206101060208214807f0194356803e8087038c082808b072a0bb401681a90f3e010a01fc035007e40340329049207e003416b90470d46180c142862d0c8a1acc460903923e610b40f6903a807f00d48238001008a005c01a806520920ad480f80af00d600b400682df207e1a8c1f38603029a03cc082809b01b6000c82093ff20760ff43158163207a0adc3278a07095e21ec3ee885f007e22da0b1c0af0cc649fc140845c829b000400b803500ca412415a901f015e01ac00682e105be4fbc09fc295008a239404f8231034d019601a8001001a01948234121955e219c43187eb10fe07b41808303095d019602283e7002e03bc032868d1c7a1ac411c879302424c24082809b030604ac2f0815d2a1104863468e3d008a08e49f784710cea060c901811f8406050a077d03f0d4a0b5c09f900d0d660a32032c01700ca114c04d8253040101960228047852a01ac472809f25ca0dbc6918276806320c41884001806a000400680e3021a08bc08582e7013600c434684570d624b648ec8793008e3c8403280c3a2660eec1de8b3c80cb00d4000810b00063c947948f21001a4ffc071810d046a08bc75a82e702420bfc1c5835b074e49fc1238b54808f0034018868d0d621e4c3ca800123b24b6434d810b0136000c01a80c301c6043411a8eb515920b9c6bb80f302420b2481f8047207210c482185211629011e303936f10ae21f41c584af06b60adc1d3927e80630034000810b0136000c9ff808b012600d406180e3021a08bc75a82e7024200c47908f291e4a1a94a17804707760bfc59c40479e42005c6238b6309020ed47938c2f01720b3c9454031801a0004085809b00064ffc01a80c301c635dc9f282c9207e1a9401890390862410c230846b056e09848224031806a0004085809b00060b2481d862b207e1a9400680e3021a08d411782e71aee181c0c3936f05fe215c62d8aff16c61f8407781f680170f9c0234001806a00c41648f2900163b0407f8f310d4a4f9408f800100ca3c8c02a8f1c823f3b047948f311e4a10dc2308f270902368475d84ae80cb00d401882c91e52002c76080ff1e621a949f280011e46019423f80c08203090401d40c182c639d2050c25d14de2ab413292eb151100061648f2901fe3cc414786a508563cb42358233110a220c3fa88c7000214dc12f4065a5c2101c21d850b1e56138478684df068e3cd202ecab714de292455384df09c2099411387bb2b962a22005c03500620b2402e8f251e623ca435293e5001a0b5c0058f230c0e028478e806d03da2094667400b9e6218ac79484311e5a11842358f271e5e12042da84ab10f6220c3ee885f118e22cc20a800b09fa13fc22484471e5617442a886431dae0192050c06b006a048400682e100620b24798805d1e4a18ac9ff8f290d4a4f9420386070866030405084570d624d843c987cd0202333c46088c70fba216c13f8f2701722e2c93f84650362512410a83a7005e07bc364812f0381040617f8301153a0edc1e0819307162a2cad48a528183181c00b827b012e333c46088c70fba216c13f8f2701722e2c93f8465005a06c43a39449074e130426540a18d4a239493681010d4a00c4164803527ca0c04552848103263c9c95c84651e1a079c79781bd2bc1017601a803105920034001827b1e623ca435282d7085a3c8c12786b31e39011e30b8251023e19ea018c0350062403409f800d27a63c849f290470c5a0b5c81f86a501f6061c81c80a11ab63b6a018c0350242003416f8f2127ca196c0238edb00ba40e430c803101ee411c1478017207e1a942358461208a481481e80a5003a40ec31c92e10422103421586fd20861a4c2da84b1110a1fd43fc8001018205b40b881b5029a3e4a02ecedb208e0b5c6ba8d7100ba40fa0bdc31128c2097a02ec607006203dc14786a526de2e84468885d10ae002c02f805d0ff220c43f0887d01820c4412f84b1043e14e4577923b109e06dc0fe4047806a3c849f2800d008e40e4823903f0d4a03ec2309205014310b42189043207e11ac2309045056e16d455291e31545011e01a904702424f940068f21207e181c16f83e70d4a03ec9b788570fc221f425780471ad2093c81d404788fe01ac00b827b00060adc0c68b8b24fe11940d88747208a15b402384f31f25010e11283a6806b010c16382c3006a429400682d70141039602a83091b75028616182c7228618b4304828b22621a9446694e911823bec8f981ed03ca449201ac0a1058e0b0c157804321c6003416f91430c120a2c1628f6101ca3bec01a817b223e3bec079914322621ab495992430d4a0a8c892846d227e10ac89d85b529be12c4462825e82f705ec072c2e105be02bc1f3804500d608e408280e501b63f3489a84e1223e11b426e913e8143010c35680a082f7101c61340b5815e02d40e7807301c9028602182c3058e450c89886a50c120a2c15790e3058a3d84693911f00a211b4903913f01423bec01a80ff05464494215913b1c0a0922050c42d0862028489d81fb228d028689f843109ce)) (q (ReplayFast.packedGroup 6 0x29041848afe808f011c000800b00ae571c5cc85e1265610da004c00916b5017e387826e808f0004023800102163ad4024829300d6000c02b95c703964ffc2f187fb002e11dc23e80b924fe11742b394330059011e02780e306860a4402b95c70bc2178caa1832f297638f49868daf008e07fc32881a90341011e071825d114e005c01d83a7020a1d1c21b843b00ee1e8c01681490a16107201fc291006b0d94138403180620bdc01a403180622d8a01acbdd076a2d0a018c3c1076a318c9418c2e801b0dfc044400b85220006000800b2bb600c40238031007e003400592250532245c000851b241e080c9bf820b0d1a00d422b86b10f260e9c02f80c3002e11c4067825480bf03bc82340318002002caed803080bb01741828301176a2ee42968bb080bb0d2c06982ff0e3900c601886ad0015010e82680ff1db900c6006800b000211a490284710cde1a3471e803f006a005c21b843b0c7201dc97082f90a1600c402e80cf005a05bc155804280bb4edc944404d877a1272018d3090ca20cec28d400b801a0004005803108de118c01f803505ae013476d9049201a40fc14186a3208e180ca74404d88da11bc16b82cb1dc6406483291fb2102018414180ff0242417421590850532509c83d810714de16d41dd80cd24862dfa018c00b0062011e01f8035001a0b5c02382cb1db640e48068061050651fc1934047a0ae3b8c80c8283006e03fc8364031801600fc01a800d05ae00c476d9039201a40fc07f8283006d00c60008471001a002c0188665007e00d41588065042e082c10182e3008e078c14c88e52bc2158c1e087cb1325011e10b8031295e005c0a593b68063038c10b401da09a1a9482a400b801a00c407180f3007e000406580cd0ca2490c996800b08de118c236803f006a509c02e8edb207e411c81e9045051e011c574804d0066007481d842b09d2410a023d045207a011c820405d806a509c01f82cb20da3b8c842906521020a3c02f8ae9009a00cc0de801d16fe41742da805c80bf42048329073008f15ac2a981ba8017002c01880f3007e00d4a1384370876017c02680471db640fc81c9047018211fc970850b09c24102023c00b00be01340008031018a005c065803f086e01dc0168035284e00349228651019a03cc165804720ae04bc270907280bf000401880c5002e032c01f843700ee00b4005851f006a509c00692450ca20334079825d05ae049409180471db640e48239041206a230c147885510ba215c5d0811110621f840bd811c808f147c01f8035001a0b5c1658ee320ae4214461828f10ba20c407e831125162d5a005c031001a00fc92280e3265a490c00080cd06ae194406280cb01e600d416b801708a6011c23484712406481428d9313086e10ec02d863900ee4b842928133001600b4285854102464a2c3aa86010142017c82c90bd20a5017e05a88c310ba20c407e8307060623445d0805f02ea200c456811f16c22d945af83a0823f0f040298c5f0742319207ed42f04f60c441de83bb170902d677284f11dbd028615c903880b711a490286510e6e03140658437087601dc970802d0a160c7c098404d806a3e8c1658f92806303f401f8001006a00341f38031009a0ac416590311dc60b7c90380b51f46016c231846d20ca4204019906d01fe4214a13828f003a13a482e805d885641ea02dc03f01fa00d402682cb1dc600341f38001056240c416f8031240e02d47d1803320ae41b477180ff210a509c28f843708760a3c15180c10c7201dc29280a108fe072428585410a7a0174839404d806203f401f8001006a00341f380171db640fc82480ff056a1a8c80f82df240e02d47c9804d0816118c2369205208a13d42748aa509ba412c82182b700b64102026c035007e3b6c00683e7000203f482482b5203e0b7c05a8f93006640fc35180ff05ae40e4931885d10ae20c443e84b1207240fc76d80ff208e10ec147852509e648ec188403181fa00fc0008035001a0b5c0268051019e047c1658ee30062415a093ca5307822a72018c2cb20da03fc8429427051e39d452d885d077600c208fcedb207e40e47c9904901fe18343518a5b207e3b6c07f9039208e0a3c09c8ba081fb00fc0008035001a0f9c0238e3d08de03f416f812708d203449028471016a047a0a1c6a501fe2a6209fc305060e0282093c001009a0034237803f006a11a42389205023f10dc21d92e10a164a2207ec001001a011c71e846f006a480c07e820b0406047c068813508e2078c09282b9056240b426c9028823f000401a846f01fa013408f82b1009a3e4423884f32059047e7c984f308e24112023c0172a86022432a818e807f0004006803f008e1ab496c8045244a483c101820b240e1a3471e851b08e209cc8f086b0808f011c98481050d5a1a3471e804504720f9c28d812b0352049c06fd401074d011eaa486ad0d1a38f4022823927de11c435887930306010e08f92e2807f0004022800d002e011ca57804300020034023803f059600d416b80df20da406409f827b0286415c84294270d65050e216846320ba4194090c481024104fe000800d295e4fbc1f388e5286208c410583790371037e0068001008e52bc02293ef08e2085c10181430269019600b903105d2550c04486550d2a0192023c03f059600040228035001a0f9c00b806b008e) (q (ReplayFast.packedGroup 6 0x2c0e580bb002600c2023d4d10486551a00bc0010016008c01b801707ce015c0238055006a012412d954305da082c1018379038d0156197837b01120bb41748563041600fc2d040478002002c0118037002e2394912920f0d1a082c0598047009202ec11c825b245e178c3c99433202d011e0058023000200dc00b88e5244a483c059820b0d1a015c01a84bb065e037a00bc01701c60bb4aa181f304b6004c024934f1cbe0cea01bc023001600040279253006e011caa4938e808f008c00080572552013c92985e3001600dc6a580ad097a1ab4082802b24da0fcc934879306860cbc1d28047014234a402a80cd009901560008285040a0ad4870404d97522e4c59c8bcd01da2f52023c2b1059650a201bd5430bc6005ca5782ed049a0ba415580e3063e481caa484bf11c900c69fc80708047000414b802306860d1402f803703ce1fec235800b00c200c4966403780160dfc044805f05d20df4000832f068a0d0c1bb8257052e008c13d8017014a38fc5408a510d361ab4023820904160694116846f00f21094213936301620be402686b1259a0b643ca879300aa00dc365830501fe12cc064404788de002c0118001052e0d0c052846906ee0dfc044805f05d238fc1be9363018e11c421d81e30b9a080c41680470a9d03265f484cf17c9011e14b8437084a108c023404d809a422a061c4370a2610ea058c69b0cee048c18282f517ba0edc5f740a5819a008a023c297086e011c21d40818a1a1c1a02fc37f01120df4000832f06860ddc12b82970046002c02f8081014a38fc08f86ac814b397c6c24081802e0bb412682032835017e057808100be06941524081802e0bb4126820b0406083c09881e308da166421b80fd087501c603080c90063041c04082b321c200c486a4035801600d4052807101020b348a18031223d02b600580c3014202c4056803121c20ad48a1402386ee008a061c2b1059642448808ef1006243aa058cefb056a3bb2056d0d5056a447a052cefb059a3b12040cf5f00623d42030c2b105923cdc7a48ec300623d0a02acef91dea08dc77b4037806e447489091150c0a1a94a74403585960b247648f8b1e7e3db4018c0e505ee0152011c0230d5a002c13d802300020d0c1a28297006238fc16b825706fe0224174920700c20c8c1be806506ce34a40408305006a4e8c5b1408197462d345448a9914b605441f592ff03b1018616582c91f163e3479f8ec91e3218143f88061006653a4415830928d900c61bf808900020a5c197834506fa0d0c011827b0016151432887ef010200c486d800b0142477c05290e31dda3edc87090e50c1600cc0b880550546437486a842b21ad029615a82d922863bec41a91468143422c15a90a48103017c99940719e720b34852405f815e02c4152404d9f6e438486a862d0081008e050800104ae09ec005837f06860df41a2832f052e022408e811f004619445408a511746013402f80c90d360204230812480bf02b406840238002002c050832f06fe022408e811f052e0d141be834306ce095c13d8071150229445d1804d0d36002c358879b0fa60904011846f08c2017c040c10702ae03bc061803300c202043f691f3014a0acc16c8ddb1ebd02967a090d9014a0452011c00b086e10ec03a8023019204960838125018700d40614125824a0acc16c80371ea1032684582b31e71008e06880230192144c0b5404d8cee0132038c00101420dfc044829702161ac42348793089a01c2077cfcb1f6e3f3c16c883480bf3b9c84d90a31f52429c01986050546425c21580ef00be427a038c29702161cdc197837d06860dfc062847108de01c42b784370876088c02381310bda108c2634115848a018401980810fda1fd4464811521de43441fd8a60822b47cc0198061048a18b46ed8d8b0c8a0f7c16d85d3022a1f6a091c2b108de048c0928ef31d9e13dc777412580c2049401980810fea2324093910309ee43a2093c62d00aa191430290ec824b3ef402a8fb8824742347d384f72125047e9fc85a1016e037a08ed225241e168410580de8143002c000837f065e02240508e3f05da0ba410585a125160472050c0a12665041e77682b31d8902861bf80890002095c00580a11c7e481c17440ef9dce3ea40b8909e814311bc0008469052e194414b843b086e0dfc04480d70e6e0df40628071008e108c69193510a9d01c621d843700e21094087823d0a9d011e197834304463ba42144031874600c41838b56807f1e4c1d3403581f603dc77b400b8142011c000800b01de4e3caa380350ff6061401f801b04d500d60e58011006903be00580a1020e45b4077411d8c361d52077c001023a047c000834300ae0d1407782cd2845047e000834300ae0b2c1648f6d1e320d1427b8f8c823b072c0088013065e0dec1b2808904ee348c3e586bf07e612ec22541078016011c47286ad0002002c02388e500ae072c05d8011068a0cbc0698e7904da0dac1b4868d002e0be421b843b0d621e4c3e986cb01fb142c2a740ef9ea23c3c27b8f6281a718dc2ea40c381fe3d5a060ca9d14a62a4c0e28a94809b013418282f517de0f045a1404d809a049a05ac4370876150401240a1808e0004027800b24a617842f1954301425524197938f11ca0d9425f82771b5e125a050d54301a2552471e938e80cb01941838b5080cb) (ReplayFast.packedGroup 6 0xc2a031c00d0d5a00343468f59053209a416b801f05be02e41088001018601c405b834106fa0dfc1bb832d07ce090401d8063053209a416b801f05be02e41088001018601c41a0832d001a1a341f384570d6210e475c8795081a0a7c07c86ca80c7153c28a80628173000405b837d06fe0ddc14c82df001a1a347ac8241017210ea061c765073e3ae205cc07107ce00ec061854e816f0034356810b0a360004237833f05320b5c00f805a816b0f9c0d1925681673cec7ba8f7102423dda040c03b02620fc4040807c81631cdc09840ad873a07341eb406796be0c1c5bd400d801a019619e800080ab1c0c37f81b2806b0b5c00f83e7053e0e740ad803a80430f3c1a7400d86ee003200bc23f035615ba006c37f001a005c01a931d0646000401091e90e1e00fe1a0819c8043005c01a802108620284000833f068200cc27b819c806b0034191802101120d3c14a82e90002074c0ee8021001a005c1b3837d07920f54032927f15ee14dc01f85c7006900861bf800d06460a6400b802124124c74132825d06fa01940338143183100861bf80ad053200340448e3d0646099412e800106fa019403380550de250b441c88d900420f5405885372b2502c654e830918c500860688051174650b441e8805112e054421d84370a4a103c99f817900424c9429e8c53159a2d72010d42d1072236455f8021291a050c90640ad86fe003400081d304060a64132825d002e02249018159022e014405640218cba0c1c01040ad864600041a0837d00ca09040338055086e1bc4a16843b081e20f441c85250a7a17042e1889711b21de499f959318a5003604d800c812330b462f8c550af64cbc04893e68143067ca6c40638a1e1b2a006d245001900762f18dae801b003400e403395e63c341668fa2803b4ccc986801d05320df40008341067e0dfc0ac826504ba005c13d958f01e6194499d846308da48142b7800980020eb405685250856153c27e8009058e00cc05a8b7b0166467c8d8918d0902311a019cfef15c600cc050861309ea301c031918c8013509c05880b516f6416c8318edf20fe002483440b5963e29dc64f40b396f648ea058d081211213d47d140ad815a0b1c05894f7238e473c27a8ffe81630c1c32340ada84e53dc15f401d80020df4196833f06fe38f414c826705ae007cac7801d019600b2050d1d31e1634fc8c8401d886e10ec328873701fa04c200bc017003a11bc000800d052a0cb405094b705d22b442d0403d9f323e847cb8f0d007a3e5200ec37f003900f601e86a50439029681782b31e61017e3488f2d056640aa02aca850612305200ec3770112005c14a82e90b420bb416b801f012e093404d801d064500861848a96803b005c04d809d00ca00041cd820f04060a54a5b802105ae0cfc1a0836707922b440988ba30eaa179400e827b0a6e00fc01a858b098e14f4018c055202641442a386b320f1007604d809d00ca01ec13d8537007e00d42e385cb085e1ebc00e82c506a23dbc78884f51ed1007629b8e8900621b4c819801d18c500c65ef813d20bd00861bf8001002e025c04d80891c7a03440eb88a308e20a5417487e50b41005e00b803106fe0a64132826901124ccc000833f065a0ddc1be832300ca02841e583d50042017c901406780020eb4182830700cd017e107820b00be10340988134804300043bb876d0eca18641f3807124fe23ac2b7805f08b614dc01f80a506122d8c628802118ad02965298a9500422a4a050c32d067e18643aa8c3b08d6480c105820303c20eac75c401786ee005a030c2d7003e0f9c155816500c101e61f3920302fa01c61ce80b7097501861ce803a80bf0b5c00f83e70eda19c433c813b0365015616283511ecd00fe00083ad060a0c1c15e8a88806b00041d680350612316caa98c62806b2a74aa98a96802f0dfc044803100020cfc02c837d065a00d414c826704ca09a416b801f07ce10dc21d8047240600fc3bb875508ca179490292e10a7a030c00b81d504c5011e105820f026a3ba492b403f8876149421b840f06fe02240188001067e01641be8341006a0a64132826904f60b5c00f83e7240600fc02380170a7a4b84383813f240a4f3405c839d073e01f42e180f925120b946db82c506a2050c7b240178482005a023c5e50eaa11d41e5927e802f10ec21b80470eca1db400b807c808f1f6475c839d073e00ec03e80c30e0d00fe1e48488806b4ccc018c46f06ee0a641348031006a02d4044829904d200c402a837d00ca00041968341067e00d4901820f041611c413d83e7086e10ec92b85110a1604c49448135055e36dc17281df026e206c40e8111007e011c3b2876d00f900d6134805505c200d202ac2d7003e0f9c00080e308a6096433d873908d21db421b843b240a4b842a0808908b500c614c826904f60004aa18031006a550c901800108e2185c19f84370876495c2859289055e0d440ef90ed09c6439a023c0cf1d7100fe1c68351219a0c5c87640359c7a000425d82df073a00d201bc71b0e4601f201ac3e707920df4234843708764814970853d0a260402018ce3d261a12ec16b801f067e016a011c3e702b6084a00bc5110e0d002e03495ac8003005c01b80010046015c023800b0ff600d4024825b0bc6550c15382a9030a02dc9c7823b065e00fc1f9400b802e00dc000802300ae)))) (q (q (ReplayFast.packedGroup 6 0x10c115807d010a0b74392833d067e00041cd839f05420b5c00f822b03e61b2c00688e50016019c5cd805880cf06740858033086213dc050405985c20a7c00688e501c6002c16b801f07ce000406580591146020c0d64059817a0d5c2928001075a245c017815f00b211b4231931300ce48ec5dd8bb7165e1b0c5d94059805e057c21b850b077e2b7459c8c1f2aed012e00688e501c60f9caa1807d05da0d84025405395ba2f2c59c94cd17a5012e00688e501c6550c17680a30f460e2c1ac82d7003e178416e94be808b28f41848adc805f03c45da401b814e09da005c065001500565dd830514e5004e53683091799002e000800b07a20f0c25d80e70e8a0b8400d800d26c2348c380400b8cb6003416b801f07ce000400983cb0eda19dc3b2867909762394005801b0b4201f4053805504ed004e00080130e8a039c25d839b05c6003407188e51eb2083c0178003002a1ac43ca87cd0c760d8c02187450282038c47282d7003e0be4107800101ce12ec1cd83c905c64f4c0018071012a070c126805d026213140c984b300a5010e006838a802700bc03582e105be00340018015000201c416b801f07ce004c17888e50d620da43ca8793252a17b40c08433009611ac230856f2422044c196818d02fe03e2009c00d005e01ac17082df000201c41f380450d623d643e68059013e004c25d83c90085016602282e10d621f343ca8f59005e0b7c0068003002a0004038926b15920f5c1cd829f00b211ac2188521162a000419f8341057e0b147c48f1509ea3e0a02ccac90d623d64006800300021f3403582d7003e024c219802d05ae007c19f838b026209b40314045805e01ac17082df001a00541f380011a46239494a8d77021a08bc1eb839f06d61f64069807c805f00041a0832d067e0054038800d0216239434686b11eb21e543c987cd005e11ac230856f008a483c2d089170406083c1e4836307160654292810b00020eb405f8058808b000403882df08d6003408588e50d1a1ac43c984610ade1f347ac8001067e19941f383ad008a010c0f0821900b60bfc18088f9153a02443698a9a80b700041d682d500b20c145dc8bb501862eea02cca65019229b2022c36900f24e82021c24107160d7c01d402f801a005408588e50d1a1ac43e6879500020d04196833f00b200bc9078917041e0d8c1c5820f04060654006810b11ca1a3435887cd0d363b34023862500860b141a880b28087010c10a80868087010c82c8a730da629c2017c00d11ca1a347ac800106820cb416b801f07ce00bc9ff93cd00ee1e8c14f83c9005a0d7c1b48241025500be00680cf11c900560008071001a0b5c00f83e7015e146c1e4805b0d1a1ac43e68015008a0d3c451802301c600ec0ae838a802b016c34686b10f9a1e542378469240a037c000851b073601c423881590ade003416b834101ca483c96c8917041e03ac05b8363071605b40178015039217b431284cd0181039623492050002146c1cd846f019f10ec21b92e10a1618e4072405b88de037c000851b07360564038800d05ae007c1f38d2311ca038c3a294bb001e041402d403183f2408200bcf250566408a006c00d0d1a4d8400686ad001a005c912826504d235b40068677001a005c971820b05ae007c000803107ae052c196820f244a01bc07380cf044604c430d837d04d203b434682d7003e1ac421c87950d7a0092076c00d0d1a3d6416b801f002e489413491d900c7018c17c40cf80020b5c00f800d002e4b8c01883d70296033c07640f9826200b2076c00d002e4b8c101820b01da10ea067c00100620f5c16b801f001a005c971814b0406082c06781e1065a4894134846b008d03de07d80ff1d820abc761404780b2011c21b40cf88de000401883d7001a0b5c00f801725c6052c196922504d210dc06780468063003401886ac81db11bc23581e08063003400b922504d24b8c10582d7003e000401880ed01df0cb41d540ed8cae1d0c0d940318cea003200bc00d08ae005c14b803081673d943f18f6a80630034356837f002e0274006868d1eb2037c000809b012e02dc14a83410b420f24038832d241e083c16b801f049a04c40768b150a9e039c9e9827b25ee1e54018405380020eb42cf8b8b00a60bbc059849480633d6400f80ef098a0be431d842d006103be2cf8b8b05de0afc059c42d058a02ca076c2d7003e025c006868d049a130c34682d7003e1ac43ca82f9084618ea072c2d7003e0be497b86fd0259037e19f8000818708a415d878b1c8903066db8d5f1f5902fe07680bf1efe3c4c27a8f78817f0c1405f80f716ce2d842c08f0080a703040648a5915762ac4029819a8183030454b40b78e9e146a048ca9d152e2a542bb81be802f000419e801680c7130c2a74017801a1ab414d829905be000419f832d06ee0dfc1be834100c60f241ea927f00e2146c25d80132212199414c826704ca09a4006868d05ae007c00083ad1eb202dc30c846b0d62078400b87af0432024405c80e507d6213c42488b11082037c06188ed0a6a1082048c001075a0c14048830501da4eec2ba858118b103b607d80ff1d963afc27a8ec681cb02e41f588491082032406fcab1265e2a32064d23b018715d418740b9952e2a1454d8a4106562a7205bc00d053209a43468f5905ae007c358843b086e1e543c9854f0a16) (q (ReplayFast.packedGroup 6 0x32cc000834106fe0df419f832d00160f5c23183ab0f261d1c23680071c7e4c04004c0071c7e534414c9471011214ec12e80f304f60022008c00729a201fc14c400fa8e210da005c0071c7e5344999800b000e000405783cb0549002e00394d106ce001c71f94d12666001ca6880010016003619e82988017001c6a585eb000202b4ad38dc702b202bc1688e3f29a2097413c9471023603840398109046a08f4250843708da4e741488001000e534419f800b05a238fc079827b06fe0d04004400b800e07ac71f4007801a002c003800100221a349128013002a4d8400740158f8e006c3b280a280271ab4008400f80320da40038011244a00641368013001a002c05d9309002a1a347ac92e3041e080c10583e700024ae435887930f9a003c1eb81e10682164c7a6805b0602008a00cc013001a002c05d800700224c243468f59244a0b5c00f92950bc217b400c838b25ae01740c9805e8027001c00892e30406082c0059309001a000c1f3846f0372064c219401180260044009820d000e002c009802505d2007401092d506de4a9a010c025000200848f5401d801a001c009836500390096986940f11a5004e0058007001a0f9c47280e3261a234c045808906d60baa008c3d10001002e005836500221ab4008800b0002004c00dc68d05ae007c1f3866d0f8e19cc3b2805500f9004e009800700224b8c10782030416002c912826d0d1a003416b801f07ce00043588793001e0f5c0a582f903c20c74235843b067a011a007c319001d004e003801100164894136846f087610dc012850b0d1a1ac43c98795000e489413682d7003e00041a08b3105f100460058007001a23941ae930c8017002c1bc800d000e002c00d82d7003e239491292e300de09dc2f085ed00320004006800b000e006c47292e3244a01bc13b85e1067a18dc2f683e7002247ac009800d000e002c00d80150022239491292e300de09dc34685ed0bc239e402b81af0d6204a407b8f4d00471b4c1a540118016001c006801b11ca48943d1801080370f9c11a801a803b348c3a090f68017002c1bd8001001a001c005808905d2480c3d1806f07a209dc9b08d23003a0d648f5401d8002002c1e780070112480c073800d0016007417487a301a2014421b401d87ce08ec00dc651028d002e003800d05ae007c00588e5244a4b8c03782770bc217b400c804280271d94054401199661ab2005c007001a0b5c00f83e70002038c98688d305d61e7caa1807303e6002c0088109039a4422008c06907ad002e32883210755001e00383790035001e00d83650002001c1e7801a800f0004006801b000e002c96a804928220f0c426809e8017006c1bd80110016000401f8001003600340058011002602240c283c324fe200498e80070e1e14a48f4401380224bec00d4011800e02bc9f794110035001e00d8379000e0d9400d40078036001c0f4800b001a0004356801100ae10dc21d87a327a6004c3e88541003a0bb407391070169007602b95432922008a009c5250f460a6c000808910020bb407383d1220e264c01b87b1006a578400983010606530c5448a49044e1572009c0450026264c00083ad2bc2009c454884107864daca0a830914c50046356931d24123064147801c800f0004019801b005e004400d8371086e004400081590036022400383ef07ce01f438280b4800f0224000801100360bb41f68006806b0f3c0004011803600040198011005f01441e79206803b1a9407f8a6e80230034019801b001600bc171818500020f444c98011003a245c0ac84370876149401b8013006a0f140ee939a806b02f401a95e0806f1f5c29e80b4806b00041d68189077e06641e18ba8805f0044000801b07860e52011c023086d0046000801b001a0f9c16f8033005e004413b85eb2a1d00be9038117005d00ce922801a805f0f140e68daf007617aca844015802a0bfc1808a9c8037006c00586ac803b03d492983c90039008e21d854115c9006e00688e50036038c17882d7003e02bc06580230132194200dc00d11ca038c935800d11ca00cc00582d7003e0f9c01b927f00d2006c9f8802f26a20004085847908ee1d9c3b78057006a01f4382843101b247a2017c8e5000201a493f9351053602f40ac80cb006a00bc0d58168805f00041d68039060e0c0c5d28b2f17664f04017403980020eb401c82ff18ae2d8c6308aff299a316a01cc001075a00e200dc00d11ca038c0198001006e01a4176927f00160f9c025810b08f201ac3b3876f0035012e3d1800102b236bc2f59295086e11b41c587c50dc21de201cc053005d00de01983cb000100d63e281188067003447280e3000200cc01a83d7019a02648844035846a038c1f3839d006a00ec065808f107d00ce00688e501c60004019926b07ad00ce00688e501c649ac00688e501c6012c3cb82ed00020e741f3803306d60d7c3ec823d007500ce1f3804b0f2e00041cf800d071600dc1a0833f067a002c01c819d006613bc8f4403980961e5c14f800d11ca038c17687a300020e2c3e783e7073e00dc21c833f0542002c06588a300c208e421980db08da0a0401c82ff0606314462b8b6318c6071462d4039807229f40a2404b801a2394071926b00020e7c150800b05ae007c1f3804b00b201541ae807c80b3002c00082a1073e012c16b801f07ce) (ReplayFast.packedGroup 5 0xb52006c089000e002404d8d232656000400583c30b420d941a083cf000614ec05d809301160264219800d003206bc7a686a5001e013400a8b9317522ce45e98bd5177e14f460f83df03321cbc10d870b0e1a059a007c01900da0a2c14282b320150036000832d067e0d941a083c3079e00a404480091a460fbc11d80bb017a040c2388469018a07d4006802d07c2022403e8525000e00249958001075a036c2a7851508b602040cb801120d6013417b800e80233eb4172928903be18b419b400d87c21e7461d80110bd206ac0d6856a80170224004809b0132001c00083ad29a2557caaa955d1eb2554caad400980121ab400680070016551c1bd8009000e002c00684552a8d008e02f80190e1e3d32010c031055e0b147a1400d86ee003200cc0a5055e0b147a4400d80ca002433b8007001600241bf80891eb20004006836728e20cfc00c9371086e0dfc540837d14a2006c29c808906ce51c4000834108c211ac24c802107924c8ca37801f003a06ba010ca8114a2006c29c80011d724c4c00f80bf0171007e00083ad060a032200ec01b01720bd42528be280375544182954e80330004006800702e5002e08580cd00121ab4085800905a6002c06e800727fa00240008e2f0cee0314065865126e20f5c1d58321063e0be40168427086d002e000800700121ab4085865127fa19dc9b880ef1d71002600380190216002c1b280088017002c0038019a71e0ddc0044013a9c6509c35186a50c21002e0048379001208ec1bd80890016000432884630786001c062846d08de0a9406b9443067a00241bd8001079e0f0c1e883e1000e538c1bb8013122e013400a82d505ee1a8c3528b9101d22e32005c007001254f4004800b04760004027824b0ca210dc21d810f04420ddcae385e106920cd491f850b0161002e00480072a7a002400083d10015005678d8adc8027081c138400f96522e440c48b968017003c48b80cd018a002c004823b07c2001c32887371ba2004c00a82a506f6538c1df800517262ce45df8ba917a62f545cf83df0d0a4db439787b10de250d200ac00107860022009c00907c208ec0668651086e01d439b8dd10876003c48b800b000e00042388d2311ba48fc0e485410786013417b8f1b172a2ca45c38acd172d00461f083ef00fa0f0c0e8400f8016002411d83e1000e09c432882068017001c00782988013001c71f94d126660194003830d000e53441b3800729a200041a0837f06fa0cfc14c94711c7e002c00893510ca210dc231846d02d20022008c00700021d943b682fb04ba229c1b08375011201f2005c007061a001c71f80110ca2534414c836728e2))) (q (ReplayFast.packedGroup 4 0x3ae4120800f02c20eaa007c00b0cde0004003800301124d84aa3836700122a047ac801b013a294429c86b10f3601ec1d682d100e2076cab2803b029e504ca8a801c801b0004005808926c24dc400393fd065a000c0049547012e52f41d583d708d211c42b7836706820a547ac801b013a29441138a810a720234358879501aa01ec33a866f08de031c016800d0866103c349801f0a6202e417a8be4801b0354217863b05f2018c365400b8012001c001938f000b0ddc01540038012001c000800b0d5a00ac1e88009000e00ac1bd80030012001c0158ac904760f840058001067a47ac1e1815480070024003802b0136002c0458099018a03340448009000614ec000833d000e0f0c1b282a504e2004ca718005001a1e1416382b50155003600a8bd317aa2ea45c98b9f16722efc3d883db03321cbc0a886f104361dca005c00b0cee0032005c00f06f6002a007c009000e026c006800b0f9a1ac413a87a5173602ec332809900f600041d6955f2aba556c11385350b02505c0df88ad0d9a200c39283e5086205e491d817702a613dc39d8bb0801b002c004800706f600aa005c0890002002c004809b0eda0f4400386b129a1002e044800b26c2001c004809b1a464cac000800b07de022405d809907861684006843108de11ac2e4805f001e) (q (ReplayFast.packedGroup 2 0x2400380048003000400583d10016000c00386771c7d002e0058003000e0dfcaee400b801a000419f83410012001c001800b01124d84aa38295067a09ec540869b001e0f242d08019004610c4217802106a2005c01e862b0081003e000832d0012001c001800b01124d84aa3808d012e02749b88f5901aa) (ReplayFast.packedGroup 0 0xe000c00080050d5a4e3a002c0010d5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38763 : (runProg 6 (evenMask 217) (s38763,get4 s38763 0) p38763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h86 h88 h90 h92 h100 h102 h104 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,Z7166,(R u1 Z3 1)⟩,⟨(R u79 Z743 79),Z4632,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5502,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6524 u116 116),Z2541,Z2541⟩⟩,⟨⟨(R Z164 u36 36),Z3692,Z7288,(R Z164 u36 36)⟩,⟨Z974,Z4811,Z974,Z974⟩,⟨Z1978,Z5836,Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6656,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z375,Z3926,(R Z7486 u116 116),Z375⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5010,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2203,Z6062,Z2203,Z2203⟩,⟨(R u127 Z3061 127),(R Z6865 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z600,Z4210,(R Z7776 u104 104),Z600⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5189,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u42 Z2360 42),Z6199,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3228,Z7026,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,Z7192,(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1798 100),Z5643,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2577 113),(R Z6560 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z194,Z3737,Z7349,Z194⟩,⟨Z1064,Z4878,Z1064,Z1064⟩,⟨Z2029,Z5870,Z2029,Z2029⟩,⟨(R u24 Z2872 24),Z6687,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4020,Z7696,(R u65 Z437 65)⟩,⟨(R u90 Z1268 90),Z5052,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2240,Z6088,Z2240,Z2240⟩,⟨(R u92 Z3113 92),Z6906,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z645 79),Z4326,Z7814,(R u79 Z645 79)⟩,⟨Z1490,Z5245,Z1490,Z1490⟩,⟨Z2401,Z6226,Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z7050 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,Z7242,(R u1 Z44 1)⟩,⟨Z810,Z4740,Z810,Z810⟩,⟨Z1886,Z5726,Z1886,Z1886⟩,⟨Z2665,(R Z6591 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R Z269 u38 38),Z3793,Z7390,(R Z269 u38 38)⟩,⟨(R u22 Z1086 22),Z4904,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2122,Z5992,Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z6714,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4076,Z7729,(R u90 Z488 90)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5090,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u100 Z2276 100),Z6131,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3162 127),Z6935,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4428,(R Z7841 u116 116),Z693⟩,⟨(R u22 Z1520 22),Z5290,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2493,Z6276,Z2493,Z2493⟩,⟨(R u63 Z3273 63),Z7081,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7267,(R u1 Z91 1)⟩,⟨Z940,Z4771,Z940,Z940⟩,⟨(R u102 Z1956 102),Z5750,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),(R Z6619 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3864,(R Z7441 u116 116),(R u79 Z331 79)⟩,⟨Z1168,Z4936,Z1168,Z1168⟩,⟨(R u42 Z2145 42),(R Z6020 u116 116),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u90 Z3004 90),(R Z6761 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4144,(R Z7750 u104 104),(R u79 Z550 79)⟩,⟨(R u92 Z1376 92),Z5144,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2319,Z6167,Z2319,Z2319⟩,⟨Z3203,Z6990,Z3203,Z3203⟩⟩,⟨⟨Z719,Z4504,Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5453,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6342,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z7139,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R Z7171 u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),Z4638,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5506,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z173,Z3701,Z7292,Z173⟩,⟨(R u24 Z982 24),Z4835,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1998,Z5856,Z1998,Z1998⟩,⟨(R u127 Z2837 127),(R Z6664 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3982,(R Z7581 u104 104),(R Z401 u104 104)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5032,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2214,Z6067,Z2214,Z2214⟩,⟨Z3071,(R Z6881 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z606,Z4236,Z7786,Z606⟩,⟨(R u92 Z1440 92),Z5210,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2372 u38 38),Z6204,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3235 63),Z7030,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7196,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z4708,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5651,Z1817,Z1817⟩,⟨(R u49 Z2596 49),Z6567,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,Z7356,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z4889,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2050,(R Z5942 u116 116),Z2050,Z2050⟩,⟨(R (R Z2906 u104 104) u116 116),Z6695,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4036,(R Z7709 u116 116),(R u65 Z447 65)⟩,⟨Z1280,Z5058,Z1280,Z1280⟩,⟨(R u42 Z2245 42),Z6093,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3125 63),(R Z6910 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4350,(R Z7823 u104 104),(R u79 Z656 79)⟩,⟨Z1497,Z5255,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6232,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z7057,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7246,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4748,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),Z5730,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2672 u36 36),Z6596,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z284,Z3800,(R Z7396 u116 116),Z284⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4916,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨(R Z2131 u106 106),Z5998,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z6729,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4098,(R Z7734 u104 104),(R u90 Z499 90)⟩,⟨(R u90 Z1331 90),Z5099,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u100 Z2286 100),Z6139,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3175,(R Z6943 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z697,Z4456,Z7845,Z697⟩,⟨(R u90 Z1532 90),Z5303,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2503,Z6288,Z2503,Z2503⟩,⟨(R u127 Z3293 127),Z7123,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z7274 u104 104),(R u65 Z116 65)⟩,⟨Z950,Z4778,Z950,Z950⟩,⟨(R u102 Z1960 102),Z5824,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u22 Z2768 22),Z6625,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R Z7450 u116 116),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),Z4958,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2149 42),Z6027,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3018,(R Z6776 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4148,Z7754,(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5166,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2342,Z6174,Z2342,Z2342⟩,⟨Z3214,Z6997,Z3214,Z3214⟩⟩,⟨⟨Z723,Z4532,Z723,Z723⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6436,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R Z7152 u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z7181 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4676,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1782,Z5600,Z1782,Z1782⟩,⟨(R u49 Z2549 49),Z6547,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z179,Z3718,Z7305,Z179⟩,⟨(R u92 Z998 92),Z4851,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2003,Z5860,Z2003,Z2003⟩,⟨(R u127 Z2847 127),Z6671,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4000,Z7688,(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1207 24),Z5043,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2223,Z6072,Z2223,Z2223⟩,⟨Z3092,Z6891,Z3092,Z3092⟩⟩,⟨⟨(R u92 Z610 92),Z4242,Z7796,(R u92 Z610 92)⟩,⟨Z1454,Z5218,Z1454,Z1454⟩,⟨(R u102 Z2382 102),Z6212,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3247 63),Z7038,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,Z7200,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4716,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1859 100),Z5662,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2632 113),(R Z6576 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7361,(R u65 Z227 65)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4894,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5956,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6702 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z455,Z4040,(R Z7716 u104 104),Z455⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5065,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2252,Z6099,Z2252,Z2252⟩,⟨(R u63 Z3136 63),(R Z6914 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4358,(R Z7828 u104 104),(R u79 Z660 79)⟩,⟨Z1503,Z5262,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6250,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7065 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7252,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4753,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),Z5740,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2717 49),(R Z6604 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3828,(R Z7420 u116 116),(R Z294 u86 86)⟩,⟨(R u22 Z1094 22),Z4920,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u42 Z2137 42),(R Z6004 u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u42 Z2971 42),Z6738,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u15 Z518 15),Z4112,Z7740,(R u15 Z518 15)⟩,⟨(R u90 Z1339 90),Z5124,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2295,Z6151,Z2295,Z2295⟩,⟨Z3195,Z6982,Z3195,Z3195⟩⟩,⟨⟨Z710,Z4468,(R Z7850 u116 116),Z710⟩,⟨(R u90 Z1539 90),Z5309,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2510 49),Z6308,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),Z7128,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,Z7279,(R u65 Z127 65)⟩,⟨Z964,Z4782,Z964,Z964⟩,⟨(R u102 Z1970 102),Z5828,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2787 102),(R Z6636 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z349,Z3878,(R Z7469 u104 104),Z349⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4965,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R u42 Z2153 42),Z6032,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3025 63),Z6791,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z580,Z4176,Z7759,Z580⟩,⟨(R u92 Z1427 92),Z5170,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2347,Z6189,Z2347,Z2347⟩,⟨Z3220,Z7004,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z730 15),Z4540,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1648,Z5484,Z1648,Z1648⟩,⟨(R u113 Z2533 113),Z6494,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3353,(R Z7156 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7186,(R u65 Z23 65)⟩,⟨Z758,Z4684,Z758,Z758⟩,⟨(R Z1788 u36 36),Z5607,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),Z6555,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3724,Z7345,(R u100 Z185 100)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4856,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z2024 u104 104),Z5865,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,(R Z6679 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z4006,Z7692,(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),Z5048,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨(R Z3097 u28 28),Z6899,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z621 15),Z4252,Z7804,(R u15 Z621 15)⟩,⟨Z1471,Z5235,Z1471,Z1471⟩,⟨(R u102 Z2389 102),Z6220,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3251 127),(R Z7046 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7238,(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z4728,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5698,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z6584,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7386,(R u65 Z239 65)⟩,⟨(R u22 Z1082 22),Z4899,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u42 Z2093 42),Z5964,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u49 Z2921 49),(R Z6708 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u42 Z472 42),Z4056,(R Z7724 u116 116),(R u42 Z472 42)⟩,⟨(R u90 Z1323 90),Z5070,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2261,Z6108,Z2261,Z2261⟩,⟨(R u127 Z3151 127),Z6921,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,Z4366,Z7833,Z688⟩,⟨Z1510,Z5266,Z1510,Z1510⟩,⟨Z2476,Z6264,Z2476,Z2476⟩,⟨(R u63 Z3269 63),Z7072,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z87,Z3635,Z7256,Z87⟩,⟨(R u90 Z905 90),Z4764,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1911,Z5746,Z1911,Z1911⟩,⟨(R u113 Z2732 113),Z6612,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3858,Z7436,(R u15 Z315 15)⟩,⟨(R u24 Z1130 24),Z4931,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2141 42),Z6015,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2992,Z6749,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),Z4130,Z7744,(R u15 Z531 15)⟩,⟨(R Z1366 u28 28),Z5137,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2312,(R Z6159 u116 116),Z2312,Z2312⟩,⟨Z3199,Z6986,Z3199,Z3199⟩⟩,⟨⟨Z715,Z4492,Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5432,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2516 49),Z6316,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3316,Z7132,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R Z7284 u116 116),Z139⟩,⟨Z969,Z4805,Z969,Z969⟩,⟨(R (R u102 Z1974 102) u104 104),Z5832,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2796 102),(R Z6646 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z366,Z3882,(R Z7480 u116 116),Z366⟩,⟨(R u24 Z1190 24),Z5006,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 Z2157 42),Z6038,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u127 Z3050 127),(R Z6836 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4188,(R Z7766 u116 116),(R Z590 u28 28)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5183,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2352,Z6194,Z2352,Z2352⟩,⟨Z3224,(R Z7018 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z735 15),Z4548,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5497,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6500,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7162,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R Z7167 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4634,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5503,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6528,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3694,Z7289,(R Z165 u36 36)⟩,⟨(R u24 Z976 24),Z4812,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1980,Z5853,Z1980,Z1980⟩,⟨(R u63 Z2821 63),Z6659,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z380,Z3976,(R Z7487 u116 116),Z380⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5011,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2204,Z6063,Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u92 Z601 92),Z4212,(R Z7781 u104 104),(R u92 Z601 92)⟩,⟨(R u92 Z1437 92),Z5190,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u42 Z2361 42),Z6200,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3229,Z7027,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z7193,(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4698,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1799 100),Z5644,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2593 u116 116),Z6562,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R Z7350 u116 116),(R u1 Z200 1)⟩,⟨Z1065,Z4879,Z1065,Z1065⟩,⟨Z2038,Z5882,Z2038,Z2038⟩,⟨(R u24 Z2875 24),Z6688,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4028,(R Z7702 u116 116),(R u65 Z440 65)⟩,⟨(R u90 Z1271 90),Z5053,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2241,(R Z6090 u116 116),Z2241,Z2241⟩,⟨(R u92 Z3116 92),Z6907,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4328,(R Z7818 u104 104),(R u79 Z646 79)⟩,⟨Z1494,Z5246,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6227,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7051,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z7243,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4745,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1887,Z5727,Z1887,Z1887⟩,⟨(R Z2668 u36 36),(R Z6592 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z275,Z3794,Z7391,Z275⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4906,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2125,Z5994,Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6716,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4078,(R Z7730 u116 116),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5091,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u100 Z2277 100),Z6132,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3163 127),Z6936,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4440,Z7842,Z694⟩,⟨(R u90 Z1527 90),Z5299,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2499,Z6280,Z2499,Z2499⟩,⟨(R u63 Z3274 63),Z7118,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7268,(R u1 Z92 1)⟩,⟨Z941,Z4772,Z941,Z941⟩,⟨(R u102 Z1957 102),Z5751,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2745 113),(R Z6620 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3866,Z7442,(R u79 Z334 79)⟩,⟨Z1171,Z4953,Z1171,Z1171⟩,⟨(R u42 Z2146 42),Z6022,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u90 Z3006 90),Z6762,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4145,(R (R Z7751 u104 104) u116 116),(R u79 Z551 79)⟩,⟨Z1393,Z5145,Z1393,Z1393⟩,⟨Z2326,Z6168,Z2326,Z2326⟩,⟨Z3208,Z6991,Z3208,Z3208⟩⟩,⟨⟨Z720,Z4508,Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5456,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6412,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,Z7144,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z7173,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4640,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5507,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2546 49),Z6539,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3708,Z7296,(R u100 Z174 100)⟩,⟨(R u24 Z983 24),Z4838,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1999,Z5857,Z1999,Z1999⟩,⟨(R u127 Z2840 127),Z6667,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3984,Z7584,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1199 24),Z5033,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2217,Z6068,Z2217,Z2217⟩,⟨Z3073,Z6883,Z3073,Z3073⟩⟩,⟨⟨(R u92 Z607 92),Z4238,Z7790,(R u92 Z607 92)⟩,⟨(R u92 Z1445 92),Z5211,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u102 Z2376 102),(R Z6206 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3237 63),(R Z7034 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,Z7197,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4710,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1846 100),Z5655,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2597 49),Z6568,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z7357,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z4890,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5943 u116 116),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6696,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4037,Z7710,(R u65 Z449 65)⟩,⟨Z1287,Z5060,Z1287,Z1287⟩,⟨(R u42 Z2246 42),Z6094,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3126 63),Z6911,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4352,(R (R Z7824 u104 104) u116 116),(R u79 Z657 79)⟩,⟨Z1499,Z5256,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6234,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z7058,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7247,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4749,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1896 u38 38),Z5731,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2673 u36 36),Z6597,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u102 Z286 102),Z3811,Z7397,(R u102 Z286 102)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4917,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨(R Z2133 u106 106),Z5999,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2961,Z6730,Z2961,Z2961⟩⟩,⟨⟨(R u90 Z502 90),Z4100,Z7735,(R u90 Z502 90)⟩,⟨(R u90 Z1332 90),Z5100,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2287,Z6140,Z2287,Z2287⟩,⟨Z3177,Z6944,Z3177,Z3177⟩⟩,⟨⟨Z702,Z4458,(R Z7846 u116 116),Z702⟩,⟨(R u90 Z1533 90),Z5304,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2504 u104 104),Z6291,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3294 127),(R Z7125 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R (R Z7275 u104 104) u116 116),(R u65 Z117 65)⟩,⟨Z960,Z4779,Z960,Z960⟩,⟨(R u102 Z1967 102),Z5825,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2774 u38 38),Z6627,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,Z7451,(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),Z4962,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2150 42),Z6028,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3019 63),Z6777,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z562,Z4160,Z7755,Z562⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5167,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2343,Z6175,Z2343,Z2343⟩,⟨Z3215,(R Z6998 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z726 15),Z4534,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1629 u28 28),Z5461,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2530 113),(R Z6440 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z7153 u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7183,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4678,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1785,Z5604,Z1785,Z1785⟩,⟨(R u49 Z2550 49),Z6548,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3719,Z7306,(R u100 Z180 100)⟩,⟨Z999,Z4853,Z999,Z999⟩,⟨Z2016,Z5861,Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6672,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z4002,Z7689,Z406⟩,⟨Z1235,Z5044,Z1235,Z1235⟩,⟨Z2224,(R Z6074 u104 104),Z2224,Z2224⟩,⟨(R Z3094 u28 28),(R Z6894 u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u92 Z611 92),Z4243,(R Z7797 u104 104),(R u92 Z611 92)⟩,⟨Z1456,Z5219,Z1456,Z1456⟩,⟨(R u102 Z2383 102),Z6215,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3248 127),Z7042,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,Z7201,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z4718,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5683,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u113 Z2633 113),Z6579,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R Z7378 u104 104),(R u65 Z232 65)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4895,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6703 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z459,Z4044,(R Z7717 u104 104),Z459⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5067,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u42 Z2254 42),Z6100,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3138 63),Z6915,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z669,Z4360,(R Z7829 u104 104),Z669⟩,⟨Z1504,Z5263,Z1504,Z1504⟩,⟨Z2454,Z6252,Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z7066,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7253,(R u65 Z69 65)⟩,⟨Z864,Z4757,Z864,Z864⟩,⟨(R u102 Z1901 102),Z5742,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),Z6607,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3829,Z7422,Z300⟩,⟨(R u22 Z1095 22),Z4922,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u42 Z2138 42),Z6008,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u42 Z2977 42),Z6742,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u15 Z519 15),Z4116,(R Z7741 u104 104),(R u15 Z519 15)⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨Z2300,Z6152,Z2300,Z2300⟩,⟨Z3196,Z6983,Z3196,Z3196⟩⟩,⟨⟨Z711,Z4470,(R Z7852 u116 116),Z711⟩,⟨Z1542,Z5310,Z1542,Z1542⟩,⟨(R u49 Z2512 49),Z6310,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3298 127),Z7129,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,Z7281,(R u65 Z128 65)⟩,⟨Z965,Z4783,Z965,Z965⟩,⟨(R (R u102 Z1971 102) u104 104),Z5829,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2790,(R Z6640 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z353,Z3879,(R Z7472 u104 104),Z353⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4980,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R u42 Z2154 42),Z6034,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3037 63),Z6792,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z587,Z4178,(R Z7760 u116 116),Z587⟩,⟨(R u92 Z1428 92),Z5178,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2348,Z6190,Z2348,Z2348⟩,⟨Z3221,Z7010,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z731 15),Z4542,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),Z5485,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2534 113),Z6495,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7157 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z7187,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4688,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),Z5628,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2574 113),Z6556,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3729,(R Z7346 u104 104),(R u100 Z186 100)⟩,⟨Z1023,Z4857,Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z5867,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,(R Z6680 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z4007,Z7693,(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),Z5049,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2236,Z6083,Z2236,Z2236⟩,⟨(R u92 Z3107 92),Z6900,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z622 15),Z4318,Z7807,(R u15 Z622 15)⟩,⟨Z1478,Z5236,Z1478,Z1478⟩,⟨Z2390,(R Z6222 u116 116),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z7047,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7239,(R u1 Z41 1)⟩,⟨(R u79 Z792 79),Z4732,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5699,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2645 u116 116),Z6587,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z244,Z3769,Z7387,Z244⟩,⟨(R u22 Z1083 22),Z4900,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2102,Z5968,Z2102,Z2102⟩,⟨(R u49 Z2932 49),Z6711,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u42 Z474 42),Z4062,Z7725,(R u42 Z474 42)⟩,⟨(R u90 Z1324 90),Z5071,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2267 u36 36),Z6112,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3152 127),Z6927,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,Z4368,Z7836,Z689⟩,⟨(R u22 Z1514 22),Z5267,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2477,(R Z6268 u104 104),Z2477,Z2477⟩,⟨(R u63 Z3270 63),Z7077,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7261,Z88⟩,⟨(R Z913 u86 86),Z4765,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1917,Z5747,Z1917,Z1917⟩,⟨(R u113 Z2733 113),Z6615,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3860,(R Z7437 u104 104),(R u15 Z318 15)⟩,⟨(R u24 Z1135 24),Z4933,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u42 Z2142 42),Z6016,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u90 Z2995 90),Z6753,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4132,Z7747,(R u79 Z539 79)⟩,⟨(R u92 Z1369 92),Z5140,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2313,(R Z6160 u116 116),Z2313,Z2313⟩,⟨Z3200,Z6987,Z3200,Z3200⟩⟩,⟨⟨Z716,Z4496,Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5439,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2517 49),Z6320,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7285,Z141⟩,⟨Z970,Z4807,Z970,Z970⟩,⟨(R u102 Z1975 102),Z5833,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2801 u86 86),(R Z6648 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u24 Z369 24),Z3883,Z7481,(R u24 Z369 24)⟩,⟨(R u24 Z1191 24),Z5007,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u42 Z2159 42),Z6040,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3051 127),Z6837,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z591 u28 28),Z4194,(R Z7767 u116 116),(R Z591 u28 28)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5184,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u42 Z2354 42),Z6195,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3225,(R (R Z7019 u104 104) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z737 15),Z4550,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5499,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6507 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,Z7163,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z7169,(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4636,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5504,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6532,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3696,(R Z7290 u116 116),(R Z166 u36 36)⟩,⟨(R u24 Z977 24),Z4827,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1983,Z5854,Z1983,Z1983⟩,⟨(R u63 Z2826 63),Z6660,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z3978,Z7488,Z390⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5030,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2211,Z6064,Z2211,Z2211⟩,⟨(R u127 Z3063 127),(R Z6867 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z602,Z4224,Z7782,Z602⟩,⟨(R u92 Z1438 92),Z5191,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2364,Z6202,Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R Z7028 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7194,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4700,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1800 100),Z5647,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2594,Z6563,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3746,Z7351,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z4880,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2039,Z5883,Z2039,Z2039⟩,⟨(R u24 Z2878 24),(R Z6691 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4032,Z7703,(R u65 Z441 65)⟩,⟨Z1273,Z5054,Z1273,Z1273⟩,⟨Z2242,(R Z6091 u116 116),Z2242,Z2242⟩,⟨(R Z3118 u116 116),Z6908,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4340,(R Z7819 u104 104),(R u79 Z647 79)⟩,⟨Z1495,Z5247,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6228,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7052,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,Z7244,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4746,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z5728,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2670 u36 36),Z6594,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u102 Z277 102),Z3795,Z7393,(R u102 Z277 102)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4910,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2128,Z5995,Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6720,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z496,Z4080,(R Z7731 u116 116),Z496⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5097,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2278,Z6135,Z2278,Z2278⟩,⟨(R u127 Z3164 127),(R Z6939 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,Z4448,(R Z7843 u116 116),Z695⟩,⟨Z1529,Z5300,Z1529,Z1529⟩,⟨(R Z2501 u104 104),(R Z6284 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3291 127),(R Z7121 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,Z7270,(R u1 Z104 1)⟩,⟨Z948,Z4773,Z948,Z948⟩,⟨(R u102 Z1958 102),Z5752,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2753,Z6622,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3868,Z7443,(R u79 Z335 79)⟩,⟨Z1174,Z4954,Z1174,Z1174⟩,⟨(R u42 Z2147 42),Z6023,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u90 Z3009 90),Z6763,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4146,(R Z7752 u104 104),(R u79 Z555 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5146,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2328,Z6170,Z2328,Z2328⟩,⟨Z3212,(R Z6994 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z721,Z4512,Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5458,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6416,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,Z7177,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4644,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5508,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2547 49),Z6540,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3710,Z7297,(R u100 Z177 100)⟩,⟨Z986,Z4845,Z986,Z986⟩,⟨Z2001,Z5858,Z2001,Z2001⟩,⟨(R u127 Z2841 127),Z6668,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3990,(R Z7612 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1201 24),Z5035,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2218,Z6070,Z2218,Z2218⟩,⟨Z3082,Z6884,Z3082,Z3082⟩⟩,⟨⟨(R u92 Z608 92),Z4240,Z7792,(R u92 Z608 92)⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨Z2377,(R Z6208 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3239 63),Z7036,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z7198,(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z4712,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1848 100),Z5659,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2598 49),Z6571,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z7359 u116 116),(R u65 Z225 65)⟩,⟨Z1075,Z4891,Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),Z5954,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6699,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4038,(R Z7713 u104 104),(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5061,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2248,Z6095,Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z6912,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4354,(R Z7825 u104 104),(R u79 Z658 79)⟩,⟨Z1500,Z5257,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6236,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z7062,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R Z7250 u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4750,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5738,Z1897,Z1897⟩,⟨Z2700,Z6599,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),Z3813,Z7413,(R u102 Z288 102)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4918,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R Z2134 u106 106),Z6000,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,Z6731,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u106 106),Z4104,Z7736,(R Z507 u106 106)⟩,⟨(R u90 Z1333 90),Z5101,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u100 Z2288 100),(R Z6144 u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3183,Z6945,Z3183,Z3183⟩⟩,⟨⟨Z705,Z4460,(R Z7847 u116 116),Z705⟩,⟨Z1536,Z5307,Z1536,Z1536⟩,⟨(R Z2505 u104 104),Z6292,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3295 127),Z7126,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R Z7276 u104 104),(R u65 Z118 65)⟩,⟨Z961,Z4780,Z961,Z961⟩,⟨(R u102 Z1968 102),Z5826,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2781,Z6628,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z344 79),Z3875,Z7452,(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),Z4963,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2151 42),Z6030,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3023 63),Z6782,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z565,Z4168,(R Z7756 u116 116),Z565⟩,⟨(R u92 Z1425 92),Z5168,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2344,Z6176,Z2344,Z2344⟩,⟨Z3218,Z6999,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z727 15),Z4536,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u92 Z1644 92),Z5462,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2531 113),Z6447,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R Z7154 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7184,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),Z5605,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2551 49),Z6551,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3721,Z7343,(R u100 Z182 100)⟩,⟨(R u92 Z1004 92),Z4854,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2019,Z5863,Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6675,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4004,(R Z7690 u104 104),(R u1 Z408 1)⟩,⟨(R Z1259 u26 26),Z5045,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2225,(R Z6076 u104 104),Z2225,Z2225⟩,⟨(R Z3095 u28 28),Z6896,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z613,Z4244,(R Z7802 u104 104),Z613⟩,⟨Z1466,Z5220,Z1466,Z1466⟩,⟨Z2384,Z6216,Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z7043,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,Z7216,(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z4720,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5693,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R (R Z7380 u104 104) u116 116),(R u65 Z233 65)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4897,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨(R u42 Z2084 42),Z5960,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2912,(R Z6704 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z460,Z4048,Z7721,Z460⟩,⟨(R u90 Z1319 90),Z5068,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u42 Z2255 42),Z6103,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3140 63),Z6916,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4362,(R (R Z7831 u104 104) u116 116),Z671⟩,⟨(R u22 Z1508 22),Z5264,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2465,Z6256,Z2465,Z2465⟩,⟨(R u63 Z3267 63),Z7067,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R Z7254 u116 116),(R u65 Z70 65)⟩,⟨(R Z888 u26 26),Z4760,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1905 102),Z5743,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2727 113),Z6608,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3830,Z7434,(R u15 Z308 15)⟩,⟨(R u22 Z1096 22),Z4925,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u42 Z2139 42),Z6011,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u42 Z2979 42),Z6747,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u15 Z524 15),Z4120,Z7742,(R u15 Z524 15)⟩,⟨Z1356,Z5134,Z1356,Z1356⟩,⟨Z2303,Z6155,Z2303,Z2303⟩,⟨Z3197,Z6984,Z3197,Z3197⟩⟩,⟨⟨Z713,Z4472,Z713,Z713⟩,⟨(R u90 Z1545 90),Z5311,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2514 49),Z6311,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),(R Z7130 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z7282,(R u65 Z129 65)⟩,⟨Z966,Z4800,Z966,Z966⟩,⟨(R (R u102 Z1972 102) u104 104),Z5830,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2791 102),(R (R Z6642 u104 104) u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z360,Z3880,Z7475,Z360⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4991,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨(R u42 Z2155 42),Z6035,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3045 127),Z6829,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4180,Z7762,(R Z588 u28 28)⟩,⟨(R u92 Z1429 92),Z5179,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u42 Z2349 42),Z6191,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3222,Z7011,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z732 15),Z4544,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z6496,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7158,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7189,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),Z5638,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2575 113),(R Z6558 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3733,Z7347,(R u100 Z187 100)⟩,⟨(R u22 Z1025 22),Z4858,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2027 u104 104),Z5868,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u24 Z2866 24),Z6683,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4008,(R Z7694 u116 116),(R u1 Z426 1)⟩,⟨(R u90 Z1265 90),Z5050,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨Z3109,Z6901,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z631 15),Z4320,Z7811,(R u15 Z631 15)⟩,⟨Z1481,Z5243,Z1481,Z1481⟩,⟨(R u102 Z2394 102),(R Z6223 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3253 127),Z7048,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z7240,(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z4734,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨Z2652,Z6588,Z2652,Z2652⟩⟩,⟨⟨Z247,Z3773,Z7388,Z247⟩,⟨(R u22 Z1084 22),Z4901,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2109,Z5990,Z2109,Z2109⟩,⟨(R u113 Z2940 113),Z6712,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4064,Z7726,(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5072,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u100 Z2273 100),Z6120,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3153 127),(R Z6929 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,Z4424,(R Z7837 u116 116),Z690⟩,⟨(R u22 Z1515 22),Z5288,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2478,Z6272,Z2478,Z2478⟩,⟨(R u63 Z3271 63),(R Z7079 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z7263,(R u1 Z89 1)⟩,⟨Z917,Z4767,Z917,Z917⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6616,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,Z7439,(R u15 Z320 15)⟩,⟨Z1142,Z4934,Z1142,Z1142⟩,⟨(R u42 Z2143 42),(R Z6018 u116 116),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u90 Z2998 90),Z6754,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4140,(R Z7748 u104 104),(R u79 Z543 79)⟩,⟨(R u92 Z1370 92),Z5142,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2315,Z6163,Z2315,Z2315⟩,⟨Z3201,Z6988,Z3201,Z3201⟩⟩,⟨⟨Z717,Z4500,Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5443,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6331,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7134 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z158,Z3690,Z7286,Z158⟩,⟨(R u24 Z971 24),Z4809,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5834,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2806,(R Z6652 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z371,Z3885,Z7484,Z371⟩,⟨(R u24 Z1192 24),Z5008,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6842,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z593,Z4196,Z7770,Z593⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5186,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u42 Z2355 42),Z6196,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3226,(R Z7020 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z741 15),Z4552,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5500,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6508 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3412,(R Z7164 u116 116),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,(R Z7170 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),Z4637,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6535,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3697,(R Z7291 u116 116),(R Z167 u36 36)⟩,⟨Z980,Z4834,Z980,Z980⟩,⟨Z1989,Z5855,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z6663 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3980,Z7578,(R Z400 u88 88)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z5031,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2212,Z6066,Z2212,Z2212⟩,⟨Z3068,Z6873,Z3068,Z3068⟩⟩,⟨⟨(R u92 Z605 92),Z4232,Z7783,(R u92 Z605 92)⟩,⟨(R u92 Z1439 92),Z5209,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u42 Z2367 42),Z6203,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3233 63),Z7029,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R Z7195 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4704,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1801 100),Z5650,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2595 49),Z6564,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3756,Z7352,(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),Z4881,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,Z5939,Z2040,Z2040⟩,⟨Z2880,(R Z6692 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z4034,Z7704,(R u65 Z446 65)⟩,⟨Z1274,Z5056,Z1274,Z1274⟩,⟨(R u42 Z2243 42),(R Z6092 u116 116),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3124,Z6909,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R Z7822 u104 104),(R u79 Z648 79)⟩,⟨Z1496,Z5254,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6231,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z7053,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7245 u116 116),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4747,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z5729,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2671 u36 36),Z6595,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u102 Z282 102),Z3799,(R Z7395 u116 116),(R u102 Z282 102)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4913,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨(R Z2130 u106 106),Z5996,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6727,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z497 90),Z4092,Z7732,(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5098,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u100 Z2285 100),Z6136,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3166 127),Z6941,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z696,Z4452,Z7844,Z696⟩,⟨Z1530,Z5301,Z1530,Z1530⟩,⟨(R Z2502 u104 104),Z6286,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3292 127),Z7122,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R Z7273 u104 104),(R u65 Z115 65)⟩,⟨Z949,Z4776,Z949,Z949⟩,⟨(R u102 Z1959 102),Z5823,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u22 Z2762 22),Z6623,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3869,Z7447,(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),Z4955,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2148 42),Z6024,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R Z3012 u106 106),Z6768,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4147,(R Z7753 u104 104),(R u79 Z556 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5147,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2329,Z6172,Z2329,Z2329⟩,⟨Z3213,Z6996,Z3213,Z3213⟩⟩,⟨⟨Z722,Z4524,Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5459,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6428,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7178,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4648,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6544 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z178,Z3716,Z7302,Z178⟩,⟨(R u24 Z989 24),Z4846,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2002,Z5859,Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z6669,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3992,Z7629,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z5042,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2219,Z6071,Z2219,Z2219⟩,⟨Z3085,Z6890,Z3085,Z3085⟩⟩,⟨⟨Z609,Z4241,Z7793,Z609⟩,⟨Z1452,Z5216,Z1452,Z1452⟩,⟨Z2378,Z6211,Z2378,Z2378⟩,⟨(R u63 Z3242 63),Z7037,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z7199 u116 116),Z35⟩,⟨(R u79 Z786 79),Z4714,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1853 100),Z5660,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2610 49),Z6572,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7360,(R u65 Z226 65)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4892,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5955,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6700,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4039,(R (R Z7715 u104 104) u116 116),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5062,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2249,Z6096,Z2249,Z2249⟩,⟨(R u63 Z3128 63),Z6913,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4356,(R Z7826 u104 104),(R u79 Z659 79)⟩,⟨(R u22 Z1502 22),Z5260,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7063,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,Z7251,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4751,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),Z5739,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),Z6600,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,Z7417,(R u102 Z291 102)⟩,⟨(R u22 Z1093 22),Z4919,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2135,(R Z6002 u104 104),Z2135,Z2135⟩,⟨(R u42 Z2968 42),Z6733,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z512,Z4108,Z7737,Z512⟩,⟨(R u90 Z1334 90),Z5116,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2291 u106 106),Z6148,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3194,Z6969,Z3194,Z3194⟩⟩,⟨⟨Z708,Z4464,Z7848,Z708⟩,⟨(R u90 Z1538 90),Z5308,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2509 49),Z6300,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),Z7127,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,Z7278,(R u65 Z126 65)⟩,⟨Z962,Z4781,Z962,Z962⟩,⟨(R u102 Z1969 102),Z5827,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2782 102),(R Z6632 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3876,(R Z7465 u116 116),(R u79 Z346 79)⟩,⟨Z1181,Z4964,Z1181,Z1181⟩,⟨(R u42 Z2152 42),Z6031,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3024 63),Z6783,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z574,Z4172,Z7758,Z574⟩,⟨(R u92 Z1426 92),Z5169,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2345,Z6184,Z2345,Z2345⟩,⟨Z3219,Z7000,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z729 15),Z4538,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u92 Z1645 92),Z5463,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2532 113),Z6448,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R (R Z7155 u104 104) u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7185 u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4682,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),Z5606,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2572 113),Z6552,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3722,Z7344,(R u100 Z183 100)⟩,⟨(R u92 Z1010 92),Z4855,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2022,Z5864,Z2022,Z2022⟩,⟨(R u127 Z2852 127),Z6676,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4005,Z7691,(R u1 Z411 1)⟩,⟨(R Z1260 u26 26),Z5047,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,Z6079,Z2229,Z2229⟩,⟨(R Z3096 u28 28),(R Z6898 u116 116),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z618,Z4248,Z7803,Z618⟩,⟨Z1470,Z5221,Z1470,Z1470⟩,⟨(R u102 Z2388 102),Z6219,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3250 127),Z7044,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,Z7222,(R u1 Z39 1)⟩,⟨(R u79 Z790 79),Z4724,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5694,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),Z6583,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R Z7381 u104 104),(R u65 Z237 65)⟩,⟨(R u22 Z1081 22),Z4898,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u42 Z2089 42),Z5962,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u49 Z2920 49),(R Z6707 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u42 Z463 42),Z4052,Z7722,(R u42 Z463 42)⟩,⟨(R u90 Z1322 90),Z5069,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u42 Z2258 42),Z6104,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3149,Z6917,Z3149,Z3149⟩⟩,⟨⟨Z680,Z4364,(R Z7832 u104 104),Z680⟩,⟨(R u22 Z1509 22),Z5265,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2475,Z6260,Z2475,Z2475⟩,⟨(R u63 Z3268 63),Z7071,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,Z7255,(R u65 Z71 65)⟩,⟨(R u90 Z904 90),Z4763,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1906 102),Z5744,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2731 113),Z6611,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,Z7435,(R u15 Z309 15)⟩,⟨Z1129,Z4926,Z1129,Z1129⟩,⟨(R u42 Z2140 42),Z6012,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u42 Z2982 42),Z6748,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u15 Z525 15),Z4124,Z7743,(R u15 Z525 15)⟩,⟨(R Z1364 u28 28),Z5135,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,Z6156,Z2304,Z2304⟩,⟨Z3198,(R Z6985 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z714,Z4484,Z714,Z714⟩,⟨(R Z1550 u86 86),Z5312,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2515 49),Z6312,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3300 127),Z7131,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7283,(R u65 Z130 65)⟩,⟨Z967,Z4802,Z967,Z967⟩,⟨(R (R u102 Z1973 102) u104 104),Z5831,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2793 102),(R (R Z6644 u104 104) u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u24 Z365 24),Z3881,Z7479,(R u24 Z365 24)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5004,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R u42 Z2156 42),Z6036,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3049 127),(R Z6832 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z589 u28 28),Z4184,Z7765,(R Z589 u28 28)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5180,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2351,Z6192,Z2351,Z2351⟩,⟨Z3223,(R Z7017 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z734 15),Z4546,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6499,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z7159,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7191,(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4694,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),Z5640,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2576 113),(R Z6559 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z188,Z3735,Z7348,Z188⟩,⟨Z1063,Z4877,Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z5869,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2871,Z6684,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),Z4018,Z7695,(R u65 Z434 65)⟩,⟨(R u90 Z1267 90),Z5051,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2238,Z6087,Z2238,Z2238⟩,⟨(R u92 Z3110 92),Z6902,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z634 15),Z4322,Z7813,(R u15 Z634 15)⟩,⟨Z1482,Z5244,Z1482,Z1482⟩,⟨(R Z2397 u106 106),(R Z6224 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3254 127),Z7049,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R Z7241 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z4736,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,Z5704,Z1885,Z1885⟩,⟨Z2658,(R Z6590 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u22 Z261 22),Z3774,(R Z7389 u116 116),(R u22 Z261 22)⟩,⟨(R u22 Z1085 22),Z4902,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2121,Z5991,Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z6713,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z486,Z4072,Z7728,Z486⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5089,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2275,Z6128,Z2275,Z2275⟩,⟨(R u127 Z3154 127),Z6930,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,Z4426,Z7839,Z691⟩,⟨Z1516,Z5289,Z1516,Z1516⟩,⟨Z2479,Z6275,Z2479,Z2479⟩,⟨(R u63 Z3272 63),Z7080,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,Z7264,(R u1 Z90 1)⟩,⟨Z922,Z4769,Z922,Z922⟩,⟨(R u102 Z1955 102),Z5749,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2739 113),(R Z6618 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,Z7440,(R u79 Z328 79)⟩,⟨Z1167,Z4935,Z1167,Z1167⟩,⟨(R u42 Z2144 42),(R Z6019 u116 116),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3002,Z6760,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z545 79),Z4142,(R Z7749 u104 104),(R u79 Z545 79)⟩,⟨(R u92 Z1375 92),Z5143,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2318,Z6164,Z2318,Z2318⟩,⟨Z3202,(R Z6989 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z718,Z4502,Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5450,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6338 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3691,(R Z7287 u116 116),(R Z163 u36 36)⟩,⟨Z973,Z4810,Z973,Z973⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6655,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z372 24),Z3886,Z7485,(R u24 Z372 24)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5009,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2191,Z6059,Z2191,Z2191⟩,⟨(R u127 Z3057 127),Z6847,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u92 Z599 92),Z4204,Z7775,(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5187,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2358,Z6198,Z2358,Z2358⟩,⟨Z3227,(R Z7021 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z742 79),Z4628,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5501,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6512,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,Z7165,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38763 ok38763)
