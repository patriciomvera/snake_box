import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s38561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 945832893065330700) (lf 57349)) (node (lf 6509830173) (lf 8855256889685120040976) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 7084369475098456277038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028456) (lf 122610042732592) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 15944059559941) (lf 3342661) (lf 8707836061681529323540) (lf 15944059559941)) (node (lf 128654538793098) (lf 6862972505321892069400) (lf 128654538793098) (lf 128654538793098)) (node (lf 1728595) (lf 9298140903429819285568) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 990900776048754758) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 3539313) (lf 972885277557686320) (lf 14161436819)) (node (lf 499763) (lf 8043564128240474112028) (lf 499763) (lf 499763)) (node (lf 6510288921) (lf 122609640030216) (lf 6510288921) (lf 6510288921)) (node (lf 16577650871) (lf 1062977068226936936) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 1008913531800387648) (lf 8560280145480326545468) (lf 12550627475)) (node (lf 4094124077) (lf 9150512894450206359592) (lf 4094124077) (lf 4094124077)) (node (lf 106389051217826615441096736) (lf 1004411578487455764) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 139104664527069) (lf 1098987168514752520) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3490067) (lf 9002758786880050085908) (lf 872488965)) (node (lf 15101075617) (lf 8855364976076177129488) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 9150512897748741242926) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712016041) (lf 972882534818578482) (lf 16712016041) (lf 16712016041))) (node (node (lf 5301739535) (lf 3178833) (lf 8560136018197622521894) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 7600923333064909127704) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 8855446074954330406990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837160) (lf 1044946177043005514) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85771907383428) (lf 3383707) (lf 127550328799280) (lf 85771907383428)) (node (lf 1107989974220161190) (lf 8265006121918684200988) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398278219) (lf 1004384090159480844) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360920) (lf 1044912086343319560) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86322065875085) (lf 7895891089861657165840) (lf 9002983993249698086980) (lf 86322065875085)) (node (lf 106115557187741) (lf 981880382318559276) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 1098983322371915796) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 6272559594774731063308) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 7231970434992514236436) (lf 4765048839)) (node (lf 127005338443943) (lf 702645107706527768) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 8265069186607118663734) (lf 15906611397) (lf 15906611397)) (node (lf 68727060930667) (lf 1099000917242314812) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361898509) (lf 3391835) (lf 7231970447087142141994) (lf 44531361898509)) (node (lf 26941189333009) (lf 8265123213309972791320) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852466197) (lf 9298239996915272777818) (lf 7852466197) (lf 7852466197)) (node (lf 16846315731) (lf 129749620613200) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 83567380365336) (lf 7231970451485188653106) (lf 14429642899)) (node (lf 991297) (lf 9150666010240467468316) (lf 991297) (lf 991297)) (node (lf 6510321755) (lf 909832137485139980) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 1044926379994693640) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414155484147122316) (lf 9297861653864642740240) (lf 8560280157574954451026) (lf 8117414155484147122316)) (node (lf 1564859) (lf 981886979388424236) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 105014769352746) (lf 15906709733) (lf 15906709733)) (node (lf 1958111) (lf 9002758782482003574796) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1812045835) (lf 3359035) (lf 9002893894868871446548) (lf 1812045835)) (node (lf 3288670217) (lf 8264898033328603856920) (lf 3288670217) (lf 3288670217)) (node (lf 113813078204559) (lf 9298122885732774887482) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 1044942872669577284) (lf 16980484325) (lf 16980484325))) (node (node (lf 10738606222) (lf 3342691) (lf 972875381952888880) (lf 10738606222)) (node (lf 91882494582086001678942224) (lf 9297915703657241051164) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748119) (lf 105014769303560) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908754148) (lf 990910678095855704) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 972865490711134356) (lf 105557411594275) (lf 8560172059089269456956) (lf 972865490711134356)) (node (lf 103916399648923) (lf 9150368779262130241576) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 1062954524816015372) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 1098976173398310920) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564833) (lf 963849490866208784) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 1117005965339246636) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1044957720505810986) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 801717704855011340) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 1062926485121794060) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 9150422809263519252496) (lf 4362346513) (lf 4362346513)) (node (lf 15638143173) (lf 7084387489496965791790) (lf 15638143173) (lf 15638143173)) (node (lf 16712016103) (lf 129755190755376) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887652997285959254020) (lf 3293511) (lf 8707908119275567382548) (lf 9887652997285959254020)) (node (lf 26941055131661) (lf 8264925054926368129048) (lf 26941055131661) (lf 26941055131661)) (node (lf 7718264915) (lf 9150666030031676768320) (lf 7718264915) (lf 7718264915)) (node (lf 70926084186217) (lf 1062958376529264710) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946329107) (lf 3449251) (lf 1098986069003108400) (lf 1946329107)) (node (lf 7852236851) (lf 9297942725255005323292) (lf 7852236851) (lf 7852236851)) (node (lf 15101272279) (lf 122610311200776) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077785) (lf 1099005860212703327) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698373275) (lf 1008919579315667022) (lf 9003074060844199149628) (lf 14698373275)) (node (lf 68723570860077) (lf 9150548923247225389096) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345474265) (lf 122605479264276) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872513900345131228) (lf 127550328799240) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 9002776801278559600660) (lf 4630618117)) (node (lf 15369314437) (lf 8265105194513416765456) (lf 15369314437) (lf 15369314437)) (node (lf 13893197963) (lf 8855419035764380090414) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 1044957721042681906) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3293521) (lf 9002893904764476096550) (lf 9731956875)) (node (lf 131403384971431) (lf 8855301930079440338968) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973368853) (lf 9298239990318203011150) (lf 5973368853) (lf 5973368853)) (node (lf 140753663541480) (lf 1062960569982378058) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1677910023) (lf 3539327) (lf 990907372917112880) (lf 1677910023)) (node (lf 532535) (lf 7896134290838605381660) (lf 532535) (lf 532535)) (node (lf 104576584825608357357961290) (lf 105012756086796) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315186392) (lf 81367081844744) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88521223348365) (lf 9150269686876188377104) (lf 9003056050843736145988) (lf 88521223348365)) (node (lf 105565801365660) (lf 1135002771930857516) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892547) (lf 122606686961702) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 7305577262904345001996) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 7748479269057321205780) (lf 13355901063)) (node (lf 819750800968704134) (lf 7084252369413516525592) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129757137682628) (lf 8265123229802647207990) (lf 129757137682628) (lf 129757137682628)) (node (lf 68726792429613) (lf 909834889686761540) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44531361882121) (lf 3318163) (lf 9002857878166480322602) (lf 44531361882121)) (node (lf 62125695688721) (lf 8855446045267516456984) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852302357) (lf 9298276029010826690656) (lf 7852302357) (lf 7852302357)) (node (lf 2007157) (lf 972892981051457618) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 864774695835664408) (lf 882803388868755506) (lf 1253401)) (node (lf 4362412057) (lf 819747494782402600) (lf 4362412057) (lf 4362412057)) (node (lf 6241869853) (lf 76972189941772) (lf 6241869853) (lf 6241869853)) (node (lf 16846250171) (lf 103358119936008) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 6862945479326081286160) (lf 8707854113463434182744) (lf 270351)) (node (lf 4362575921) (lf 1135009369000722476) (lf 4362575921) (lf 4362575921)) (node (lf 16443613413) (lf 882798991828877354) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 8707628891700623392780) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 5033517067) (lf 3350935) (lf 9002920916466635718676) (lf 5033517067)) (node (lf 15637749927) (lf 783709901133545496) (lf 15637749927) (lf 15637749927)) (node (lf 999912930287337614) (lf 8265069192104676802624) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 1062972120760156228) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 3309929) (lf 882808885621522480) (lf 3422724115)) (node (lf 3959873587) (lf 864776894657429532) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 122607492284424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 1044957723592818776) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757994471572) (lf 123158389325868) (lf 8707755018878469062716) (lf 118757994471572)) (node (lf 102816351084699) (lf 8855256902879259574312) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 1099000914021089292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245805) (lf 103359462211592) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564827) (lf 1116971880478507024) (lf 1564827) (lf 1564827)) (node (lf 1876165) (lf 1117010363385823276) (lf 1876165) (lf 1876165)) (node (lf 16577781959) (lf 122607492284464) (lf 16577781959) (lf 16577781959)) (node (lf 17249018049) (lf 846753701128798220) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 9003001976861882023948) (lf 1597573)) (node (lf 10805813393) (lf 8043645186436697161744) (lf 10805813393) (lf 10805813393)) (node (lf 127557845958852) (lf 7896071250339426730030) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175145189) (lf 134148203995184) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940485) (lf 3244363) (lf 846767993437683750) (lf 9731940485)) (node (lf 59926403964941) (lf 7084369463003828371480) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 8265105228598277226574) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129454063665) (lf 1099000917913403462) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204821) (lf 3219847) (lf 1062958370958917680) (lf 204821)) (node (lf 958485) (lf 7600896313666168111132) (lf 958485) (lf 958485)) (node (lf 14564384921) (lf 129755190755336) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950943320) (lf 666609712007053320) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51131384569877) (lf 5756068777307456864272) (lf 1044942872669454404) (lf 51131384569877)) (node (lf 8389140541) (lf 9150593959243499175976) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564941984) (lf 972858889748545556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9335178535360133824700) (lf 990907372917112840) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 81369229557780) (lf 13221601413)) (node (lf 15302197380) (lf 8855419019271705673744) (lf 15302197380) (lf 15302197380)) (node (lf 129207314768011) (lf 9150666020136072118318) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846266603) (lf 882808887433527356) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745222795) (lf 3424597) (lf 9003074048749571244070) (lf 11745222795)) (node (lf 1071961176664260774) (lf 8043708241229526974488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852417093) (lf 9150566962934502342742) (lf 7852417093) (lf 7852417093)) (node (lf 7852679219) (lf 122609640030288) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838659603) (lf 878307490117713936) (lf 1044953867785797680) (lf 5838659603)) (node (lf 4362526761) (lf 8043744272225569259548) (lf 4362526761) (lf 4362526761)) (node (lf 121510733439179) (lf 846753702135431180) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 945837291111350280) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914386137229) (lf 6420169578360718196752) (lf 1062968266563715152) (lf 103914386137229)) (node (lf 138551150198940) (lf 981884780365135916) (lf 138551150198940) (lf 138551150198940)) (node (lf 1089999768121016514) (lf 1004418176765280294) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105535) (lf 8559955859918876213260) (lf 2105535) (lf 2105535)))) (node (node (node (lf 22541666230281) (lf 3408175) (lf 8707709960891962720276) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 8855139800492854706200) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970471896088716) (lf 7600923351756606799930) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13429788191944845590572) (lf 122608700489796) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 82209907429028706310520840) (lf 3473761) (lf 1062942977796210730) (lf 82209907429028706310520840)) (node (lf 35737416605713) (lf 9298239960631389061144) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 105015977697340) (lf 1761367) (lf 1761367)) (node (lf 991349) (lf 1004423677276291154) (lf 991349) (lf 991349))) (node (node (lf 1677893641) (lf 85764860043292) (lf 9002983983354093436978) (lf 1677893641)) (node (lf 1531963) (lf 963862685005742120) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 972882532268441612) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 5369102344) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 516123) (lf 8855193839290336739344) (lf 9003074085033454960744) (lf 516123)) (node (lf 1153027620231151776) (lf 1008911876090232876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2007269) (lf 105014769614890) (lf 2007269) (lf 2007269)) (node (lf 8658034801) (lf 891789696731316236) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13624254603) (lf 3473729) (lf 1044916484390387732) (lf 13624254603)) (node (lf 32438747488267) (lf 927825091356885016) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192783) (lf 8043744292016778559552) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 909835989198389318) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3244397) (lf 945859281344233520) (lf 10134659219)) (node (lf 133603213631667) (lf 1008892084880769052) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 108864469516296) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 1098997064119607384) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 136352529055788) (lf 1044938474622943292) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 8855274917277769089064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 105013292957716) (lf 778327) (lf 778327)) (node (lf 139105067180221) (lf 1044938474622779400) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826967) (lf 7084333429808762830864) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 1117012562409111596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 107758515421232) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482761497348356702400) (lf 9002857861673805905932) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 747678905225494548) (lf 1204363)) (node (lf 12953329817) (lf 9298023783451228373008) (lf 12953329817) (lf 12953329817)) (node (lf 50033081278475) (lf 9150449847353957941294) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241449) (lf 1004406082942500914) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 3408207) (lf 1044926379994775590) (lf 1171471)) (node (lf 59927477723149) (lf 9150404799263056248856) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089990970954113218) (lf 8265123242996786741326) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 111225898279995991730552880) (lf 1004418179181199434) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 702645114753925252) (lf 3441021) (lf 1098989367538040880) (lf 702645114753925252)) (node (lf 3691405351) (lf 9297996768450533867548) (lf 3691405351) (lf 3691405351)) (node (lf 136904298930329) (lf 134148203995144) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956283625) (lf 882782497342062600) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 6715299469142098378768) (lf 8117513256112264724548) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 819750793317302316) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 1044916484390510612) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 1098999263142838280) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1105927) (lf 3408159) (lf 1044916484390125588) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 9150666003643397701648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713357) (lf 8265006136212335362102) (lf 13624713357) (lf 13624713357)) (node (lf 16040943787) (lf 1044940129527726140) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892968591) (lf 3424599) (lf 990885382684278826) (lf 13892968591)) (node (lf 35737416622125) (lf 8043744270026546003992) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852499033) (lf 9298167937122211463254) (lf 7852499033) (lf 7852499033)) (node (lf 16443662547) (lf 127556167467088) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893319) (lf 1116999919636250640) (lf 1098999263142838320) (lf 10268893319)) (node (lf 8120623145) (lf 9298140883638609985564) (lf 8120623145) (lf 8120623145)) (node (lf 9224371956933029675162) (lf 1004410478438940684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 1098959680723648520) (lf 8255135803) (lf 8255135803))) (node (node (lf 6936696433977169445004) (lf 8043483056850111528976) (lf 1099005860212703312) (lf 6936696433977169445004)) (node (lf 516155) (lf 1135007169977434156) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 1062972118746890278) (lf 7047258181) (lf 7047258181)) (node (lf 2056383) (lf 6936723446222775697420) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9740061028098481635332) (lf 3522863) (lf 7969876226739257507860) (lf 9740061028098481635332)) (node (lf 57727649128487) (lf 6715371531134182948888) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465358) (lf 9150449853951027707962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484331) (lf 1004421477313478724) (lf 16980484331) (lf 16980484331))) (node (node (lf 87970662170764) (lf 3162467) (lf 882803388063301680) (lf 87970662170764)) (node (lf 62126769446953) (lf 6862945485923151052828) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151126) (lf 105013292728328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982863588) (lf 1062972121699680338) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054144109948558278664) (lf 107214061027372) (lf 882808886426894396) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665770) (lf 1116985074618040360) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977949) (lf 1004423672578670604) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 129749620228104) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 819734300642869264) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 963883575726948396) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 972870984376451114) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 990868890009862156) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13624500363) (lf 3178821) (lf 8117513229723985657876) (lf 13624500363)) (node (lf 102816082649227) (lf 1080947480969183256) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756686) (lf 9298122889031309770816) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943791) (lf 122608834707526) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3375473) (lf 1062952873400696880) (lf 12013723795)) (node (lf 133053390700723) (lf 6715398554930970476572) (lf 133053390700723) (lf 133053390700723)) (node (lf 66526963769431) (lf 111057050353672) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 1062970465587028060) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 864786790463569966) (lf 8560235109484052758588) (lf 10537361555)) (node (lf 4362575931) (lf 9150449844055423057960) (lf 4362575931) (lf 4362575931)) (node (lf 1827031) (lf 846758100181942292) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 945863679390810120) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 9297942718657935556624) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 1135030259721961516) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 12818448432) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3219847) (lf 9002893890470824935436) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 972854491232206860) (lf 90117)) (node (lf 2214797329) (lf 9150404794865009737744) (lf 2214797329) (lf 2214797329)) (node (lf 14564253893) (lf 8043600166933097791534) (lf 14564253893) (lf 14564253893)) (node (lf 136905372803303) (lf 122610311200816) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3162439) (lf 9002983966861419020308) (lf 24740957921293)) (node (lf 128655344099466) (lf 7084333434206809341976) (lf 128655344099466) (lf 128655344099466)) (node (lf 6107619411) (lf 8855446067257749012544) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 1004423676470984774) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 990899676335603760) (lf 7748434236364146507923)) (node (lf 417813) (lf 8264925057125391384604) (lf 417813) (lf 417813)) (node (lf 8120901657) (lf 118753631862792) (lf 8120901657) (lf 8120901657)) (node (lf 9150697582724241866934) (lf 1062977062656868447) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 1080971125838446656) (lf 9003002003250161090620) (lf 14698111123)) (node (lf 4094124061) (lf 8043744278822639026216) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095537184) (lf 909808494965243924) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527037) (lf 1098989367538040840) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 765693303735009300) (lf 1409359877)) (node (lf 319523) (lf 9150512881256066826256) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 8265105211006091182126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063144) (lf 1004423675128807474) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3154239499) (lf 3211601) (lf 8707709970787567370278) (lf 3154239499)) (node (lf 91277957943850287122137102) (lf 7896071238244798824472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241853523) (lf 9150593980134220103758) (lf 6241853523) (lf 6241853523)) (node (lf 1153054011731837160) (lf 1044946171204460618) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85772108734596) (lf 3408255) (lf 129749620490288) (lf 85772108734596)) (node (lf 1107989974220161174) (lf 8855301932278463594524) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 67626072694859) (lf 1004393985764278284) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284712) (lf 1062926485121237000) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386186389) (lf 8043465042451602014224) (lf 8560280149878373056580) (lf 103914386186389)) (node (lf 139101174472891) (lf 1008901980485435436) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 1098959680724262932) (lf 1876163) (lf 1876163)) (node (lf 1007679) (lf 666609713886167052) (lf 1007679) (lf 1007679)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 7305757411287486660628) (lf 11208351879)) (node (lf 100616656707719) (lf 6420169582758764707864) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832672909) (lf 8043744286519220420662) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930661) (lf 891820491177246788) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 26939175854089) (lf 3440987) (lf 846770193803214890) (lf 26939175854089)) (node (lf 62125695688745) (lf 8855419023669752184856) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852499013) (lf 9298276025712291807322) (lf 7852499013) (lf 7852499013)) (node (lf 16846315699) (lf 129757338239056) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 107212584615960) (lf 846774591849726002) (lf 12282159239)) (node (lf 335897) (lf 9298239962830412316700) (lf 335897) (lf 335897)) (node (lf 68725987057755) (lf 909804096918732812) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 846770192460890120) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615890572) (lf 756683905188560912) (lf 9003002015344788996178) (lf 8117414157133615890572)) (node (lf 1564855) (lf 1008908577555300396) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 122606955397162) (lf 16443580645) (lf 16443580645)) (node (lf 1958079) (lf 765688905688498188) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2885787659) (lf 3391803) (lf 8707754996888236507156) (lf 2885787659)) (node (lf 7046832169) (lf 8855193843688383250456) (lf 7046832169) (lf 7046832169)) (node (lf 131405532717199) (lf 9298276008120105762874) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416036) (lf 1044957722250641476) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10738606220) (lf 3178857) (lf 1044932977064558640) (lf 10738606220)) (node (lf 91882494649641645491159056) (lf 783712100156801052) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 12818186248) (lf 135804250415303) (lf 135804250415303)) (node (lf 138555110105316) (lf 990910671653404760) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 972865490711134356) (lf 105557613084716) (lf 8707746011679214305340) (lf 972865490711134356)) (node (lf 138001394393267) (lf 6863008542915004121128) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 1062926485121916940) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 882808885621522440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826977) (lf 981863889644126224) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 1135020364117164076) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1062954526829281322) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 8560090967907697573900) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1098955282677628940) (lf 1106053)) (node (lf 6509830161) (lf 9297996761853464100880) (lf 6509830161) (lf 6509830161)) (node (lf 127557845958852) (lf 8855274920576303972398) (lf 127557845958852) (lf 127557845958852)) (node (lf 136904835915945) (lf 129749620613168) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652997286160605188) (lf 3342663) (lf 9003056024455457079316) (lf 9887652997286160605188)) (node (lf 59926672416811) (lf 8855220865286147522584) (lf 59926672416811) (lf 59926672416811)) (node (lf 63227757748243) (lf 9298239982621621616704) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129722695761) (lf 1062958370959122502) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946361877) (lf 3473785) (lf 108857020432432) (lf 1946361877)) (node (lf 7852154901) (lf 7084369465202851627036) (lf 7852154901) (lf 7852154901)) (node (lf 136904298930391) (lf 127556167467016) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131113) (lf 1099005867393450088) (lf 8121131113) (lf 8121131113))) (node (node (lf 1286173) (lf 1080977167783411747) (lf 909834882237677636) (lf 1286173)) (node (lf 68723570860061) (lf 8855419032465845207080) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942040) (lf 945837291984273428) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445872513900345131196) (lf 129749620490248) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 801722100888240148) (lf 4630683653)) (node (lf 1376388) (lf 8855401004873196158992) (lf 1376388) (lf 1376388)) (node (lf 15772377291) (lf 9150566940944269787182) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 1062947375842844722) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3342673) (lf 891803991053746214) (lf 9731956871)) (node (lf 131403384971407) (lf 9150449835259330035736) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241804357) (lf 9298276019115222040654) (lf 6241804357) (lf 6241804357)) (node (lf 140753663525096) (lf 1098989367538212938) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3691192343) (lf 878285499884830736) (lf 1062964968028782640) (lf 3691192343)) (node (lf 450601) (lf 8043708243428550230044) (lf 450601) (lf 450601)) (node (lf 104575551798932480008470554) (lf 76972189679628) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410180968664) (lf 846758097832804360) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 103914654638229) (lf 9297843639466133225488) (lf 9003074065242245660740) (lf 103914654638229)) (node (lf 138551351550138) (lf 864791188308672556) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990891) (lf 860285396503117862) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 666609716033650700) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 7969840197942238478356) (lf 13356032135)) (node (lf 1035927981531660455) (lf 7600761203478323494936) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120959836651660) (lf 9150593966940080570422) (lf 120959836651660) (lf 120959836651660)) (node (lf 13429788193594314408036) (lf 909834883244310596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44533509398541) (lf 3375457) (lf 882798990822244394) (lf 44533509398541)) (node (lf 35737416605737) (lf 9150593950447406153752) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262711205956) (lf 9298276037806919712880) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8389566579) (lf 972892974609006674) (lf 8389566579) (lf 8389566579))) (node (node (lf 13745439023113) (lf 927825091356811288) (lf 9002893911361545863218) (lf 13745439023113)) (node (lf 8120705065) (lf 837761893560320040) (lf 8120705065) (lf 8120705065)) (node (lf 68725718605853) (lf 122604942393356) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 107756703318024) (lf 16846119099) (lf 16846119099))) (node (node (lf 778273) (lf 7084306408210998558736) (lf 9003002018643323879512) (lf 778273)) (node (lf 96718788228421268288176160) (lf 927847081589604396) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676933) (lf 1004410480452206634) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 801717702841729036) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597722763) (lf 3375425) (lf 945837291111841812) (lf 9597722763)) (node (lf 15570641062) (lf 819738698689380376) (lf 15570641062) (lf 15570641062)) (node (lf 1071978770998050958) (lf 8855365002464456196160) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 1098986074036666436) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 3342697) (lf 891816085010481200) (lf 5570207763)) (node (lf 63225878437907) (lf 927827290380140572) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061571222) (lf 103360468844552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896983) (lf 1062968272133914712) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269787) (lf 131948911886371) (lf 8560199080687033729084) (lf 1269787)) (node (lf 138001260109979) (lf 9150404808059149271080) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 860278798225293332) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 945859281344233480) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 1134986279256424464) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 1135024762163740716) (lf 1613957) (lf 1613957)) (node (lf 16577781927) (lf 105015977410608) (lf 16577781927) (lf 16577781927)) (node (lf 17248952545) (lf 7748479264659274694668) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 8707908114877520871436) (lf 1138823)) (node (lf 12953329821) (lf 8265006115321614434320) (lf 12953329821) (lf 12953329821)) (node (lf 15571026118) (lf 8043645202929371578414) (lf 15571026118) (lf 15571026118)) (node (lf 132506789388457) (lf 134155384815664) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537279629) (lf 3293515) (lf 891803990382477350) (lf 10537279629)) (node (lf 33538393350157) (lf 7896026202248525037592) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410953375891) (lf 8855401038958056620110) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991999184944) (lf 111063492853834) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 237589) (lf 3375485) (lf 1098987168514752560) (lf 237589)) (node (lf 7852236821) (lf 8264979100320919928860) (lf 7852236821) (lf 7852236821)) (node (lf 136903762043033) (lf 129749620613128) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775554793) (lf 747674506507681800) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569869) (lf 6198790635077291409424) (lf 1062957271447371844) (lf 51131384569869)) (node (lf 35738221912093) (lf 9150666016837537234984) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564909216) (lf 1004421474092253204) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445872510601273245884) (lf 1098993765584617480) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1220741) (lf 3490077) (lf 945837291111579668) (lf 1220741)) (node (lf 1867908) (lf 8855446040869469945872) (lf 1867908) (lf 1867908)) (node (lf 8634058124478159274122) (lf 9298276001523035996206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 103360469008444) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706443) (lf 3539285) (lf 801734195516145706) (lf 13892706443)) (node (lf 1071961176664260750) (lf 8265069170114444247064) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5570600981) (lf 9298140915524447191126) (lf 5570600981) (lf 5570600981)) (node (lf 7718199347) (lf 118753631862864) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838659591) (lf 1080943082922598416) (lf 1062968266563715120) (lf 5838659591)) (node (lf 4362526745) (lf 8265105201110486532124) (lf 4362526745) (lf 4362526745)) (node (lf 138003542139091) (lf 1004406080392364044) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 990873288056143880) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572181645) (lf 7084252365015470014480) (lf 1098997064119550032) (lf 121506572181645)) (node (lf 138551351550108) (lf 1008906378532012076) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876069) (lf 1004421475300212774) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 8707529812508821061644) (lf 2056439) (lf 2056439)))) (node (node (node (lf 79790579942186610048679940) (lf 3440943) (lf 9002857866071852417044) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 9150287705672744402968) (lf 1384489) (lf 1384489)) (node (lf 129757137633420) (lf 8043645209526441345082) (lf 129757137633420) (lf 129757137633420)) (node (lf 13429788193594314358828) (lf 945863680263340100) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 82209907429036952849072140) (lf 3490145) (lf 8707908131370195288106) (lf 82209907429036952849072140)) (node (lf 62126769446957) (lf 9298275989428408090648) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106587207) (lf 105012755791880) (lf 48934106587207) (lf 48934106587207)) (node (lf 1024117) (lf 1044950569250971730) (lf 1024117) (lf 1024117))) (node (node (lf 48929945329673) (lf 85766403620892) (lf 8707908135768241799218) (lf 48929945329673)) (node (lf 33539064487979) (lf 981877083783659560) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 972854491702034444) (lf 8389369885) (lf 8389369885)) (node (lf 68727732019261) (lf 118753161773064) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 778267) (lf 9150341744470226436112) (lf 778267) (lf 778267)) (node (lf 140750441922720) (lf 1080969471201902636) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876165) (lf 93464864358442) (lf 1876165) (lf 1876165)) (node (lf 8658034785) (lf 909804095509233676) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11476787339) (lf 3506497) (lf 1062930883168305172) (lf 11476787339)) (node (lf 58827831894059) (lf 963853888912719896) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 8265105220901695832128) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 909835982755938374) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3309933) (lf 972880879511109680) (lf 10403094675)) (node (lf 133602945163411) (lf 1080949679992438812) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288983) (lf 108858027065352) (lf 6510288983) (lf 6510288983)) (node (lf 16712130791) (lf 1099000919121363032) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 138546786959395) (lf 1062952873400860732) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 9150422822457658785832) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 122605479002132) (lf 778319) (lf 778319)) (node (lf 139105067049149) (lf 1062952873400696840) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564815) (lf 8264925050528321617936) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 1135026961187029036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 122608700391472) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162371) (lf 882782498147827724) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597587) (lf 3457297) (lf 6936723450620822208532) (lf 1597587)) (node (lf 15100813465) (lf 7896134284241535614992) (lf 15100813465) (lf 15100813465)) (node (lf 12175328519692063694914) (lf 9298023799943902789678) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712081641) (lf 882810542271004722) (lf 16712081641) (lf 16712081641))) (node (node (lf 1140973579) (lf 3457359) (lf 1062940778772693030) (lf 1140973579)) (node (lf 1433647) (lf 9297978751853001097240) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 8855419053356566134862) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111225898279994892218925104) (lf 972888576562495562) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 702645114753925252) (lf 3506557) (lf 115454224498736) (lf 702645114753925252)) (node (lf 100617327796375) (lf 7600923335263932383260) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711884953) (lf 134155384815624) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283609) (lf 76971182751752) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280076) (lf 6862873421732043227152) (lf 8560235113882099269700) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 837765192095219756) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1044957719029415956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056863) (lf 1062977062656868360) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 1062930883168043028) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 9298239956233342550032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611403) (lf 8855301946572114755638) (lf 15906611403) (lf 15906611403)) (node (lf 16846250155) (lf 1044957721713770556) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3490135) (lf 1062942977795948586) (lf 7600842263877932630150)) (node (lf 26941189365777) (lf 8265105198911463276568) (lf 26941189365777) (lf 26941189365777)) (node (lf 6241853461) (lf 8855446081551400173658) (lf 6241853461) (lf 6241853461)) (node (lf 16443662515) (lf 127550328922192) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 702645107102547992) (lf 1062977062656868400) (lf 12282175639)) (node (lf 8120623129) (lf 8855446047466539712540) (lf 8120623129) (lf 8120623129)) (node (lf 9224371956933029609626) (lf 891817738975625228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 765703198936973320) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117288054694580748428) (lf 8264843985735028801552) (lf 1099008059235991632) (lf 8117288054694580748428)) (node (lf 516151) (lf 864793387331960876) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1098983323579875366) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 747674509326467084) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740061028098951421958) (lf 3326257) (lf 8117450179329202356244) (lf 9740061028098951421958)) (node (lf 2751782921) (lf 7084306412609045069848) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 9298023806540972556346) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 990899676537126980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87970662170764) (lf 3195235) (lf 909824986230177840) (lf 87970662170764)) (node (lf 62125695639569) (lf 7084306414808068325404) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215052822) (lf 81370235961352) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982863588) (lf 1098993770618060882) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 119307280507029) (lf 107214597963820) (lf 7748515319844572790844) (lf 119307280507029)) (node (lf 94905178124558541550665754) (lf 1134999473395957800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 1044940126306500620) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 134148203610120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 837748699420786704) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 981897974504865836) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 990885382885965866) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 1044912086343614476) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7453250302387237781643) (lf 3195205) (lf 8707809040083765051412) (lf 7453250302387237781643)) (node (lf 129205167055019) (lf 1116976278525018136) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513262256791076880) (lf 8265123235300205346880) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3457393) (lf 1098981670956531760) (lf 14161207443)) (node (lf 133053122240658) (lf 6862972507520915324956) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332287348761) (lf 12818448392) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 1062972122370768988) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 1080971125167358006) (lf 8560262131081817030716) (lf 10537361547)) (node (lf 35738222026797) (lf 9298023796645367906344) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 882810540257738772) (lf 1827023) (lf 1827023)) (node (lf 141304224653533) (lf 972885277557686280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214830105) (lf 7084369458605781860368) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 1117024657037197356) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040680) (lf 6375997488) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227907) (lf 891789697402585100) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 990868890010124300) (lf 548869)) (node (lf 4362346521) (lf 7084387473004291375120) (lf 4362346521) (lf 4362346521)) (node (lf 15637995717) (lf 8855256906177794457646) (lf 15637995717) (lf 15637995717)) (node (lf 16175145191) (lf 127556167467056) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887580933094851559428) (lf 3211591) (lf 8560280123490093989908) (lf 9887580933094851559428)) (node (lf 1053944579064422538) (lf 7600842268271616311320) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7718232147) (lf 9150593972437638709312) (lf 7718232147) (lf 7718232147)) (node (lf 62129856946281) (lf 1044943978019749958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 3375481) (lf 1044942872669356080) (lf 1220629)) (node (lf 958515) (lf 8855220867485170778140) (lf 958515) (lf 958515)) (node (lf 66526963769369) (lf 122610042732552) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 1062977070374420584) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 1116998268757737507) (lf 8707908141265799938108) (lf 12550627467)) (node (lf 8389107771) (lf 8265105207707556298792) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095471648) (lf 1004413777510744084) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664395965) (lf 118753162035208) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 6936741465019331723284) (lf 4630585349)) (node (lf 352291) (lf 9298086833846011674640) (lf 352291) (lf 352291)) (node (lf 14698537163) (lf 8855401021365870575662) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 1044940128856637490) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3244369) (lf 882796791798988838) (lf 3154239495)) (node (lf 91277957943849737030778894) (lf 8043645190834743672856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973368901) (lf 9298167932724164952142) (lf 5973368901) (lf 5973368901)) (node (lf 132507124990184) (lf 1044957722653294666) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 3441023) (lf 134148203872304) (lf 1237015)) (node (lf 1107989974220062870) (lf 9150449837458353291292) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 50033349713947) (lf 860280996711710732) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315284696) (lf 1098955282677071880) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121506572230805) (lf 8264825971336519286800) (lf 9003002007648207601732) (lf 121506572230805)) (node (lf 139100906021021) (lf 1080959575597105196) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 6936642381429482881036) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 7453331363877431509012) (lf 13355835527)) (node (lf 127005875314855) (lf 6715317487938654404632) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906414733) (lf 8265105215404137693238) (lf 15906414733) (lf 15906414733)) (node (lf 62129722662957) (lf 891820484734795844) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 44531361898505) (lf 3490139) (lf 8560136020396645777450) (lf 44531361898505)) (node (lf 35737416622097) (lf 9150566928849641881624) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241689621) (lf 9150666047623862812768) (lf 6241689621) (lf 6241689621)) (node (lf 16309182643) (lf 134148203995216) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 878297595049787416) (lf 8707709977384637136946) (lf 14429642887)) (node (lf 991273) (lf 9298275991627431346204) (lf 991273) (lf 991273)) (node (lf 53332555816989) (lf 1004413776973873164) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 1044928579017981960) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 6420223621556246741008) (lf 9003056058540317540434) (lf 270363)) (node (lf 1564847) (lf 1080966172666970156) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 860285396771553322) (lf 15638241477) (lf 15638241477)) (node (lf 9445859000902036996286) (lf 6936741460621285212172) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 5033271307) (lf 3506491) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 57727649128457) (lf 9150341748868272947224) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532684431) (lf 7896134310629814681664) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1062957277017636932) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3211625) (lf 1062947375842476080) (lf 1204243)) (node (lf 91882494649641645356941328) (lf 819740897712635932) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 118211661586583) (lf 14965669896) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1004423677678944344) (lf 2023543) (lf 2023543))) (node (node (lf 118757524684948) (lf 107215269134380) (lf 9002893916859104002108) (lf 118757524684948)) (node (lf 103916399583387) (lf 7084369471799921393704) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 1062972117002059788) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852565098911132447113276) (lf 891816085010481160) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269911) (lf 1008885487811002384) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1008923970718318636) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1099000916034355242) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 9002812825677532119052) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 8117513225325939146764) (lf 1138821)) (node (lf 6510092321) (lf 7600923328666862616592) (lf 6510092321) (lf 6510092321)) (node (lf 14497136836) (lf 9150422825756193669166) (lf 14497136836) (lf 14497136836)) (node (lf 15638257833) (lf 129757338239024) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731940491) (lf 3162443) (lf 9003074038853966594068) (lf 9731940491)) (node (lf 33538124898317) (lf 9150368770466037219352) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026183699) (lf 9298276011418640646208) (lf 63228026183699) (lf 63228026183699)) (node (lf 62129722695729) (lf 1062972120894373958) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946361877) (lf 3506553) (lf 990900775847247920) (lf 1946361877)) (node (lf 499733) (lf 9150404801462079504412) (lf 499733) (lf 499733)) (node (lf 123709622509721) (lf 127550328922120) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131097) (lf 1099008059235991647) (lf 8121131097) (lf 8121131097))) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 972885277557784644) (lf 33537050976269)) (node (lf 4362575917) (lf 9150566937645734903848) (lf 4362575917) (lf 4362575917)) (node (lf 1013431976714764448) (lf 1004418175557320724) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9445872513900345000124) (lf 134148203872264) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 846758097833033748) (lf 10000375941)) (node (lf 1867944) (lf 9150548910053085855760) (lf 1867944) (lf 1867944)) (node (lf 14698504331) (lf 9150593962542034059310) (lf 14698504331) (lf 14698504331)) (node (lf 7181262891) (lf 1099000916571226162) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745239183) (lf 3293523) (lf 972868784883367974) (lf 11745239183)) (node (lf 131403384938639) (lf 9298023787849274884120) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852499027) (lf 8265123247394833252438) (lf 7852499027) (lf 7852499027)) (node (lf 1990771) (lf 1099000918181838922) (lf 1990771) (lf 1990771))) (node (node (lf 5838675991) (lf 107212047745040) (lf 1098993765584617520) (lf 5838675991)) (node (lf 450585) (lf 8265069172313467502620) (lf 450585) (lf 450585)) (node (lf 104576584825608357357961242) (lf 122604942131212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 882786895388639240) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 6198808649475800924176) (lf 1098989367538090058) (lf 121506840682645)) (node (lf 1135012671898730652) (lf 927841584031383596) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 860290894061338662) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 7748299120674179547148) (lf 2105583) (lf 2105583)))) (node (node (node (lf 891803995751956615) (lf 3309867) (lf 8117414150532183326740) (lf 891803995751956615)) (node (lf 1035923583082487942) (lf 8043483061248158040088) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129755929673868) (lf 9150666024534118629430) (lf 129755929673868) (lf 129755929673868)) (node (lf 13429734148749317144620) (lf 107764957970500) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44533509398537) (lf 3408225) (lf 9002893906963499352106) (lf 44533509398537)) (node (lf 26941055115281) (lf 9298167903037351002136) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544308438262711205908) (lf 105013293342740) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389599349) (lf 1004421478253002834) (lf 8389599349) (lf 8389599349))) (node (node (lf 48929945346069) (lf 927825091357073432) (lf 9002920932959310135346) (lf 48929945346069)) (node (lf 8120705049) (lf 864783491727196200) (lf 8120705049) (lf 8120705049)) (node (lf 8389402717) (lf 945832893937762316) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 108856349163528) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 7600815242275805528080) (lf 9003074076237361938520) (lf 221207)) (node (lf 106115624304800) (lf 963875879145439276) (lf 106115624304800) (lf 106115624304800)) (node (lf 1941733) (lf 891817740988891178) (lf 1941733) (lf 1941733)) (node (lf 8658067553) (lf 846753699786522636) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10403029131) (lf 3408193) (lf 972858889278717972) (lf 10403029131)) (node (lf 1400875) (lf 837753097467297816) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 9150512907644345892928) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 1098986069003329604) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 3178861) (lf 909830483788398640) (lf 5570453523)) (node (lf 92487031319406406267060242) (lf 963856087935975452) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061472918) (lf 107764957872136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896951) (lf 1062968266563772504) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378259) (lf 131948912074796) (lf 8707773033276978577468) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 9297978760649094119464) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1004393986301149204) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 972880879511109640) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237135) (lf 6715398548333900709904) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1008926169741606956) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 122608163455024) (lf 15503777959) (lf 15503777959)) (node (lf 17248952513) (lf 8560136003903971360780) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 9003056020057410568204) (lf 1204359)) (node (lf 15100813469) (lf 8855301925681393827856) (lf 15100813469) (lf 15100813469)) (node (lf 15571026116) (lf 8265006131814288850990) (lf 15571026116) (lf 15571026116)) (node (lf 16712016101) (lf 860290894866645042) (lf 16712016101) (lf 16712016101))) (node (node (lf 10537246853) (lf 3342667) (lf 91264834207782) (lf 10537246853)) (node (lf 59927477755949) (lf 8264961083723387158552) (lf 59927477755949) (lf 59927477755949)) (node (lf 133605092909203) (lf 9150548944137946316878) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225344864161882050265136) (lf 111057050402890) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 86321931657363) (lf 3391869) (lf 990902974870536240) (lf 86321931657363)) (node (lf 1387172460931465236) (lf 8855274910680699322396) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 16711950553) (lf 129757338238984) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554777) (lf 76969035268104) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85835946946058649289785356) (lf 684626311150501904) (lf 1098986069003206724) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 9298239969427482083368) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 990910671452045320) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 972858889278455828) (lf 13221666949)) (node (lf 1368103) (lf 9150593946049359642640) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 7084387493895012302902) (lf 14832722117) (lf 14832722117)) (node (lf 15906726059) (lf 972882535489667132) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 3359063) (lf 846770192460939306) (lf 11745222791)) (node (lf 1071961176664227982) (lf 8855364980474223640600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852417045) (lf 8855446079352376918102) (lf 7852417045) (lf 7852417045)) (node (lf 16577896691) (lf 120952655151184) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 1080943082922860560) (lf 1098997064119550000) (lf 5838921751)) (node (lf 8120705079) (lf 8265123215508996046876) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 1044916484389896200) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 7600761199080276983824) (lf 1098999263142838352) (lf 121508719730837)) (node (lf 1564735) (lf 1080963973643681836) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1004423674323501094) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 9002677717688710758412) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9739988966106397196292) (lf 3457327) (lf 882786896194338836) (lf 9739988966106397196292)) (node (lf 3288670247) (lf 9297861658262689251352) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 8265006138411358617658) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1004418178778546244) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907429036952849072136) (lf 3514795) (lf 9003074050948594499626) (lf 82209907429036952849072136)) (node (lf 62125695672337) (lf 756690502258327580) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 76972189384712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028083) (lf 1044957723190165586) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5972893717) (lf 92361929850915) (lf 9003056040948131495986) (lf 5972893717)) (node (lf 67623924883483) (lf 1008898681950535720) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101305051) (lf 1004421473555382284) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 120952453464072) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 188431) (lf 9297915697060171284496) (lf 188431) (lf 188431)) (node (lf 565315) (lf 1116998268757737516) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1004418177033715754) (lf 1892455) (lf 1892455)) (node (lf 8658034753) (lf 945832893065068556) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13624270987) (lf 3522881) (lf 1098959680724140052) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 981868287690637336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 8855401031261475225664) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 108864469598278) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 3342701) (lf 990895278289027120) (lf 12013707411)) (node (lf 133603213598867) (lf 1116978477548273692) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901719) (lf 122608834625544) (lf 8120901719) (lf 8120901719)) (node (lf 16712130775) (lf 1044956066809110620) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959644179) (lf 138546787147820) (lf 1098981670956695612) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 8265006128515753967656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 860285395295158292) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 1098981670956531720) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826959) (lf 8855220860888101011472) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 1080987063388209196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 108864469516336) (lf 66528037642281) (lf 66528037642281)) (node (lf 3187075) (lf 8117450174931155845132) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 873778601320824964) (lf 3490065) (lf 7231871355800711905300) (lf 873778601320824964)) (node (lf 12953329809) (lf 8043708236831480463376) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 8265069182209072152622) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803241) (lf 1004410480989077554) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1140973575) (lf 3490127) (lf 1098969576328527910) (lf 1140973575)) (node (lf 26941189349415) (lf 7084387477402337886232) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089988771729391762) (lf 9150566958536455831630) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192107241) (lf 990902975072010314) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85772108734610) (lf 3539325) (lf 118753162035248) (lf 85772108734610)) (node (lf 135801968418983) (lf 7896071240443822080028) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867454570648) (lf 860268902083624972) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238745) (lf 972854491231649800) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663780156267462668) (lf 7084234350616960499728) (lf 9002956971651933814852) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 864786790262095916) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1062930883168428052) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 1099005860212703240) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 1098959680723877908) (lf 2617319431)) (node (lf 100617059377319) (lf 9298275985030361579536) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722061) (lf 9150449851752004452406) (lf 14832722061) (lf 14832722061)) (node (lf 15772246187) (lf 1062952873400983612) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3277145) (lf 1098971775351783466) (lf 1187857)) (node (lf 62125695688749) (lf 8855401009271242670104) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852466245) (lf 9150593986731289870426) (lf 7852466245) (lf 7852466245)) (node (lf 16577880275) (lf 127558314950736) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429659287) (lf 702645109250031640) (lf 1099005860212703280) (lf 14429659287)) (node (lf 532521) (lf 9150593952646429409308) (lf 532521) (lf 532521)) (node (lf 9224371956382669815962) (lf 891789698409218060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 91262686642184) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 8855139796094808195088) (lf 8117540285406610391122) (lf 8117414157133615939732)) (node (lf 516143) (lf 927843783054671916) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1098969576328912934) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 8560036924712169029644) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9740061028098951421956) (lf 3162419) (lf 8560172037099036901396) (lf 9740061028098951421956)) (node (lf 7046766631) (lf 7600815246673852039192) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644899552838074382) (lf 8265069188806141919290) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 1004423676336767044) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731948684) (lf 3228003) (lf 97861903990832) (lf 9731948684)) (node (lf 62126769446929) (lf 8855193845887406506012) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748167) (lf 122605478772744) (lf 119311441748167) (lf 119311441748167)) (node (lf 138555110105330) (lf 1098993765584724050) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 119307817394325) (lf 102258474057763) (lf 7969876248729490063420) (lf 119307817394325)) (node (lf 94905178124558541550600218) (lf 7084333443002902364200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 1044912086343999500) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 846774590507466760) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319063) (lf 864770297587662864) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 1008919572671741996) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1004423674591936554) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 1062926485121531916) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155085) (lf 3227973) (lf 9002956945263654748180) (lf 1155085)) (node (lf 102266259726474) (lf 1134990677302935576) (lf 102266259726474) (lf 102266259726474)) (node (lf 1513271052884099088) (lf 8855419045659984740416) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911023) (lf 972886377539240006) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3482023) (lf 107757508788272) (lf 12013756563)) (node (lf 133053390676114) (lf 7084333436405832597532) (lf 133053390676114) (lf 133053390676114)) (node (lf 66526426882073) (lf 6375997448) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 1098999263142862940) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 1008911876090232867) (lf 8707836083671761879100) (lf 12550643867)) (node (lf 35738222026781) (lf 8265069178910537269288) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 882786897200971796) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 990899676335603720) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830097) (lf 7896026197850478526480) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 1135039055815114796) (lf 15503909063) (lf 15503909063)) (node (lf 13282196222757368004648) (lf 122609640030256) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293443) (lf 9002902897670079692812) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 1044912086343876620) (lf 90119)) (node (lf 6509830169) (lf 8855274904083629555728) (lf 6509830169) (lf 6509830169)) (node (lf 15638143175) (lf 9150404811357684154414) (lf 15638143175) (lf 15638143175)) (node (lf 132506789404841) (lf 127550328922160) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887652990688889487364) (lf 3227975) (lf 9003001981259928535060) (lf 9887652990688889487364)) (node (lf 33538393350187) (lf 8043564126041450856472) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839151123) (lf 9298167925027583557696) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913457) (lf 1044957722384859206) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893651) (lf 3424633) (lf 1062957271447273520) (lf 1677893651)) (node (lf 4094058517) (lf 9150368772665060474908) (lf 4094058517) (lf 4094058517)) (node (lf 12691900407449987498008) (lf 120952655151112) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147497) (lf 1099005865245966440) (lf 8121147497) (lf 8121147497))) (node (node (lf 14698111115) (lf 1116998268757762112) (lf 9003056046445689634876) (lf 14698111115)) (node (lf 33539064438813) (lf 8855401018067335692328) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471083827036192) (lf 81370236452884) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104127525053) (lf 120952453726216) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 8560054943508725055508) (lf 1409392645)) (node (lf 417827) (lf 8043744265628499492880) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 9150548926545760272430) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 1044932977064927282) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301985295) (lf 3260753) (lf 7748515307749944885286) (lf 5301985295)) (node (lf 96218744414351) (lf 8265006119719660945432) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852466259) (lf 9150666037728258162766) (lf 7852466259) (lf 7852466259)) (node (lf 140753663541484) (lf 1062960575552520266) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1677910035) (lf 3506559) (lf 972892974139195440) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 9298023790048298139676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072629275) (lf 1004396184787566604) (lf 67626072629275) (lf 67626072629275)) (node (lf 1121531563521933528) (lf 747678904554258440) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 103914386186381) (lf 8855121781696298680336) (lf 8707908145663846449220) (lf 103914386186381)) (node (lf 139101174472861) (lf 1116988373152940076) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 91265840840742) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 7231790286609372577804) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 846758099175309332) (lf 11208417415)) (node (lf 100617059360903) (lf 6862891440528599253016) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611341) (lf 9150548930943806783542) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930605) (lf 1004411581708681284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175837705) (lf 3539291) (lf 8707709972986590625834) (lf 26939175837705)) (node (lf 62126769446959) (lf 9298140881439586730008) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852498965) (lf 9298240000213807661152) (lf 7852498965) (lf 7852498965)) (node (lf 9224480056519836713138) (lf 134155384815696) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 864774695634100248) (lf 9002857882564526833714) (lf 14429905047)) (node (lf 991257) (lf 783718697226567720) (lf 991257) (lf 991257)) (node (lf 8389369947) (lf 105012756348940) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 1098971775351734280) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 6715371526736136437776) (lf 8560280160873489334360) (lf 270359)) (node (lf 1581121) (lf 1116994970222805036) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 882810541734133802) (lf 1908965) (lf 1908965)) (node (lf 2105473) (lf 8560054939110678544396) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2885902347) (lf 3522875) (lf 909808493958610964) (lf 2885902347)) (node (lf 7046766601) (lf 9297915701458217795608) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998051014) (lf 8043708263219759530048) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 1062957271447494724) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 3228009) (lf 1098976173398310960) (lf 1543675923)) (node (lf 1466419) (lf 837755296490553372) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 105015306240008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1044953867785855064) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757994471574) (lf 119852807774252) (lf 8560181066288524214332) (lf 118757994471574)) (node (lf 138001394393259) (lf 8264961092519480180776) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 1098955282677751820) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792886373586534460) (lf 909830483788398600) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269903) (lf 1080943082922672144) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 1080981565829988396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 105015306240048) (lf 16040911015) (lf 16040911015)) (node (lf 17249018081) (lf 7231970430594467725324) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 8117540246923703418892) (lf 1204357)) (node (lf 10805813401) (lf 7896071233846752313360) (lf 10805813401) (lf 10805813401)) (node (lf 15570878660) (lf 7600923345159537033262) (lf 15570878660) (lf 15570878660)) (node (lf 136905372803301) (lf 134153237332016) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537246859) (lf 3195211) (lf 8560054953404329705510) (lf 10537246859)) (node (lf 59927477723179) (lf 9297942723055982067736) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222074355730) (lf 8043744299713359953998) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722499121) (lf 1098987168514957382) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677893637) (lf 3187075) (lf 1044943972181000240) (lf 1677893637)) (node (lf 958525) (lf 7084387479601361141788) (lf 958525) (lf 958525)) (node (lf 16711885015) (lf 127558314950664) (lf 16711885015) (lf 16711885015)) (node (lf 8121032793) (lf 1099008066416705644) (lf 8121032793) (lf 8121032793))) (node (node (lf 51129237020685) (lf 1117024662070427760) (lf 990899676335702084) (lf 51129237020685)) (node (lf 4362575901) (lf 8855446054063609479208) (lf 4362575901) (lf 4362575901)) (node (lf 9445746397716005191840) (lf 972882532805312532) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513899808129212) (lf 972892974139195400) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1155205) (lf 3440925) (lf 882786895388868628) (lf 1155205)) (node (lf 15302197380) (lf 8265123208911926280208) (lf 15302197380) (lf 15302197380)) (node (lf 129207314800843) (lf 9298167915131978907694) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 882810542942093372) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892722831) (lf 3391829) (lf 9002956955159259398182) (lf 13892722831)) (node (lf 855780147877691534) (lf 7896134288639582126104) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241804309) (lf 8855419057754612645974) (lf 6241804309) (lf 6241804309)) (node (lf 7852679251) (lf 115455096930384) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691175955) (lf 878301992559493136) (lf 990910671452045360) (lf 3691175955)) (node (lf 991287) (lf 8855364982673246896156) (lf 991287) (lf 991287)) (node (lf 104576584825608357357895706) (lf 1004400582834143244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 81369229328392) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914654638221) (lf 702640709660016656) (lf 1098993765584617552) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 963870381587218476) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 1004410480183771174) (lf 1990851) (lf 1990851)) (node (lf 2105567) (lf 8117234002149041668108) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13745036271621) (lf 3359023) (lf 8560136008302017871892) (lf 13745036271621)) (node (lf 1035927981128999046) (lf 8264843990133075312664) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129757137682572) (lf 9298276005921082507318) (lf 129757137682572) (lf 129757137682572)) (node (lf 13429788193594314407980) (lf 107758515519556) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82208726765350394861289480) (lf 3440993) (lf 9002920928561263624234) (lf 82208726765350394861289480)) (node (lf 62125695672361) (lf 9150666008041444212760) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262711091220) (lf 12818571312) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8389599349) (lf 990907373118521426) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910025) (lf 1080971123154092056) (lf 1098976173398556722) (lf 1677910025)) (node (lf 8120508441) (lf 927833887449907240) (lf 8120508441) (lf 8120508441)) (node (lf 6510321693) (lf 1004418175020449804) (lf 6510321693) (lf 6510321693)) (node (lf 68727732084845) (lf 111055640854536) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 8264898028930557345808) (lf 9003056064037875679324) (lf 221199)) (node (lf 140750441922748) (lf 981890277923356716) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 909832139498405930) (lf 16443547845) (lf 16443547845)) (node (lf 8658067521) (lf 882782497342357516) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11476770955) (lf 3440961) (lf 990873288056635412) (lf 11476770955)) (node (lf 32438747504683) (lf 864774695634173976) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 9298086860234290741312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 1099000917779185732) (lf 16175194347) (lf 16175194347))) (node (node (lf 82814444134824463330082835) (lf 3195245) (lf 103359462211632) (lf 82814444134824463330082835)) (node (lf 102816619585683) (lf 981870486713892892) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 107758515421192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1098997069152944216) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378251) (lf 131954482479148) (lf 990895278289190972) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 7084387486198430908456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 1004396185324437524) (lf 778331) (lf 778331)) (node (lf 139105067180253) (lf 990895278289027080) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564823) (lf 6862972500923845558288) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 1080983764853276716) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 107764957872176) (lf 1908841) (lf 1908841)) (node (lf 17248821441) (lf 8707709956493916209164) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 9003074034455920082956) (lf 1597575)) (node (lf 10805780625) (lf 9150449830861283524624) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 8855301942174068244526) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 846774592856358962) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 702640716170477700) (lf 3359055) (lf 990883183661023270) (lf 702640716170477700)) (node (lf 59926672416781) (lf 8855256894083166552088) (lf 59926672416781) (lf 59926672416781)) (node (lf 133605361344659) (lf 9298122896727891165262) (lf 133605361344659) (lf 133605361344659)) (node (lf 111225898279995991998988336) (lf 945866978798223434) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86321931657349) (lf 3416479) (lf 1044946171204288560) (lf 86321931657349)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 134153237331976) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456473) (lf 846753699786227720) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127537679366701088780) (lf 6420151563962208682000) (lf 7969939303522319876164) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 9298275998224501112872) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1004423673115541524) (lf 876645) (lf 876645)) (node (lf 1056887) (lf 1098997064119549960) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1613957) (lf 3359007) (lf 990873288056373268) (lf 1613957)) (node (lf 30239724216359) (lf 9298167898639304491024) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463941) (lf 7600923349557583544374) (lf 15906463941) (lf 15906463941)) (node (lf 16040943819) (lf 1004423675799896124) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706439) (lf 3408215) (lf 882798990016774186) (lf 13892706439)) (node (lf 26941189365801) (lf 9298086838244058185752) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241853509) (lf 9150593984532266614870) (lf 6241853509) (lf 6241853509)) (node (lf 16846332147) (lf 122610311200848) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 1080971122617221136) (lf 1062970465587003440) (lf 10268893331)) (node (lf 3691323417) (lf 8855419025868775440412) (lf 3691323417) (lf 3691323417)) (node (lf 8191345281055680184474) (lf 882782499154460684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 1062930883167813640) (lf 8255332411) (lf 8255332411))) (node (node (lf 121508719730829) (lf 7895909104260166680592) (lf 1062977062656868432) (lf 121508719730829)) (node (lf 532543) (lf 1116992771199516716) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 1044957720237375526) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 747674507178983436) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9740061023700435124228) (lf 3506479) (lf 7748515297854340235284) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 756688303235072024) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523139655) (lf 8855301948771138011194) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177963) (lf 972885278027612228) (lf 16175177963) (lf 16175177963))) (node (node (lf 82209907429036952849055752) (lf 3539297) (lf 846774590507466800) (lf 82209907429036952849055752)) (node (lf 35737416572945) (lf 6715371533333206204444) (lf 35737416572945) (lf 35737416572945)) (node (lf 103366625961301253300994070) (lf 122604941836296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028069) (lf 1062964968028889170) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5972893705) (lf 92363473387560) (lf 9003074055346641010738) (lf 5972893705)) (node (lf 94902964506261946789871642) (lf 1080956277062205480) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218715) (lf 990868890211549196) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 127550328537096) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 516111) (lf 783705503087034384) (lf 516111) (lf 516111)) (node (lf 581699) (lf 1135012667535654956) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 972882534281707562) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 972854491231944716) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11476885643) (lf 3547567) (lf 7969939277134040809492) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 1008889885857513496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192721) (lf 9150548936441364922432) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943823) (lf 108858027147334) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3285391) (lf 1044938474622779440) (lf 14161191059)) (node (lf 102266796662930) (lf 1134992876326191132) (lf 102266796662930) (lf 102266796662930)) (node (lf 5973401625) (lf 111063492804616) (lf 5973401625) (lf 5973401625)) (node (lf 16712130743) (lf 1044957723861254236) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 864786790262095907) (lf 8117513251714218213436) (lf 6107389979)) (node (lf 1548349) (lf 8855301938875533361192) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1004400583371014164) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 107757508788232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627507527822) (lf 9150368766067990708240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 1117015860944044076) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 111063492804656) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195139) (lf 8707745985290935238668) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1089541) (lf 3522833) (lf 7748380189865518874644) (lf 1089541)) (node (lf 15100813457) (lf 8265069165716397735952) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 8855364992568851546158) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175145129) (lf 97862910869554) (lf 16175145129) (lf 16175145129))) (node (node (lf 3154255887) (lf 3539279) (lf 9002812839971183280166) (lf 3154255887)) (node (lf 91277957943850287122169894) (lf 7600896311467144855576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1089990970752647314) (lf 9298140911126400680014) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303419347177) (lf 1004423676739420234) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83572884127876) (lf 3359103) (lf 120952453726256) (lf 83572884127876)) (node (lf 855784546461073558) (lf 8043645193033766928412) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 666609717040283660) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 990868890009567240) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127663781805736230924) (lf 7600743184681767469072) (lf 8117540277710028996676) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 963865983540641836) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 1062972117538930708) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 1099008059235991560) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 9002812830075578630164) (lf 4764803079)) (node (lf 96218610196615) (lf 6198808653873847435288) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463885) (lf 9298023804341949300790) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 1062972120223285308) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 3359067) (lf 9002812842170206535722) (lf 9346855575561)) (node (lf 35737416622121) (lf 9150548914451132366872) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973254165) (lf 9298167939321234718810) (lf 5973254165) (lf 5973254165)) (node (lf 16577880243) (lf 129755190755408) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 83565836787736) (lf 1099008059235991600) (lf 12282159251)) (node (lf 532505) (lf 9298167905236374257692) (lf 532505) (lf 532505)) (node (lf 1810525) (lf 1004411577950584844) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 846767993437601800) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939724) (lf 9150287701274697891856) (lf 9002984000946279481426) (lf 8117414157133615939724)) (node (lf 1581247) (lf 963872580610506796) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 8707610877302113878028) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1138699) (lf 3424565) (lf 8707745989688981749780) (lf 1138699)) (node (lf 57727112241161) (lf 7895963151853741735960) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 8265105217603160948794) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 1044942878508122180) (lf 16980517101) (lf 16980517101))) (node (node (lf 87970662170764) (lf 3309923) (lf 945853783786012720) (lf 87970662170764)) (node (lf 91882494649641645491191848) (lf 9150341751067296202780) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804250415315) (lf 122606686879752) (lf 135804250415315) (lf 135804250415315)) (node (lf 136355885498596) (lf 1099000918718709842) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 87971199107220) (lf 102259078152236) (lf 8117450201319434911804) (lf 87971199107220)) (node (lf 103916399648939) (lf 8855220874082240544808) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 1044957718492545036) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 1044932977064558600) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319055) (lf 927820693310373904) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 1080977167783411756) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1044940128319766570) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 1098955282677366796) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 15944059559947) (lf 3293509) (lf 8117540251321749930004) (lf 15944059559947)) (node (lf 128655344124075) (lf 6715398552731947221016) (lf 128655344124075) (lf 128655344124075)) (node (lf 1513271053890756624) (lf 9150566950839874437184) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040714415) (lf 1004421477447696454) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3506545) (lf 945863679390810160) (lf 14161240211)) (node (lf 1089973376620322962) (lf 7895990175650529263644) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120967257) (lf 115455096930312) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 1099000919389798492) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 1008911876090257472) (lf 9002983988851651575868) (lf 14698127515)) (node (lf 68723839311931) (lf 8855364989270316662824) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537232) (lf 1004410478975811604) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224522429) (lf 1098986069003108360) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4362346525) (lf 8264961079325340647440) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 1135043453861691436) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860044840) (lf 118760074313776) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3318163) (lf 9002920912068589207564) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p38561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c7a987c5e30c454c367958f17031e3dba985d061234212a48ce5309a10e469425991c2a5f31eac3d98788893b1b1424e4c3d987a4be2975d2eb164a2c5c1bd8af4a15f15e437e83fd09d942a681090af096642a2983d109207a12cc89653058436145c0b1449d820212727f5cfeb1f4a12cc7f353038ada1f6c2c1926107954c060b984830a554bfe1f0863d0b614bae9758bd506fa2f1a1b8c3c106e14bf60ed81e502bd30f661e834906662daa61ecb79066e30f297dc1e303e2057a97cca9914ca0cc455552f7a5de083c0f281bca5eb03dc24f52f38af215d428e52f18aee15e424c45eb8bd6179c3e252ef841e057a976c2c918314bae1c3839318b14ba61f180f709394b9e3a08370a4b31f7c92c52e587c61272971c5d7007e17f402c92e191d220264648808a5bf3ff47ff845720154b762f1824aa5b7027c151437387820dca96cc3c10e820dca96bc17d037d4b5631e807905054b4e3e486cf0ec10ad61e282b4a5a30efc10983cc9f8b17441194fc39f863f247e2828b1fdd3f268e982871f913f0e7e18fcd051e3f72863c293218d4b3e2dc85fca59b27144e582c713a14b2e33e86790b614b26112806304ed164e3f5859287a71fbc1e952c786460942962c03302314b0e3d987a90e514b063e58760a57f04f427552bb87821adc35d8374a41b0f64316920d25754af61e086b70d760dba95dc22500d209da43fc8c910fd4ae60ed81e502cd3e462e98f90a56f174436d52b5805e08aa959c02f04654ac63c286dc9f2300dc1174f7d9f223e642588f7ca3e317b48f8484f82260662425c4ff0b05206e3f1878e8ddb11dc10587d70ada19ac1de809f06a2232c468892111fa20dc427891f103623ec95682a301a6035434b869904da176401e8063004218ac2da8277109a212c46489030ffa237442180090b3608ec09786ed03b21e9c0b5872d06e54abe3f7822107a14ab633583bd0592027c15052ab874e4aa63f183d0a54f19ac3238696a54b15b43eb84770b094a8e1ea85bd07cd4a860319246a42b16ec90a529fa4e21f743e2529d87be15ec2bc8400a537087c93652958fde4a5242ec06904e9038e487885c81bb038c0ef80dca53300cc118529785860b644f852958aea08842c95293815e036a0b4c169232616fc8dd41698b7616f48ca416582ca07740b4529182021282947c02507ce0154946c80510f54a2e2e3822ea51300941f3528787be011405c8400a50b00748fc82f306454a0e2e39281805e08ba93fc921109d49f60f081f301b549ee2b68585032e49e64669277922e20b293ac21924e704f40b3521d8d32487444b52718e7a1cec2d8526f843a49b605680e0a4d718dc3405269877e1fa41e95267877e0f4a932c1730a5d498e33582c30d3111ae2bd80b908d5498643988d391aa234a92fc21d01c14976016920f0039496e09d821902cd496633787c4a4af15dc1e0874b0f894956362810105f5494e056821d01b1494635a85b103871bcc36f41c18382076c0e152438b36490c328524f8bb601041fa480592222012926c02d03620482395c7410f891c9e39587ab0e4d492e3ef8788904722d44908822a4931d5432852478042032404352458b36490e476890f11b14906346864ca47f1a2c91ec6290c9948ee34685faa473025c0d081a903ed48de1f38651246b21f4478c90311e148ce380814706452236446890f10f148c6361874b05f948be380814709d548b610081d90b0620dc49088caa4572234487880ca4531c4c38c87c4a44f19cc353522583be077415a87bb0649488e33a82b4a4431cfc29c41238b8e08b208ec123001e047290fc06f012d1aae2ba85928ca71c5c38f87c48c9f011c12745978ca6165c32746a58d4a1eb4355521b8c521942907c0f301e207da423c5fd1083486c42040c381860314423446b8cfe11aa159c3c505651e4e2bd867f08dd1e463c887a90f2500160028003241d48162bd846a908f48142e98846a40b009487e4847803e08ca400c801108d2226464888890934814424521d924223e2441c90f11191fd63fa8882a437243c4715219921e212290bc885111d48563ab8650a42704f40fb5211800a0004472c5d707e51fe63fc88e4910b1fe4442520f8c52107a906c41f24171ffc42652098ca2481e4469205921e23b2449c7cb0d310abe1e282ae8fff1ffc4495203921e2102900c903109547fe46891fd91fa206a8fdc141028a00728fcc143027e00728fbc139026e00721e8c3bf07a147d639f817f0a7147ce04f82c501a947c6025824ea3df15dc212846aa3db0e8410983d083af075c0e7873506ba1d8c8f5c8611242244a1e5c3b707951b8e07a82fa8dbb1b8c2d086dca3d347a48f58347065e2a428f5d1e9187a0cb455551e986820ca419f8a98a18f0a5c14490c6957f140427f84f3157d2f068f4838d06f22f042a08bc2a3d347a41c08bcf0a822f428f4cc550a82314a8f3c0f50d760bea8f2c1dd03ca06fa8f0c20f22eb04ec0b3514382fa05ec8f045a98b520c3c180914e8b53450c1829174802f005c2d48250a3c7169c1788250a3c303d400e85af05f927be16382dd13dd477e8ef868f0d1643da8efd0f90d224612871d0e321ca1a448a950e38d1e1a2c87151dd8f621ebc8edc043008e07da8ecc2c705ba27da8ebc13b02c947560168120a3a70a6414a828f1f85) (ReplayFast.packedGroup 6 0x4ec60c4874b0a754ebe1fb8468a75b04340cc482987ee11b43dd84ec8f33056441488c68d370d7413682b28d2b1a6c3cc8694a75708042c253a983fe4e9e3ec83caa74b207443953a3815a0aca9d0c7db07954e7e952939da4f2066a9cdc65f244d4e664698856a72f1f6c1e592610b094e560508458a72705c40cd53918e7e14ea480c87512014e3e10f8590a71b4e042c3538b839e0d729c4c1730e664e1e241852ca70b19a434c53838b0a4e0646988fea6ff225c40b537d8cea0aca9bdc67f05654de633682a2a6ef3d4c7a584bd1eb54c0606a93010d314dd6399852ca6e707b40b353718b064dbe3b1936d91ee23329b5d2a526d347fc06a43d3877e0f4a9b3c51726cb086c35553638ac616429b0c03325154cee04f80d4a64b1004207531b8426499a98cc5c10c454c4e10c9266a617034c34b9301903e240296dc6730d414a9e1fb84eca543028406a52978f9a15442c1528f896240ba944c8fb0d2d4a1633a82b090cf219c46b527b90c20d6a932c1010d8a0bf292cc00b24930054090523980fa0372376c3c10dd90ab61e282aca46f00b491c522d87864a12912c56d24590f561ea9236838f1b9c0e3520d89fe4c628f9c20124f53f261ea928e987b13fc98d4929a03e4c2a493c56f260124961498fc890971f4c42549238f964a9a490c5bb2491247e165933a922f15bc99249158e7a4962488c0692419243e1de92da92134c4c61e490385b64a5a47ec3d525112176316885c91cb0a4495048d58ade4992464c1e1244923161eb88e485430ef41504277844a09da13ac22504e9108e1ec842290ef08248f945858ada16121f7c3d707dd0fd61eb83f48477088c11d4239844608e2151c3bd0545107e1ec841e86b30ee41ac42a5877a0a9214fc3bd053d0bb611382ec87cf0f541f343f187ae0fc21f9c3d707e5123e1ed848e8a5715bc295452f8ade14ba22cc57308b114a62b78528904321dc410487590ee21d2433c87710cd216643b8858905321dc414481f90ee207a0ecc8d503b103be46a80ee90672354419489d91aa2272434c8d51189207646a881c90b721a442d481590d22052405c8691015002646480089153232445448139192204a456c8c9115923ee47e88fa913723f444d485591fa2152458c9091161217e484885e9173242445c48f7922e2452460c917118122be48b88ae90c7245c43148db9242236a3fec9210ff922fe49088be916b248445a48979242225a430c92110c122f647b88bc914b240c452489192062242408c9031021228e48888a2907f243c41f47f3921e1fca3d3c9290f4d238649187a691bf249c3d348dd924a1e9a46dc91f0f4d166e46e859a91b3236c2cd483f91b2166a41ec8e10b3520ee46f859a83b320f40ec483790760762410c83f03b11ff641b81d881df208407740098ffa00223fdc7fb00111fde3fb80088fe71fcc004482d840215b42c288cd122e20b40b88199122a1cd43b088cb12422184185835a86af0ee41ab435b87720d6a1aec3b906b914b62b7852c89ab15c426a44d98ae2136226bc57109ad136e2b884da88bb15cc22e445b8ae6116a20ec3d9083910861ec842088370f6420d45838ada160a2bfc56d0afd16062b68580a67f083499f532387824c8a910c5772441164e2ba859287a708841e952bf8af24afa973c3c125cd4bd61f192f4a54b082c95252918d8a4a42927c3d7249d488e1e29222a3eb157c8fa42b1878a0ac2237c57b08dd14d62bb853488670f8421944698af611a2233c57b08cd11b62bd846c86430f0c190432587860c92193c3c3064d12661f1849886eb0f041ba436f87820dba1b6c3c106d912861f184a089370f8c24d44ef8af213ba276c57909d913ae2bc84ea86470f0c19151ed878247b2200c3df0801127e1f1849e89cf15e427344e98af213a21e7c3bf079d0f361df83cc8b1f15d42c7535f8ce647ba29ec5770a7914e62bb85388a6f15dc29b453b8aee14ea2c6c5750b19162e2ba858a8b2315d42c8534587be4d1299bc511266d4d762e69280a5e30f8c978535b8ba24a62955c213255548be2bc922ea4670f0c91953598b861b6a9abc6750d514d5646788279212209a41cc83903b14d4e0d181f6a6a3169c36d48bb91aa22ea9a7c6750d454d3610b80e0a1530924125800b2669407680e90a8a697084c1e8534984320f429a3c6550cb616c2156c7c5055a07da9a2c04b0bda10029a1c0b5016200729a0c3c30dee04ec191533f8ada1f6c2c1533da06e43d40c68fd8a6770b341678a14a14f4c74350501fa03e129c26084bd20ad407e80f84b50962416280fd0770992465a24ec3e30939407680e901f0992429a80ec4b50962407299cc3930a9e4c0a99bc13d215d4cd62ce822ea66707fc1be933182e20662997c4b523314cb626484b52335071e3e98571264a120c45f88c11242245c46588b71096071c26c532b8fa613fc2a7931526530804993c8d7033220d643b8834a6070834981532582ee1ce4241852ca6471d041b745878ada161a990c4ff09ea2e1298fc50309fe13d455d531d8ce219bc2d8431f878604ec18f531b8402153c98cc56d0fa6212c3889317919e241e4848906a62b15b4100854f0b054c4e989931514b60cd452c5315869a0cec5b25313869e0ce41a58a90a62331d42418c7ca61b4c34988819103263c42988cf33031a)) (q (ReplayFast.packedGroup 6 0x35ae6d68dab1ad536ee2da92409b570f041e18303062236ec6d595478d760be2aa2c5cd256536b6a138dbb07860f04a5a8dab1b5a55141e083bf07515516a1383c3078252d46d580330f721ec41df82330b9a55140da8789075555166dd8dad861236b2aa1c06301110d4e1a9862b2591550635c945caa7f06cc8ea553d8f021b72a9dc06f04f954e62eb9537807e0fd2a9ac5d7259d54ce26e92e8aa6303dc08f552f8f060eaaa96c6b925e952f633594bcaa0713f4a81552b87721cd446d53a58fb2082416e93a4aa53125427755278fda4c4aa92c7e50c3a1a8aa18c6c32861548e39a8762aa431eac276551f8f5a1aaaa19c0a72865547609e8160aa371eaca8cc7bb0d45545e2a187330f9a0804a09839d295152e610580a12972161aa8ac093042206faa89c219079954460c4874b0a7152ae3e694aaaa1f1f9c392550d815202ac00e550b84364f063f093c086b705c439a835aa7ef08849fb5509843e1aaa8eec7ad23ba0ad2a23c20b08e6511aa83c21d24d150361cf826f281954161cf838b1789540e09686e709b1540643188e0a9ff11c453854fda6da1d9a92ec06f24b94e769ce8582a9f70cec5da45ada5aa14f403b8183050616b400e53858bea4e12a7cc6470ecd53de0a384eea9eb150c52a54f381fe03ec0fb52d7837e4b5c0bd8282a9e31ccc2a392c0a9df0f040be81f6a89f02dc339944ea9db05f41b954eb82fe2b4e215853a958b2b4c2a18ac4a9d315342809302a8bf0a0433b945ea9cf539c6628a3908e6329aa73d4e708ee11d465154e7946a11c451154e58cfe02e423654d9a9b22feaa71c3eb04655386a6b94df801a08caa6ec35d0796218c43654db80de535aa6ccbf708ee27a2a37d46f07cd535e31a8280a87f0e94a1f53a1841a4e82a6ac3291405534e35d86dea9a305cc2a4884ea7a3527c0c493d106e550ee0fe84770fae153ca1d54cf814207f42399413299b47fc06954cb816a091c15a54c98b921b6aa63c03d047553160f68326a98718ec14154c1821607ec0cc54bf8e661d8aa5ec2c90d2d5236a468198a9771ecc9188322a973116444dc89b11a152b62a68207295952de2e68662a96b03d417b54b3828e13b2a58c13d09d952be16d82d516b152b628094ab8b0652a69b68760a94f028404f8c2083af09bc0eb53c58f9a4f12a52d3430569528e23592d526f5528628b9294a93f10b40c3853aa93b005408c5497884a525aa4dc6d30226421a985c7cb03fa191c041930aa933208444f537fa6fe0352a4bc7a90f5a525629d949383ce4812a48d2670f561eb4a3d548fa796066aa46c83310c94dbe4318850a513191c16a84770f9a4a949b788d10f3e4a22a45c2c9174d52269e58760a90f00b404b482d8aa220b2a42c13d254d520e1dc88610ffa0d6c092948185ce0c8aa3fc1730a5951f60f3853aa8f308f415882af0f7651e2a0fc45b08b2175ca0f8420a8f708f415a947983da0c92a3bc17506b54dee05c937aa8eb021c40a8880a8e722041f353df84ee00f4004884c821304249ef547191221feaa37c5fd28db1fe443d546b842a5022a34c3f708d9519e1fb8466a2bb45fc82584c922b951969b68582a8c71094225546183ce0382a2fc63d240951762e186dea76f1cfc9db545b87f611a29cbc20d272d51662cf85ab0dbd515e2e8822ca7a30a0413e863d27a151562e392b2a8a7173411954519172233aa27c3fb08d9513646088cc8a53120c294544b8796066ca24c83310e5511e05080d2a88b22d44658586a8870bbc00e46bf8d7e1c0aa05c171281505e60bc817b0039510611a826aa8170e2ca0552a9843a4aa2a1fc17d25b15096335809f1196234493f91fd11f64ab4a1280d2a87b205447a543ba4c64a92a1cc7e10e821e3aa1bc26926b550d637c87c4a86719b422c54318d7e1f12a17c213285b1fb41e8542b8cda0a82a14c21325ad509e0198fc4a84b0a4434b5423806608caa10c7ad0569507e3ff883aa83b00a4044541b8e7e155c3c75419813e19ac98554178d6a1b7aa0ac3970f9e0f2aa09c55128231f342c2540f8fc64d22931c8d111f647f4465927f05b6027c3359263121e097c06a46ed85921bb2a06c17128171cd41ae54098fd61642a03c63504fd484e2bc9212a80b1fac9b154038fda1aa2a00c8f710d94ffe08b811500394ff611e832503da488a9cdc7df27354fee04980dc8acb1f842b253f98ac608549fbc7ef0b214fd63fc880e8d3702640e7869aa7e705fc9db538da71a1a5a9b7c7d726de4a929f8c7f911dd4fbe20b8458a71f1f842b0938ea7db0abc15a867905054ed62b087e127694fae8ff8586a7d307b40af53e7814e116a9f2c551273d4f8e3a5853ca7c3187c35453df82da06629cfc20108ee0b5404192a5273e23440e791fd01a54f76377813509b54f6e10b80d8a7b311dc16e9396a7af04ec19153958cd24e529eac5a105f54f4e162809f274b0f2c9d280d285eb1d140c082f506e94f460c4853aa79f187c35253cd886611329e5c83512394f260ef81ed02c14f1e09d8324a78b4dbc2c253c38bc609322b2c2150aca16429e0c5610b214efe2e6822ca77b05fc29d53bb8cd211629dcc86912354ede212853aa73f08049cf53b5844216429d9c42508d54e2e39a89230cd609bc47c927f10c24e2c15041d78e6a1d8c0eb891324fe0a829b1c21526c5) (q (ReplayFast.packedGroup 6 0x557c0108d468bf335840108d108493000c96e8d6b2abe092421c84451d7e3a9c7808e8908ae48444438891083e18b471c8de2849335ac96e955f081d03be96e8d6b2abe3894124825301de17e40178d25118a33b47218e5f1af623a44048f06918b4b743e181f30f62078422286a11d7e03847808d110d2203344624d259bde111470445f981de09241298e2525ba35acaaf8d251c0a37d46f78ce3087200fc2fc8df91bee238c22b95649a4b03bc1248e2503e607840708ce18f861ec496e863f0d4611bc3468ce1118a18ac3148e4908723a4c0668cf688df4b7472f846f08723a82670cd6b0f861ec496e863f0d46094caaf85b50d1a2314670864d11de1fe42fc8e75019a33c2670c3c5077e201615d82d1182d11be3e18d6b2abe07cc20b846f0f624b7431f86a31d0a342c75c868f08ae033451040ef84924b743e181f30f62078467080d90d4603bc6858e051e02356c06388c50d1e3ae2344c80f100a015a077c7c30f624b7435181f303c20364129868901de18ac3148cfb199e3704ab88df6999f1a346674cfb9a4a55c46a04ccf918a031c0658cfa918b0f0c1df95928d131f0c3d892dd0d4607cc0f080d91ad6557c7048e891a2235842eb803f018e015c40588eb0d121a4475f468987860efc2ff8a15076b0cd450040ef84a603bc1da88e91012204c34486eb19c634a401f956900ad1bae2da8d6b0d1a193414582971c723492344cd6b2abe33c46fa95951a76031c14b95751b990ed62da8d6b04a6557c1da85f91bea1a3414b864c8bf3175c245c5b50bf61a343458df881df16d46b582532abe0f0c1df88f311de202440987f9076a03bc2458df519c6175cac18e6b0bf9122e2da868d052e053c6b5955f19e237340639571010e019473843b58b6a34a469d868d029f175c2fd40ef844a23bc3fc88f31026202447687f5243216d46b582532abe0ed403182912a8609d404392c902e217e46fa8ccf19c60f5c2eb803f2b0620fc3f988c50bf60fd40a8814f0e6e1bac24582eb01de19b434488de8bf316d412983c3077e1a3416280c7187655cc19785f89b9f16d42eb868b0bf64fc43264ce19c4a558c96e8d6b2abe1f0c0f987b103c236ac6e080d91b8e377c6708dcd1a4a031c21b846d1ba21aa4ab08dceaac7092471292dd1ad6557cab18e5f1d0a342c7028d5b086e55a414480631d723a84aba84570c5a2034441841eaac7566421b82532b2e558aacccd6b25ba33b46f78d7b1a6a031c14488e9102655d2ab1c1f303c2036496e8d6b2abe56646698d479a52351c0669562ab331f0c96e87b10d5235acaaf95512ad2015c40188070fea2044aba82891bea37e46fb84571189565e6b581f303c20364aaf9599086e565c669803f1a755666676803f1c85565e3e192dd0f6235ac354955f07860efcaa8803f2ad237d473a86912b272854ac8c329140155460f987c308da33c46718cfb19ee1a440658457144154d635480df0d22032c510552fa42e107a854c0cd21510d4e1a992cd909a204caa14249849235aa854c3c5077e09949664e2587ca4b746b58e252152342c671957307ce21ec3fc95910bf61a4467d50a99ad60f0c1e290a92b2635ac1f292dd1c4a23f4aaf95352a5e37d2a9ad5931ad60f9496e8e2511fa21ec3fc8881101654d4aa855959c7235aaaa8cd6b07860f141df95510bf618042ea8251007239ac02c55519ad6557c3488e74aa6b564c6b583e525ba389447e887b0ff22204405803f0bae54d4ac180570bf6052416482dd2aa1564e6b583e525ba389447e88811016557c7428e05007e564c02b80cd1d71564e6b5959187860f14854c2532151563e16482dd15054b766b583c3078a09a496e558d8d724b92ac4c33313b155ee1998b98850b16ac1424e499b8e55c4724555b911220eaaa4c267004a220443d880b0ff2016419d92ceaa5f175c01283c3077e220443d880b0ff2560c9678e6b82921c148f44d7baabe390c2eb82531c4a17f43858e6b0ba235ea783c7b10f7e00fcac180571e0e3f143914f0782920f0c1df8f072a924cd619d834d17553c1e1e283bf05a20aecaa88c1884930f0c1e2824900163c1a66cd3350ba208cc0198cd92af60c0c673533583de1ec40f083c30f7e0efc3918d17266a00cc0af91e8a66b132466c82330b4256241828ce69e0f0f0c1e29335049538e61e083c3078a09fcaad827c9c4b563472f85bd1e0216fc78383c1077e55ec71283012a5e38e2ac6c5b30b7216dc6bdc2332aee00cc1818d7aab172d1c1628b4cab130f041e180f505fd561e2e487810db156162988498ab0700fc02c46db8b561b6aac0c6b925d155fe3c186e0aafb00fc0a88058aaf70f041e183c505f20bdc2d39579802a0942abbc3c1078639acaa38e1aaaeb018c0435573aabe175c678557187820f14ab7c63d00f20a12ab6c62b107d55ae316841eaad3031c0648df8aacf266419a899caacb1fd446255638f861ec435481f308da356c69d8d411a52558622b86911441557e1e183c52abb17b40258250aab716940098250aab351240cc555782ae01621f7c5d707dd5556345864caaa701a43168420aaa30f0c1e283bf18020cec541554f8d721b62aa6c3c10786040436282feaa9723c4328485999120cec61d47a790b21e9aa9dc3c1078a54eaaa4c3c3077e36b65ea8333176d36ae1e083c5280d) (ReplayFast.packedGroup 6 0x12ac2228e62aacb3c14ab295711dee56647318ea109563b52accd5711dee01f41a98ea503ea078c2bb857b1d7a3a8476a852109463ba42018d0f01b63a1cacbc0c908ae2872ab8c781149a110436e851b0829559678295651dee39d478595691b3555569489554aad313242208e62aacb3c2cab495651b3555a67858ebf095a3b52ab2c4c91cc6538e2e994e2918b0a4446243538af215dc1a98ed50af655942198019093555961a98ed50b564bc21a9c3531abe10e421e956886a755946cd83531dee509c2568f0a87ab16f41ea4353949a55946cd957106a606d4acb87851e1610d42588e62ab2f15d42bb856886a73c14aca87b703d638ec1b995972b2a378414880630c5615d42bb8569086a062c08a8e63005202241a988151c5223d417e92150d763c2aacbc7b70f5e509c3c555958aee15ecac9c0790c7a10caabbc0f52ae71aec17e5571886e10ecab4ce6309563bdaab2c4b31cc610d42578ef6aac71e142b455618e9a15a2aafc013012d293632281f503c615dcaaf8ed5149a357c75e80db1a1e032424189a2959b2b345604ac78aee15ec2418ab0949b557c76a85750aee2934563874d0ad2110c0d98e630966366aaafd2f10af23afc6cd86b91e161274aaac30b1c51554675f8ed4959b11c45614ac7aaa229343e087af0af62b1c6cd8acd0ace3af435093f11cc6110c21a8ea52aaa044c525555583ea15d40f184571d0e5554564847501b62692aaac64509e6100c7744acdaaa23af42ba8acd0af62adc3e087af08e21a845684ac78c8a15dc75f8ed52aaa120c5635555aabe2932aa8ca4d2aaa5544aafc567023955566cd8a4d08824fc47315551949a3af422381f50aea078c2bd8ab7159a11cc06f89aaaa33174495954f78af215dc744523ba84e1e2272fc0f5023d2b160068432949b29345628f0b062248ec6cd4ac58f5e1ef452687231e163bdc2ba85771cbe2b1436787af03c60d049338aac9cbf2b343678aca949b3bdc5268e5f0ba253da72fc5750aee397c2e892b31abe063caa84a4d9dee54645265551823a366a526c5750aee17449598d5f023a366c0c78a4f0a822932a8cc7b70f5e078c0f59519037e55143c755198c8a0e9ca8c86d729ef509ca7b551983e215d42bc87bd0af614748f48ee906460c9424e93451daa134c74354f783c607aca15d2b3037548263509208a5bb029ca15523b8f6e1ebc3648e750f11191632290a9157a3af2908c51b0db919163e087af0c8a1a8432e942325f5191675e85750af24824908864517c948262bc857b241248ec64992dd08e628aa55ec5750af215ec5578abb08e22af2a7ad2450b09512e648847514514fc626484b31e163a8476a53819022201a96ec1f503c6036a962c7d708ee4a94922d3810d3148ee0fa857903c615ec238847701b6286a904c1f50aea15e40f1857b192232d423a80db1451191675e92090aea15e42bd9211192232d423a8a290126343c59985491dee111c2218f051cc6103c322923aa4233af42bc857b24223bdc2238443087a3c147318ea50b7a4b1423b9245081d48ee9a2923aa58b15e42bd8c9308e6115c7439245a68a343c91dcdb7242f00f47e452118a8248262ba85790aee15ec6568caf08e2323a854c7c10f5e1aa2783c29d04713c06129935a894315e42bb86ad0d5e353c07b84a09db7173494c4ea79db63a9c6904edb9db61724a114edb9d7e353c2588d689d7f15e42bb8e929d7303d49624ea7899212cc6b48d4f1d431ae49784e9381ee126a744c3e325213a1669f93451a4539d62e694229ce31f343b34e6b8e9606241b94e5f949a53d45274e4d8fca1ca2395c7df0e553926a3685fa9c871c3c12e85fc9c4b099491d4e09808208e26fcc35f25a937de3f295190e4137d692295549bc71cfc29a408b8192022a6efc065010d37460bf853c9b9b01946d04dc18bae00fc1f94da18c52107a6bdc62b05224b226b5c7410f1535862ec94c69ab7175c2fe4d478e0253da6a0c0650c52482420f4d0b87820efc0da8d0a9a7714c497a4d29853a37fa692d4150ffa21aa68ec5c30d721c7436f4d1183fe512a685c785075933ee3c08cf78b921b82678d53b1b8d054e0a98058924320244904ced8c561942669c59f0db520064008880999f55346678cd919da334c6d084b31db533b61e083c305f216846678ced25663472676c3c107860be42d084c9256634d2670c62b0c9933661e083c32a8d014e01e815100a5334e1739576999f0f041e194b4924300f402c48c58c562482375c01905fd17e62eb848b8d1617ea237c5d70d2217ea124c065083d03be96e80ef08de09246ad80211a150926077846f049235acaaf85f9004234ec2eb82671a52122c47388f10dd618ac3148cfa8bf311bc66982490c7e4b743e181f30f62078406c86a3199e338a237c0ef08de009496e8cd91ad511be12492dd1ad6557c23785f90872103a237d2dd03e60784070846f1c0917e6124863f25ba35acaaf87c303e61ec40f08ced118a33c435085f901c233846fa4ced8c7e4b743e181f30f62078467b86a10bf203846fb8ce199c242a2462c24901de00142fcc1f303c239342e980e11bf23384940400588ae001490b9210849303bc12485f9118a33b401280211a6933b6676802919a523166b592dd2abe1f0c3d8843724fa1aa44628d0b2aa2334a462d2dd1ad6)))) (q (q (ReplayFast.packedGroup 6 0x37ca734c1071d863afc6f08e69284e12ac76f4ea5820e17642eb94271c5139a6a138efe9bc339a42618de09cd318ac14882250b6a395471d8e5d07b61d5435792429c1b00849714d15820e367c68a85b71d49345670680211a2938360838d9f1c1a0f9c7348ec38ba6508a706c87b0ff23b647618e0d1dd3094c7c84e0d891617ec3488e0c9db321ec3fc8d9f091639a476c85fd0e163a9276ccebf1db2094c9ad84b11e1d122e2bc857b0bb2175c2454ebd8c56486441f8d7b0d661abc1a88e1d2aee39ba746ce691b9618ac920448d8af215dc24640e581ca3a3475e8ee900663afc76c82330ba612c47344ee99cea039276ac4571e153af60728e8d1cea3a96a138f0e9b0315d42bb888110fa20546c04e8d8c7e039403e80330466174c2264db988ae23b44418dcc9b0323c40448651031655824dbc5d9007a097c11c448d9462120c515448b9d1a4d146dc4489836a15d42bb956284b318d414140e59b0a03946c484571b1201f408387c103ea1ebc0f1857b2a6a35ca072cd8501ca041c6c089b704b235fc24484411b3d12262bd8579268a35b466e803d04be00840878d8d044601941ec8d0f0b6a18a424488e309163622244c7f3091a20fa12cc0e51b0a26dc2bd85791b024d146b6822300ca0f640838d0f0b7200a41f3887f04b2367c314883b0d5a4bc42448d8c84b300a42dc83e7110220542ba857704b215a40c580851b12391e0648cdc84b316e401483e710f61fe4687857b0af24d146b682590bfa1c143c08da50e12364c9798d8919ba0524064921684b309646b949b7936e35fc0838cdd005216e42bd85791b024d146b68d0f04be00f41f38c9b90f2480caa4823a936f337403e81070f8207d43d781e30aee11046c480db1b3e1a84064868b1461039664d89b71b2e36146d280e5098635fa687c5790af617642eb8d6d143b4d146c040e59b4a041c07287f78972364a072c0e51b1a14846c4807d03ea078c2bb857b0806360466e80db2b2d03961ee806507b215e42bb92911aee4bc424d82270b4e039400a929d19ba36046c4802108ae00fc3fb88851b8126de64d807d03ea15d40f185770af6343c7238ebf1d4a3af420180db136e3ac473d8d0108ae032450f8541143926de64d8d0f1c8e3a9475e84ad1d8e01f40fa81e308063a4406d89b71a353af675f8ebd094612e476f4ebd9de612b47664ea59d7e3a642568eac9c8f343c64d8e471d7e3a942618ede9d4b343c64d84ab1c8d3a1ea4c84589cff00341414e6388e6028410593eb01a9391e75f8e6f095a395271dc5790af617642eb8daf9b5e4d147234db38af215ec6d993451cfd38a62bc857b1b7e4d147484d0f99363bfc75f8ed11d3e01f40fa81e31c52397475b84a71dca100c06d8d0e9c533afc6f0c4b11da136de2bc857b0bb2175c6dacdb5268a3a0a64dd4271935366e0148089102a51ca6afc6350cc5343e68489b71d05326e750807d03ea078c0f585771b2e36140dd8d8d0a42326c6878cdd1b12036c06489b89a1f36146cb8ea11b1a148403e808303ea15d40f185770a9e036c5174c9b8a4215d42bb8aef0a9e2fb23fdc2891ae51a263fc85f686a703d417e41079d7a1fec77481071d423b541a984a31ded0d4e1a987fb1dd2326c71d810727e2398c7508ed5029215e42bd84431abe10d475284411e0a0a64aa8811d0316366c74393451b6e343c780803d00420324344808a9b37134c22b85750af215ec2808c908ff7041c9f88e631d423b540fa81e30806343c75e8e870ff63bdc22184351abe036c75289b78192115c6f047fba7e2398c08384031d0e3af464d8e3b1d423b543db87af0a7e26dc22284391e0a1e3c752875b08ae1fea4dbc53f1d7a041c6878c9b1c763a8476a81f50af2078c0f585771abe06fc06d80c9032626dc24189b89937041c9f88e631d423b541ed83530292555477b95651b3600d408f811d01ca03d40d88e291abe089c68780212ad23ba42018ebd1d0e032401f8f0100ae200c3f9806500c6326aab4d5551dee041c75084a31da955960838ea1095e3b52aaac1070aea15dc3c28569036a55466cd835302a2343a9f8c1071d423b541a9814909563bdc9f88d9b0066047c08e80f5036a38a41808e3a9937326c7524f0b8082176c1f947fb8aee15ec64f852108723a92083d551020e398a087c5790aee126c97880150b4e4a72083c3dd1e160d4c2bc85772aaa366c08784b50982131c0838ed51dd23bdc94895691c52110c2018f05044e10d46af8ebd1d0e343c75283d7007e019422b87fb11223732aaacf0b03ea078c75f8ed5095a129c77b8ee90886100c6af8ebd01b63a1c68780c91bc2115c21a8ea49bc315e42bb857b1436120c50e4c9bab2a3782526c1b5023919162cf828286a755945268e630b7a0d4c75286290c8a4fc464d8d9b1e163afc76a84831a1e009447e8f0110f22204441880b0842001c02c55519e16326e26484b12aa2366a526d5551daa191424195712aaa3b545268f0b2aca18fc1a98ea50f8207d43d7857503c615dc2bd84a71dd2100c7438ebd0d42115c64c8c9b088611dc06d8a1caae3555476a8a4d1e1612b477b55558aee15e45268f0b1d7e366c1ee9554949b2934a1392fa82c3509c0b055658af215dcab28ed507c64a4475f8ea11c52366c1858f0aaacb55946af8f05088e3bdc78295651abe) (q (ReplayFast.packedGroup 6 0x71e27c81c6905b0e144164e138bba384a55fd31f157d35561058d549a1f15146874cc389f2330a395c3c10e5517e62da85f8a43716f490d523f8b6a48fa8eec0b523b9490610593d8a47715249c449278a92249a425c56d1095248e15e892284eb0a4413a52178fda499a6f0c1431bc135161c98d449ac3097c6b052098ce611b28fac6f92a510d6e1c5835aa1531574a75508583fe50527ebc20128253c762ad93b69e1715749f9485d844a2172782c57723e93c061d58ef7876605f41ba4ed98b7223f275ec5d325653a9e3468b5684eb018c31582749d4b4fb413e4e8d806606d40904e898b5e47ec00e83ff09d93a1690781209cf310a405984689cd31c04a594e518bba177c3e24e478b8e09aa720c06f00d60aca71fc5851136116a71dc44501b938de0bf85389c5308542c64e138c5e17042d84df58aba127a6f2c04503ed3786121832488bb029c336845c9bab37546eecddd019203347eb4ddd9e3a032c7a94dd5a23a372e7c280c7200536de08f81ba9b67130c26490849b6350c417e4daf8af602bc0fb4d9f87be17b49384d8983fe082410289909b0b15b42b88cb69b03044c0888a489aef080c1038a349adf120c2a49078957f2afc5658abf09ee32da6b4c6770b6135962aa8425292e16440ed81df0a761ed49024d558592027c23b94cd2549352e32387cb0d2d351616993a89a7f028423a866908b534e611087ef0b1d34ce03782829a4f1eb43da87889a471f743904d158fd24c4a687c17319bd33d6100819899bf08040cd4cd785a60b744f24cc38fa6081ca229502959b0b6c06a4ac78a361b7a359d4e30d660fb42f7840e957b131c25d8ef2931712ec2578ecc9027008cabe4759803210ca359c5ef13160f644098db3020a1acc3d785750af21ef42bb8e7921524bec0a8851d157a1c8c750875909062b34563498b8bde0f640878759102612cc6d98403131528761d2878c931715e42bd8dae91b303d40904813898212a4409488b820a0f62358c1b1290d122e35885ef07b2175c2ec88d91c5236cc2458e3b1d4212cc3ac448b8bae176420188d91c52122c44548d98bde0c441ec488b8bde0f62409ce291d421d623fdc87d11e2192a358c5d70bb21fec7148ea10d621d642528e3a8ff717bc26083d88d63175c2ec85ef1d421d6425484a301ca36dc22186b08eb315e42bd8db1268a39ea245c5d71d4239ec2ec86b30f8207d43d781e30bde12cc2578e3b1b6e110c2208e791a7e036c24586a11b951ace2bc857b19ea4d1466f46b18af215ec74246af807a016411c8689a406200a2cdc06f05011236405888a87eb15dc2bd807108650f661fa802f1f8a12346d2848d0d5e041c2db8d0f07ea1acc3e087af087a111c6c28d9f0d4236241ec86290d161ac446c859b0d111ac62bc857b0446262c6b684571439166e2cd88f10d9a192a357c5790aee1abc3588d8d1d1235da250c40f268a09aa246c3f50d66110c0d9802f091a1674959448d881e492494e448591c617da1fac6b301ca34840f887bd07ea0c9424684851a7e12346b48ebf1a9e12c42538d3908063552246c48923ce34cc1808d2e890b0fb408383f51a4609742ec82230ff635942da8ebf1a9e0f6c3d787bd0e4635a438584a1090a134c6aa92f30292330c2fe843511c63514314883e890b1fec3e087af2412352a1fac57b0af24d1469f87fb1aca041c3e087af03c6499c3518d2d0d1a175c2da8ebf1a9e0f6c0fa857903c615dc66b80d9007e389447187f507ea12143ac8d2726221234aca82d11a8a18a44b5883e890b3afc2428d4e8ff73a9c2208d388eb308942da956c8d671edc3d786b30ff648ec3fd86b301ca204ca1387589987359469c8cd71a7e16d401292e28eb31d643d781e31ad23c3c77f875b1c8206c493383b28eb31ebc0f192671a2a1d543ac8d65198638fa68acd591df61d5c71b8cc383620eca660c0f527aa508a462c2fb06e9204e3fd86b30f821ebc3518033020e15d43de85771f8a1c8c40988c51c261c2c6648541198523160f187af24ce23143468f0f0e162ffc1698c8c918b204c2ba85771982150466348139df6380c77f868d0e16332a3fdcd970d66367c3fd8da50eaa1edc3d7878901ca348440988c50a8a34540498d9f020e1f043d781e31ae61a8c3468bfd14760b449338c8a9a2b367c08387c10f5e35cc351868d168523166cf81070f821ebc2bb8d730d461a3466048139b3e041c3e087af0aea35cc351868d198d1fee07295191a411ace0728e752a8a3482072c10701ca565435984371cea35bc6c48d7f0b7200a41f38881102a1fec72395748d6703940838d150d66204caca8d6f0b6a10d46bf80291b01204e35980e52b2a35bc68a8d971baa369446288f3102636244728cdc9bab041c68a86b300fa1f040fa87af03c63a846c686a11b12337406d8dcb8d16032424646b3820e34540728ec31bba3afcaca8dcb0d6637847348dd49bc3565435794271cd23792359cebf0f6e07ac72a86af0d6639bc70e848906e655da6e5cebf0b6a56546f08dcb1c76395411282910c560f6c6fa8e509bc356546f08e69805216d46c0c3e70c560a4403180291b0137866f094271bc937cea3692ce9bc33afc2588dd49bbb3b0caca8de11bba372c75f84ab1ba9378614882251d86041c2da95951d7e37847528e691caa0f6c75e88ed1d1a) (ReplayFast.packedGroup 6 0x161aaafc00b2abd570eab283472b615706aaa8bb706522f52adfc347068229baadec33f169956ee196833f175513f628284fd17c956e653d8bf709f62fa2404c809109956de0d38096ab6b56d416182db13ad558e016956291132114444924eab6b270c1648b46ab6700941ea55b1932a0b2453455af97320b244ec55ad8a1a52c2ad4ca6f058e29a2acfd0d517a9505619a8a6aa1ab0b1c5d350c986ca0a0a185c7ad0f7617442e3830b21921c8c9338bfb04325672864c30b21a93f8e80a80c71f390c2e86485c70ba22d0c2d087ad0f761c8ca0a92672b2e077410c830b1fc60d1c4ca82c914d20cbca9a8a6a9fc7559453d832d2a6a2eda185c22b256a4934007803306163f8c1a289c2ab33265416d8a56a82b2d0cacc95a92b3e0d1cad6834114de085ca0a55ad8b3e16743e187bb068255540498a6f278e04ec9eb83a9042e08f41b08daf0d01567e95a9153015a036410b83472b3d56a62e385d10f761eb43918bd5058e2e9c05695a92b574d3453d55a98f761eb439195a7867e2f52acfca5705b229baaccc5c70ba21eec3d687232aee56641a39555278e3d7aaccd5510f761eb43919577296608f4aaac32f06822eaa9e9c0af26993d7e53782dd13290c2e7ce8f350d9e0c2c9e98f5f295f0e8c17e4fe385b6031c80a8fe30d9e0bf41d18b5aa49b52bc4f44fe3a02a3ec41858fe2a2a7454c16382d9168d454e5a682c31739432686485c70ba21eb43dd868d0e464932864c5c70ba22d0c3d687bb21921c8c8a9924dab3e2fea8a9c5c70ba247442d195a904525554182831122a6422407a950d249a4f6c9f58118aaab171c2e891d10f761eb439195a904521684ad390132aaa499c98981dd2b560c94acc8f9b018e0d1c4ca55ab860a0c448a986e32111569e3dd87ad0e464744ad593132ac6569aad5d5512aee19fc1a08bcb13ba11d48db55a9845600ccad3c3112111569617c82fb07425582864d0c92b4943565e985d10b8e1eec3d690d4ab4b171c2e887bb0f5a1c8cad1cbfb0f5a567eacf95a186822f4aacfd3132b3b0d1c53c5415a82a566e0f680d8aad34b8402b50c9a19203743dd85c70ba21eb439190c92b2e1a4495a8e472ad22f541638ba7047a0ca45db5597843a499aacad59714f54e2e2ec938aa19317442e390c91c8e56543d693130f761c8c34895692b33559453d823d2b2f0cb45db55958ba2171c3dd87ad0e461a44ab49576aafb0d044ee557797aa55c616e89e8a1931eec3d6872321922d64a599267043255b61a38a56aad31c2c8dd5565a91627a2ab1c1b10232558600c8096aaab555416e86d113d155563688bd4aaa3554416482c713b955465ce82dd13ad541616e89eaa1930b6c2fa89e896872d0c864950505160a5414b859f0b8e3fb4862806f05020aa472392b4aa0b2d0ca8290c8aa93051ca9ac23d064954163d683cf0f6a1eec2e885c70f161c8ca82952998362f4aa82c7ad079e5414a9483c917ad54a62e885c72a0a1a3c3ab91b8aa0b171c3479170a9f30b6c4d754158b3e16743e1941501b236bc0568680a9d7204442154ad804a52b2a5cc2d1059a2dda5efc47317bd52cea5989dd05b2270aa59c2db05ba2d32a56c05728274a3447e5317a62e161a9e9cb5b05b627aa864cb43219217442e3830f23a1451605682aea193171c8c24b438ba22d0c8a287b50f5a1e2c2f787bb0f5a1c8c1458295052e1a341e785b30ba64f4c1149413057251bc723825305524322a37c341186143267a190c921821c2ca21c60111d221fc76c54138b46167c6449413068e0cbc7f890c9155230ec0378d3327ae3784a21541399161b3c64453d38bde1eec3d6872305160a5434683cf04c62ddc5c98335069a1c2c5b48a63219204ec9e98324a28b17448a253f393ce4ea61628ba4a28b1a343d683cf17a617bc3dd90d58e46306e1a08bfa968717449d487ad0f6a1e2c1e79145050e4fcc5a182d3057a435460d82a91c8d306e1cd8c1aa1ab0c3c86a53f3a28a1ed43d6878b079e504c13193f2a8271eb43da878b079e0b4c1679412a28b17bc3dd87ad0e460f3c2d185a10f6a4624385826328de08a41828311228a414407a835305f6378400e818506e609e4a4c8c89057230c2a4cc2d3057a3062a37cb9305a62de29d4c5ef0f761eb42e88723079e51bca4c93a90d220c3c8dd549ba9360e441bc8bc8a9372eec1c28bd6a93346243858bfb17aa0b1c19f8329174e29ec5db9473847a4f1aa37c5ef0f761eb42e88723079e51bc13183c9169951be8c4870b04c62d62a36c0ad288b0844070542595c60b1c57454198da61b445ff541583b6079c06c4689804a00f44db868900ad504e1cd8b7aa7e72e541ca8b7696870e6c1cc838d16864d2c6454e499c920f9a9d4c7b50f5a17443c593a8a7e31c1436e480190020f9a9e9c59f0b3a4f4a9f6c03304554fae10880d8a7b33dd47b184c91e554f5616b8bd2a7532ff49d48391073a2f4c8f68af2a7532ff45e293a906fe4d2c5e953d3855209349e8c01305014ede03b8280a7532bcca828bfca1a34ea414a828721a14ea68b9828b21854e2e2dc946ea7130b24a0c522d85aa50922d7c5af24593a2637c8e8880a7096c029531f80520f9a045c021011538962da8e24a5e711cca5c52f18f9653e2967c7cd29594a763a593d0a5230e249c5524984124f4a921c5532935))) (q (ReplayFast.packedGroup 6 0x4c4cb3295cb2d561eecaa4867f24de1eb498987d12d6a5af453889952ca258bab5ec7d1040e161c46588970676276469f8bacab975aac3dd95490f5a4c4cae59665acca29daae5d6ab06165af41f687ad26265ad43e887bb2d5655243d69313079e499c1bb81f903ba084c2c384ef119a124493b95cb1482534453a55cb86762b945d8810d2b955af63dd95490f5a4c4c33c867d2d7a5afa4a1c9430b615afe4b885b092d325a42d856bda596250c19d895aad771f0c3dd8511257e484ca8e849500da00b474456b98222044c52056b7a3f613b2363c2e70d8d5ad628184ff14ed5ace35c86deac5f58c4b179315040e153452092ab14f95ac628a9294ad5f14f45f756ad8a124a52496c92d0b615aae185822ca49b49345fd56a984365a62b45d68b16a95a9e4f482c5174d59feb3f89e4ad4b05fc24f56a38a361ca2b50c13b27ae057c07a8e8cad3f02ec0fb569d8ab614eaa80c2e92a0149ee48981c524f55a6e369811309995a6628b859299bf337c2c05697890214f2b1cc4ed2c72139ab4ac07305015a4e39981732d231d84b47d3cb03315196a329522ad1b2d645ea82bf174d5a2e5d182bf17a10b2e30882caad13265c15c899cad0f04340ce56858abe4ef2b41cba9058a2f5ab40ca69058a29bab3fcbd1058a2e8ab3ec10b2ce959ee3e98586acf32f1c2a78171264e1602b3bc8cf11621332ac5d2790b010b2e32e86a4856f562cb3b967905960adc4f8567993ba0afc4eb5677ab16270c4e282b91395562eac582cd05ae0b045ce558bab160b4415d8b5cace7042c1ce8fd70aa2233c466882724ee05640e68cf486170c2c30896730d4959d61ce95b4ace719741855671a8ca39c2b37c7d30d9e53f2accd599059e0b544c9566d826a1362b34c3992cd153f62a88fd7073a53f2b35c78727ed59a636795f2acbf597c56e5667972a0b3451d563d8f5a1eecb1e566597ee0cec5d95329a6521612b2ec4772cb9598eafe8bfaacc32f7c4f3565f95e60b344de565d88e2277ab2dd24d059e57dab2cc7d31725337e93c8cdeacaf2e4c1668a38acab401c385900aaca726f415d8b04aca3226c69f564f8f5a1eec3915565aaca593615e82d513ed56bead7964b857a0b544f65649ac920b541648ba2ac9327cc15e89e4ac8f1f342a68582ac8b269c1688aa8ac8715542c5564183b614e2b1fc48309b131361a6833318995406a808358ac7b1454390563b900a5542b1cc141093d36de00c817b1b6d4e4e1008387272558de29d853503064b92b1ac509268958ce50082d1187558c63eb8586ac5f1f5c2bf562d8aae14eab15d345081d581e402955113ce4ea69d48bd2a2a7581cae8915317a60afc5d2430b8b9a0c2ab14c3991645589e5378a69058e29e2b12d625057a0b4c541562595520ae45455623aad2053ab10c09123f1587e07e81f6ac3b2f441638ba2ac3706240c0849eac330bbc1d8561787d2103ab0ac1470649584e90c8274ac234aac36e560f97960b744ef560d865a27ea704c5db1c11582e0ee84ecac132eac16e89d889fb13f4adc5607aba2454c5ab560588e22d52a5fc173291e52fa0cec19d038a067ab01c6c9259d58060b895ff82264caaafdc1b508a157ce2a88fd726da4bc2adac5511fae49e40cf54f9ab6a0b3ca7c55b5935a0b5456a54b3a97256d45ab89e705822e929eac91f29662d5c9ea89e6905b1f344165287a68a4a1c15755f1864a2d96afc82d5229d2d0e16982d5142d174e1968b6486170c2c3d68b430ba6499cacb82192be6171c72387ad0f76174439195fb229e08f4af855fd98620aec51c55fb85aa0af4afc823d13ee0d1c4cb55f9abf20d1c1978998abf3280c19689a8abe7171caf985d2abef274c16a8b92abe71eb4acb926704321eec2e887232bdf57bcaf982cd2beb298c1a38b92abe7274451c834f134d57be16a82cf13a60d1c4c95591abde57cc1689590abe732241978c3aabdf0b4caf5c2d521c727ec1978a168ba71eb43dd80dd123e2014723867f047a174c2e885c70e46103c20a93450a2247a25a1c30b168657ac95a86190f5a499c10995970432558c3dd85d10e46438caf795f1aba657c415d8347147157c61a38c30abdf0b5415e90712b4b26c40858996a1c71eb49339597005e0864ab187bb0ba21c8c72385a1047a5694871914fa29e0d1c1978a96a29f31341968acea1c741c4188830321c6453a4e6c9d1139a57b623889ceabd70c2c95a86190ba6391c20784152bd614449a2867f08ca4d34402c80505a60b5415e89f0abd7391c3dd87ad0ba21c8ca379499847a47a2a37d46f05a60af4a4c546fabd20ae4a3755e995520d1c6445499a932579e1a38a82abcb0d3c55455b780da56daaf1ca3905a23222aeaca630a022e3aa5cd5d505aa0af416789c4923f52e448f82d305aa272aaf0c55b0f115746ae882d3057a0b3c5ae55df83120dd2ae8d5d116ee0ae45af55dd80960932946d28d00b926de01e94ac908317644db88410bf5576e63584731905576684695d7852e3ed2aead5d513a20adc4fa55d585760b345af55d3934e0aec5454805900a285415c89f4aba30b2c15b8c16a97352e448f89d0a37346e434691baab9f200c02b55cd8d1a464aae5c1732655571e08e9071ab8e41c2ae4c10b1add36ce82e8db32115571e348868f211141c6839868d20e157163e982070a0a) (q (ReplayFast.packedGroup 6 0x2fdc57a86730a9e04345f084730b0259e446683a324ee2ffc0ce80c72ce54896912834714ed50962a99690a44b1eb41e7837724ce076c3e98e71033e1ed4332834714f2265452086730226153c3689315265629c4467817325e622c453a84172d2e1332738d6b514f614045fb4baf8cbe1a920cfc4fd2b5e2ebcad4868322a6250c27e819f2b5e2ebcad4959f0616085caaa813b2846057a5d7ce71175e1eb4b67819e9ce353ec27e95af284a58743eb8149033e1404086854f262a233493b8e71023a489491c819ca44b13f4ad782070a9e14043eb9315119a49dc086963b2b860cb4b66833f12ca2e744658897119e22c45d7830b0f6a0c0418784cd09025aec9128bcb0cf619dc2d886d505e240fa912c3bd0fae11c40539433244a105c0b581732a915aee27e86832b5e454c5d7812d2ca25aeab1dc1710706213a738c4fd2b5e5874a128501021a2ebc0a4963b0fae4c5446688f70a9e0e7436983b3023a39c482590530d1a1c7482756cf8a2a5422108c211015e024c06f56cd97320b1c5d556cb8c5e198ab64d52b0e6a0e2cb63c9130ec15b0e2b8923b0e66230447056bb973e0b1c5e65661aa1a07dab1dcbd7058e2ea2ae1cbbb058e2e6aad8c35b071605c4a4655af833e56ae3d69596a9f74fec0cf4d69858e2b8a5d7c4fd0f5a067cacb81492b7e567a292c67b1ad1067e27e87ad0d0658ec98995b10f76149493496b103f2077410983cf2c920ddc3eb850129f6153c0869315119e2334413927719ea067c0b88baf039a056406389db065a56bc1788322975f13f4341963b0f5a4c4cad88baf065a56baa7dcae3059226ba5d7c30b09fa1a0cb1d94b30a4a49a40ee87bb06461eb41e786210e461b84a578969801e08ca293c3f71a8d149627e87ad0d0658ec98995c289fb5aac27e8525061625a433a95ab0cea541c5e98527175d330e53c8baf86662ed24b4c67509fa5aac3d687bb17f62ebc33a8bfb0cea53eca4889688a4b19d427e96ab0a4a330cad584fd0cea330cb589576998719d427e96ab0f5a1eec5fd8cc3175d5826579839717f9330e33a84fd19862feaae3c5610f19330e1a683d317a51496b5584fd198619d429295ab928629e2292c30b2d5613f4661867517ea19fcb30896f25961eb43dd86210a4a2ff4ad1c6d50e45149633a84fd0f9a1494abbc33f17a54d562a7810d0b024d540ac4cc38cea568a5d7ca79262651cc5e98335176913f627e929b2d5613f45d796b1198655daacac39d15d1330e0a496ab09fa2ebcb58830b0cfa19e4b6186750f5a1eec28a86210e421b54088866326c6571a5d7c4fd253613f43d68baf07a64d9c7af4baf975e0f4c27e495b847e0132293c0ad047a23244ad44fd89fa5aac2938bd11986250c66bc33f14ed330e29384fd17a2335c0568cc3269a29da8a2c23d064e45141788d328a4f13f4b5595950a4e56acb0489438f5a1eec4a156098c425824b07c32914d5582611e826aab571eb43dd894314dd55de3d687bb1ebe250e31096a28a4f565427e89430a4e55dcb0480ad066a56aab04c527015a5aacb04934d14d558263dd94732b7756fc53d55778a4e02b49a68a6e8a4f5aac33f87bb2aee583c7af94732c12149c27c8bcd05ba2782293c6e9066a0eec23887d70ada1ed433289dd179a082c05092f3026a58c420b88cf119622e446d87fd09b205ac29384812a9314f45e7494389fa5654add96ab06161eec33e8679128602b4b5d8a6f14f60cd4aa48a6aad77085cb5d93da9287250c2d8813d07c60f7c27755bb8fae5aac33c867d0cfe0c2c33287bb2aee583c7af96c308e21444a3994b1257e58241f68491066a27745e7820b0142150471f559589fa330caca95baad8b0cb45d556c3925a0b74b60c9650b6158be0ee80e0ab730f8c1ef84e6ab2b5aac11e94d18c4209aa661c4fd198636b699a8dac99875aac11e84fd061651e446482ab12b62ebeabb8969829256fa4add2b301b1148695980dc89fb1eb4b5593130cea19e433e867f061658bc27e92690426148453b896915e21884b2786d5023a043433190708a435aac934821303b6541c3d693130cf219f433f830b0f6a19943dd87d70a4a29c44a1899514821884b2787290d921b5435c84f114fa4bcca8b84170a411496b5587ad0f76149427895ca8a4b5aaca4887ad079e0ddc934821303b607e433c867d0cfe0c2c2c388cd24ee0cb4a8387b50cca256c5d689d915ca18842d892f32c9e105c35c853d29a22ec227ed6ab29221eb498996652b2a19fcb55962f29221eb498986650ada1f5c27e8be914f62f84adc8bb7025a081c1dd86ef0b0e233c46588b911b6136424085252b2e27a2292c56d0f6a199405092f30ffa105c293816b0a7a2fc227ec7ad2b2e1f5caca867f2d5658bca4887ad262613f42b687b50cca29c4535899514e60eec09a86e90416028427c858725e6233c46584171172236c3fe84d90a4e05ac24085218a7a29d227ec7d72b2a19fcb55962f29221eb498984fd079e499c0ed821306760ddc1038587119a49dc3da8665175a2ebc4ec8ae519864bcc24084170a7a2ec4290852527595246a4896bd847a2322acad6ab2b2a59463d687bb0a1e572e3108728ab2b572c3dd96ab2a921eb49899594ab9719fcb1787052b9558beb178bdd08ea49bc4f2562f88e211dc93789deab975aac3dd95490f5a) (ReplayFast.packedGroup 6 0xb54545893915124ed44a294051485251654792af06ee265c0fe93f7022615546628a8692730c2c4a28017132e0b54545931d125e24e49558a430732197c4df9601150126fe3da87ad07461e2ca1686bb03b64b9a49cca8f127235dc5214939841619cc5428473073e020c08995b4925f5a2415d82d115050d5e27e8c0d07a613f46068347002e309c15d892f2cc60d5c6bb89be86af0d5c27e8c0d068e005c61382bb147a28d43e6830b125e598c49c931d0a024c544658861281a28244c0c9812bf145161cf940d23d6548a613c4fd125e0d5c60683472cc627dc1e984fd1866005c6168c27160e35de1099216984f19cc61084730406020cb3e4c0d981a005a1abc01709fa0d5c606c3471447288c4fb82d11831288e15d82b9142d0d5e49784fd002e1eb433287bb25560d1cb318673276a35dc1ab8b0713ee308461680830732042ca53857308e6485c1e781dd074630341dc8171032a20ac44b87fd08b604b409583ed184e301c919926509dd0d5e1a38017057613f449796630ce6288c05392ab137e1eb433287bb0732485c1e781dd074628240b8826f2bf20c94191823505ce0a949b783569f8f02bc0704cc58e66152c0b993ca93071eb44c09267079e084c1d849818f5a1eec178926703ba0c8a498c28b1f8d24be34184fd002e51bc3d69597068e559227ec0170cea13f4497893113022aa456482d12536269a4c0c931125e13f400b82d305aa2a9c94d899c9263260c498938f130124c6498892f0cea005c1a395e2931f320c1688a329307260494d89810f5a4d8c33a8931125e005c4c795e2930324c449784fd0cea33141a68c829263260c8a2938f0616451400b82d3125e13f44c092cb190a0b3c5ba86790f7624c28a2c92f002e0d1c5a14983a28a51b400b892f05a60b548a284fd1306284a8a2c92f0616451400b84fd059e0b4c94d86790f7632144c08b75259624c619d89311871451600b82d505a624bc27e8b43142628644d981fb073e140c08686cd0aa64bc448c891b116220cc2668199090205c40b98a0514221554a8850c787a626924c7c30b2d96005c088811d0da21b7484692b32bad260e3d6936290cf08040b8963110ce0d5a4bdc02f243d25c68638fc291930aa446444fd89fa47a4497d5ab125d13f649784fd0cf21eecb558931815a038406e81dd228924be33a8017125e24c4af1965712df52445b24931926224bc33a8017068e269c16682d114c65244554492f8cea005c16782d5125e2d0cafb94912bf1253eb00899a926f0cec4fd492f925e24c600b867516c924be00b82d505a60d1cacc9491133913f6b5584fd06164b2c05687bb125e0f741ef857d0a3a1032497c3df07c658bc27744fd8cea005c18584fd259624c449782d512f60cec4a7492f925e0cec4954931931e0b5449c44fd8cea524496584fd13060b4449b44fd85a60b5449842f3a9f2597a0cfd65b2cad006eb3382cf05aa275200bc01705e6250cb5540178616148400d830b09fa0bcc0cf96ab002e1874b3f87ad0a2a162c352892d8882105200dc30b0a420c2c27e82f3033e5aac00b861d0ce61eb433287bb2b52081c280801b0e461b2436a81112b861f342a68583119e232c4588897099e0cfc1f28b9d1796277423993e707da0bcc0cf96ab0c3a103a00dc19f0ce219bc185892d2d81005e30e86710cde49a40ee87bb0f5a0f3cb27801b0646005c934821303b6593c3d683cf0daa53441d8825127a24aea00bc5b1002e09aa00dc6bb0dc216c400d94ae833f0bcc27e819f1a2a250c8a9419f833e29e44b7819f2b5655da4b7c19f14f20bcc27e830b0f5a52cc4f393a924d2076c0ee8213079e25bc1968bb492df1f0c3da87c10f5a1eec19283230bd629e4579810d12de1ed43d687bb0c4259443918be7093a1aec2d886e1023a18dc3c28d6f2d5d2596a1191d685e74894179821b2d3254a2179c4fd2a5256ec4b28bf72b3e5a3417984f129f50bce27e9225061619bc33896bf2b3e5a34aaa8af512e20bccae055558f762f543ed820d0a9e4c5446692772b8258ec9eb82f1178d2596add952909fa259427884ff2cfe5a2ca7dc0dd0c3e105422286a4a4f71ed43d694faa287144495f4965ab7625941a08bd085e7083c3e187c10f7604ec19192ef1bc20bcc08b91432cc12596aff92252a5256ec338866f06161eec1a0955527ae259417385b105e21aecb408bbb0da22f5ca4d854d0e6a4b4c93d94aaad6b2e6416289d8ace7082c2398586abff4894a9495bb09fa0c2cb5a86710cde1ed43dd83412aaa4f5c6f0896515d24f1c2d8967323c657fc0b88bbaad6b0d141a08b4ca9f714fca7d55bbaa52549c9125529a44a067c3d693132a514896b5a92252b755ad6b5a92252b4d256641588bf11a91a062d385ab0d0124b6338866f09fa0c2c496931d058a2562b5dc3a90f1d5ad691295bead07155429c55c3ad0627aa9e5c19927964b4a912c3d3244a56ec91295c32b4d5a5e0ee84eaad03159cb405691a5020372b40c65f1a4d59e61c7837915cd59ce1bb83832ce62eea0a1c3230642050c126567385e24ede1b793b706e158760c28280ab8756fc912c7ad2b2e4892ad7c1ed01c1489627e92252b7e567aad4d6811329567eb538bd4aa932e6c1bc8b9ca9f7197c3c452258f5a4c6c738819f0f5a499c1e781f906ee48945fd89e914f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1e98391a8ad57158c714568b97aa2d0c6445689ad565a2cb4456e58ac60854b71c5170b19179e2f391032272132481b56e1898a43fab6fc59d0b4a198a9d2c47527495b768819129096640daa6ec1fd073e020ca5f53a78c62198a431c7b50f521a8a428c7b50f52181c35146138c0a1844938435da3be43ba15cc60f0c0649c2137c2b906f609bc3ec866b06ba0a840e481cf29b90d76428927f10c621ac1ae81c5274d181e303861324e15b6e35981068a33086c28c96d98fce1aaab6bc61d2dab1f943545623807e1a342da82652c4553d63eb820129e9403626284b320195b4e0c7819320595afe1ef96beada32b6c5bd838b16dd5b3e2a78541163d2cde2a78541166d5b362dc931e80a7008c02956c98b7a4c7a948c2bd2521071e2a081c6ad0306ccb4054658fa65192accc2032b31320e3e88c82ac5b1cfcb1656c18fce5b3ab42c73f2d0958563809614abbb17b4aee51f5828247d2854c74721513a1e2b98e86ad7f17942d856b78fa6160a898d1310e1a1c3c89e56af886a4f42b55d689097a12fc81e567f89e61404539562f9252407c25f84a520f951be96a844aa70751bc5ab5307a38a12cc845528facfe4a3c9834f458b9a08ba2f3c5e7207a130c81745e7898e1314884424b8bce092a79dc7d727061a5a790cf4504ba3cea789cf2104ba3c4ab02cb4d16b20cd45a4546fac0a2d3a589cb1328dd240648093a696cf2dd45b3833517212406480962eaad701a4ab55699895212ec8e15079898212e425390789f27130c2558f92ad1f0d2c19c8baa9e63179c12644e589ca14f2344c25f0d113cb6b478f2d1e6212c479c568fad1e13242598f92ad1f3dfc25a8f78ad1b1a2c7ac568ba26a132481a5689a2124404260902ead0300b44a7567fa60e12d426490feaceb1f5ca7a566785523312935c45f24d5598e8fb8166acc3129425e8f92a51b23f4012928ca12700fc01e9092aaab1b14aaa4c35870e30d2a37d46f164142ae01f803d2155474e85a829121f142ee14691d32175597e6d68a6e99bf080466f546f98aa0e1c5e854159b5a505453d4b0d961a0d34a37565ba0f212c482d565782e6151467a56519fb61c2c7ef562f8fb21a5a947d28f206544c6898870b22694c9e9938582a71b1f5c9c65261841a1f6c2c3926127412c4eb178b1306f62bc2b19c42508d11a4e3ec869312024e9ab17c39306fa2f0ab10c08d2c415876991961d25cd58ae37384d4ac3f1cd40b88b44ac171ccc0b9854b0a592d16b478762961b2c341998a52962f2d141bf8397162d2d165a2837d18c557fe3d6936680f707940f6807b23ed57de39a95e2abd71cd41c2820d2bc71b3427f854d29554db69b692d2abaf158422955c3873a2862addc04104754eb62a993acab6b42bc2d854af87ee13baa39d4af28e556be1c18385164d56a62ac93bca8cb1f54a32559b8d221a3c8e85599840a07ec4d94c3f865e30fa629c73318a5563e1068586a9ab23dc3ae54afa9aa0b74a57542da85a0072ab3c6d10e2152162889484aacb0b1c4d855558202127aa94d529142e0d1c4ce5529867e0d044d454fb8652301aa6ad4fb1875438e871834129a91d3e46d874f0e21548e1648afcaa03582c355547393f651cc5004937aa02559c1a68936aa03285c4d48333140553ee1648c00a9f31f3471f49c187220e3c4e054b183b61642a57c2c5180951ce16389eca5db085435551d9a8e6476464482c5186147668ec92eca8e751cc51c54a7a94e563c4ce82c7132d27f637389fca94f2aa44d382c5151551ce8ec8a16809b0fec02653a9a4ce07741924f85a7523e126e5cddd1b9551be52483351489337e0b88cdea8cb1f24643546186e60bf2a17c55128c950b63e187c101f2587aa06c4dd081d4f9e2f284009f3745cc7c5c68d22e13e267c486910d1a3e2a7c4cf890d1e3e6a9e8c0af08d14f2e58a8c5707062c8a641c7d30faa320a626ca97066a2aa242ccc4d10b14ea60a8906ca727006417e536fa58e09aa2d7cde10b5d4bc6adc96b696330de41c7839116314ade0ee95aea4e70804ada52438b7a52b2912cc8724862c8258ac38f06f22c5290bc38f07222c22606c7c30f6a1f043d68c0ca3af1aec95b514580da01ac0fb50c78062025a1abc3572d55331631c8280984f103c20a85110801259603b81f6876b1444a584357802e25943d683572626251440287bb28e6309c16882d3076a28e2613c01712ca1eb41ab9313128a20143dd94732bd6005c4b287ad06ae4c4c4a288050f7651cc644832f2c6530362f5825095030804b3a4a098a2249ca4dfc6e72d9125961ab867306161eec4df93c70c3e25941198511006e58aa4dfc6710cea0c2c30f826b1337094400582329307044c527498183b651824a7c0f702310d5e1ab89458616148249cc019023524ae813870b205121960ee959a89fb1cd41c492ce86af13f400b830b06ae24bc49c82bb057a26a449589a7263a21944a293b51349251695589910732197c4df894e90cb24e41ab801705760af44d3830b12564c744d484fd125e26ac4a2899110ca431a4a2c9ab0f9219cc4cf8573077a1eb433291ed285e266c1bb89830e6a09bc4cc86e92a0121961ab801712720aec4d487c9057a269c185892b263a13f449788651302266a432c551281a4514432829710664e4a49cc4fd06ae005c4978a8d132e) (q (ReplayFast.packedGroup 6 0x5d4425c8ef9088610d46b18ea9129e223c451847b0192344aba8c445088210dc08d85730ada12e46ab8e9d129e223c451847b0192341aba5c7e70b15336e68184c119b55d266ca84c11dc5364625c84c71b215d1e31985b0ae8b032423d4da3882e368ab20c88507dd56d6014894f111a0f9aa35c4bd099212c42d586331d2e39cc74d95331b05108e2b9856f00d218b421152078ae615bc2b8856d195a0fdc64c4cbb8c5232ec903864a9e1b15cc2b68cbb08f23bf6451888e9c2315cc2b8856d1922361433987e50d4134ee2b9856d087211e474d88a1110632ea242c5d707de1c243fa848482eb0fa42e68e111a7615cc2b68e671dfa3c34450817508f13c364418cbb1e1310f47254efd9a7634dc2e38e610ae615b4733868b08f222a447488a311de37c414b8dbb0b3238946774e119a7638442e38e609c2334ec708811a9de312b42638e532a6635f276ec88507de3912708c5a11cb638442e68e669c2315cc2b6868b095a11e472988a10fea0fbc72284c7097235f4a998e569a77046c7088d3b0b9a3b7401584c30b423be46ca8e8f097a228477187f507de3a0425895331d9d3b762e685b307ce21ec4518e8f09863be2747c5730ada3a3a69dce11023616842d985730ada34ec01484bd09620f9c43c887b0fea220c45183ef129e11e434585cd1dae3a2c7548eed0a62137424c4d3b823612c408d8e111dba111c69d4eab910e1fd44488879083a000c1f34d3b8236384476e853f1d560fbc25e84c91a753aae2d985730ade15b444387f5114a224443c847907ce1a2c001841d1b4534ee2d085730ada34ec23c868b1dae367477695331d1534ee2d085b30ae615bc45088a3110621ec1f38003083a3aac69d843d1d2e54cc7394edd8b4215cc2b685cd1ac61a2c23c88a10fea0fbc26484bd096239b24a7c5730ade253a708c11b0b8e3842755c43d1b0539b66a68d1f1a7a54cc6a94e0b819a382a708cd0d1c22130c77a4e118b6612c476985a11b7a4bd42648d989b7b15cc2b785311d4623f443c8883197610747818065088e357269dc4bd09863b8c7658d3b1d35368e77c8d63087a3aa268cc0cb1be105d63478df0823734642b9856d02ea046c6d181511156202c70880cd04c200026b3c06b00e2481265dc5730ade18a420d417582ea11ea1f7c5730ae20fba4a7c0650839046e65d8f0d1b7a39b408d8eab129e22842b9856d08f61114ba58d66997736f47368cbb1e12046c75585730ade15c4314841b111e2214ba34e8f8d1611e265dcdbd1cda046c755894f114215cc2b684790d2238424a7c5730ade220c20d841d0c52019478684451acd046e6de8e6d086a5d1477e8dbd1cda00d41ee85730ae215b465d842d0856109408d8c9123f6253c77884a31dba1244653c3dd07d256d24a7cf0d1b7a39b42b985710ada1024784868b080611e468c8e8f11421fd4a9c411b9e1a3bf46de8e6d006a59042048f090d16145c9fb8573023651ac9b18c6b156a1f9c1a68ca68237253c08d80f30a7248843d487b50d422cbc2a98ca8ac83162cb938e290b1a1ea44a7964099773bf46de8e6d006a32ecba48ef12e4e38a44a784a31db95d2665d85730ade15c4ba4974f8a12323aba4d7451e1a36f473684091e121a2c65d856f0ae21424ba48cae99775d147868efd1b7a39b42b9856f0ae215b46568c9908525d3c2048f090d161a9465d574f806a3bc42518edd01ee3a2497a574d8fd6162aba5c0cb1c215d263f592daae8f101468c8e8f007e0fc2ba2cdbd086e39b26decd192e8a3c246de82651c215d16019928b04a634646dec033004a15cc2b681752e8a015c01e8dbd08f6228c43d8ed91e1209a494557458ae615b4ba1c807114a11ea0bac0cd1c21019e90c806704ee05d43f957418fc60f3ab9fc62908415cf601080569937176401e8c9aae77171cb9cd42302c95abe20296aeae6f19a42a7847129e95cd6289805cae6758c4a2884daae6315441cb9240ae5f1f5c2c2572d8daa1b5c292572b87861bdc3e257298cea5b5ab93c21b0b19180e30786030b615c963d6846ca3b7476c12854c38dfa13b2a46c3672985502e0b8948d28155c8e36086bd0f895c8637c87c50d8213bab8fc8a510f95c7635b86b50f895c6e2e886e0ae331d041ba57178e66151c3ae5715872a0f2ab89c61b0d415c461b881030e961d1424c54a98f9a15343698735295215fa9bcc0a726f1208e41184d8ae1f1bcc37885b0ab471f949a386f12b455c3633484750d2d5c2e10480a10fb219a423a9300ae131bd4b83c3f7254e5c160f6846cae07186c726522b9bbe48ac6e657018fd61aa2b7ec6092df95bfe39f873b0f66143c69186d72c720ff493856f98fae5be2b7ec61524e15bee1fb94e48f4b1f4423b96f9119e234448388fb0e221e9434c56f9841611dc2c356f78f0e06eab7ac6d51a45017637a84ec80b70afc1cb8d1080030174000805aa3cb1f9c28a858a96bf13b4978808f23c92d765ae8b5f13a20b145bb56f3a26a44e425b9108ade318cc219532d8bd21f12983c6d12de12d765ae82dd058e27125aecb5d0592272a8e2c4ab098647120bdc117022a0f149a181f702f64ffa6d9d307265a36cab78c6d3172d5bbe5bc89d305ba2e4ab76c20907951e9e2b983bd0cda1e9c15156eb8276057a36dc5c90db6198ab74c6b909315b9e51c82d117f5) (ReplayFast.packedGroup 6 0x22342b8856f1a7a2cc608d8a270fce1b346584a27a52a15c42b78c710f421e6c2c5950925da4d9c29f8a2716622ae41cb8d4324ee20cc436891b210a0d243b182dd170618fc9e78cae9a8715bc2b893671572074c0e593ac9a7b1214446811b0ae615bc69b83f71a7a1b4c64f4d3d890a223469dc7e10ac2162a69bd2950ae615bc69b81dd03be086c276805d0f7611b46338c9d069a2ac269bd6d90d561eac3d687e109da5c1420e4cf9897a3982446c48502ea15b42b785731932481c2b88cad07c639e444691fb07d61032446d4c3254e1eec37c84670c97109c2d84485823615bc2b8856d111a12143258cac927324e472984c91b1524e62588cf891df119c23487bb0e1307b42774485890a000c08d893911de1c24695c46708d21ed40f3853c91df24e42428d2b08ce121449c8d2b19de156c4774d2b8006046c20384031cc234342df84c31b7a3bd2477c939111a05d408d85710ada23bc68fc6d3197123be1f188ee9a27156c6774cf9896a35f2679c55b197133be23384690f6a51f229bc5350a6e1ed4a494cd583124f8a49cc88d023615c42b685731922143c3688ca291df124429248ab9aca325a446c5150a12046c2b78571111a1b44658488d8a12121408d87471aca15cc2b8888c8e8f1f843a3441d8ae615bc20e47478aae52c4b1647438e861d1c2d848a18ce64812242c8a1084a15c44558573090a15b464893f718ca23bc64a851711c923be2b8856d0ae6145464848e5869a2aba455c8e5114210942b9856d0a12143c65148a1890a2284284856f0ada22ac65e88e58da2046a45ec0af08d922ae242850f114315c42b7856d195a4fdc638811b114232c42b7856d0ae232b43668cb32a16229e1a68ab8914315bc2b685710a2a32b2242c11b0ade15c42b68485114232b42b08cb30d9a145465848a18ae615c42b68555084a3242446cc950d9a325a384c403080e39842588ed2890b121408d856f0ada1424325c50f0da232f2283c33b24663122242c11b0ae615b42aa855b084a11ee3698ca488f3003449c44238bbe1be42d8441d993a1b3464f40038846121408d8003083a11e469b8f090d163c3223cc4230236000c20e868b0b6e15cc2b68479114622a447788e919de11ec2cc864d052e37c223dce251be1108e23d84030845121623d84230806046c001841d1cb6046c001841d0eaa1a2c2db81750ae615b423c88a3115223bc474864b098e16646be85fb0066094c117447b8236000c20e868b0ae615b4a7185071c89108e08d8003083a1a2c2b9856d08463c34242847b0e12141e1f78507110d1c2672284351ce5121634585730ada11e445087f507de12e473e447b8b6e3b8c2428e808847046c001841d08462234384847b095a12e4765488d9cae129c72947098846000c3458f0d0e1210d474d470980061a2c786811b094e10d474b4507914a11e223dcee3094e3b3a211c11b0006107434585b70ae615b4211870908f2229c45188a9117a23bc47485f70c021664129864b0eae3e4438485710ada141c0a484c10972396c6be8a4d1c61108e211811b0006107472b868b1e1a3a6c6c884351dc5108e08d8003083a395c1ef868b0ae615c42b6803501ee340c78684791a763a6c4558d53102a23940648dd90c7a01e400e83ff07f60a0450d929b1921107634585b71d1e3c34451887b254623f40148cd519f2130c47e843d1a0d000e08d85b719e6000c73384bd1dda130c26484b11df2367476b842309ba3a2c1f787f5083a21e475483e70052368a211c0f70ae215b424d85310aaa156c2268cb92d02146c3668cb68007000c2238cf31a26223472d843f1c96046c2b9856f084618942d5841b1de23b74447442399e6344c001888d0236111c72d84ad1ca6131c6be80f7087e392c0ba85730ada382c6e48423111e221445183ef08f611e472280bd0d063bc426e86630d82126cb42949f290d223621f8447111a046a68cc02f012d22362db84c3099212c474e8d951d9e10741f78e812a6616ac7058d071bb623f44468422883b15cc2b78eaa8007344c679811b0b6e15cc2b78d1908964ec468f8d2b07de221c3fa889110f20f9c0018029083a350a68fc11b0b6e12c469e84f10ae615b41f684dd1a3e1a0c23c88a310f60f9c47e802919a9347e08d85b7096234f426481751aae56d468f8e6d01ee16ac24d855b0cc5355e08d84c902ea51ac6c1866301ee156c24d4d3d9a9a56d474b4d2b9a7a56d47394d199a2633cc08d843b1a56396c2568e53098e35f407b8d370ae615c42b68d1908f622843fa83ef1c8a1374a99849b0b4e109450d8c91043e036c02284009a5716dc2618d5700520f9c43d88a32ea1344e679811b1ac6344c21d8d2a9a2716dc68984bd276334dc725894f111e228c9d88cee9ac7111c695cd2b097a12e472d4d2b9cae130c7714d139cae354cada8e9a99e7358c6898445086e33cc6a98e9b129e223c45193b11a0533ce67988a10fea220c695894f2a7134ae2b8974519f133ce695888f110a54e49d8840307de33caa9cc57119aa54e42018d3caea3355c9d88d069a5734ac9d8894f19f134ae2b9856d19aa11ec0668d2aae8b54e42018e72a76315cc2b697449c1715cc2b785710ada34cc2cd93b108d6323c2848c989a27358c77685730ada344c2018e8b07de221c4528e0b08f5358e08d85730ada))) (q (ReplayFast.packedGroup 6 0x4d041b88c4518be0e141748e168c97046c20e856d0ae2121455d80030ade32b46c2820f092e13941bb85070dc21adc2b68571083a046c2b78f0b1959141e00185710ada173c2e485c30c96384465a85071dae12cc73344e5841e15bc2b68571195a05fc6c280030ad61ae424e92e50dc24d0407d859f0b92170c7088cb509ca1d2c1ba94ef01725a5224bc17f0dae3c142af95812855121608d841d1b0a15b42b88003092e121465c44978ae210742b6811b0006361424b8b330ade32b435e838518be1b1e3a58f0a8d7b1d342b8841d0ada046c0018d850222125c599856f195a192c37086b71e15192e00185710ada173c2e485c31c2232d42838e671b3a38f4ac081b51dae12ac77c45078d1e1a2c70344e58ae215b462f8c4505f20ba4713868b1c55125e2b8856d0d921e840e981cb0f3612142188cb8890b15c42b6898d0ade32b42b5873f2e5a5cac1968c44883b046c2b78571083a162c6b28a270ac232ca218c39d07e110762b785710a2a359465843e1872e0fc208dc11b03be07b420e83e1086215bc2b68cbd08cb1bd428792a687c315b42b780030236107423283f7090a077c1f08511166254b4a8e43e1800615bc2b68ac107c21c14b598d46890b173c2e1840b0a220d1c560447b8b92170c35044658236077c218c5090d55107620e842528cd107608d81ed0f761194276850f0f76046c0f6846509de000c35c81e71e3a1b642e785c3081d046e08d83f72c650fc62a994892759046e08d856f0ada1424288850f07e232f420dcac12aaa141a1f8c5090a22143c1fb8ac1197a351c1f0c33b1891046e001811b28d20f8435c83e387ee2cc21f0c7bb07ee58e21eec3e10c9505d61f085c92e8d046e8f787b50236079421284e508d1046e3dd92a68007121420e80032c86046c001841d090a05d43d587a92b720f742c681db03ba14ec29c90af092236421eec41d0aaa000a161c7ad0f565c1a08dc003083a15cc2b8811b05861f9c6b28c94858712140019643083908de30d86a88237000c20e8485023615cc2b882370d9a0b0c2c586ab0aae077c8f78c968587046c3668003083a15cc2b887e1115508de001841d090a1eb4b214003883a1214001811b0ae215b41f883dd19f235f420d843107ee12741f19205046e1b4465b423787ee15c42b68673196a35f42358c230c422e14aee82c32d1219cc31085710ada32d46118b8505861b4c65c9685023a4d0462282371b4d0f8e2b8856d07e210c41fb83f908360f8c0ba811b0ad607cc232847b25d21af436886d31b0a4a7c65c447b82ea121420e83f108360f8c057847b02360f7466d80cd2d1110c61f8811b090a10741ee8d7d0ae215b423384690f7607b49538d131a3d106e08d8485083a0f746be83f11a56046c242841d07ba35f41f885370a7e24e408281750ae215b41ef83f707f21d0c4468dd1166633cc2b8856d039633549028c5f0f76149436395b087bb10c408d8175090a10741f884250836000c5c18cff080a119c23480b3016e0fc41ee841d02ea149424b83eb003933fe77384c11b312e0e21283dd006a03dc5c18cef07f600743a1949e970703dc01a855d024113a61fb94850f76119a23dc5710ada28a41fb8491170510c608d8485083a0fc421280030ae215b429b8443086213a42538ed308f633fa274c3f1090a000c2b8856d1dce340c23dc4052d5e03245988a28886335342538d5288370fc420e83f90cf6109423343f1883a12140ba811b0ae615c42b68c911a8610c468683f11a6e42bc6c581e5088614ea1f8cd431a1a10142b9856d02ea000c242841d0ae232444c48431023615bc3a184e9092216c4312841b1cfa340c1f88e9a8837107408d84b9083611ec683441b8ae615b40ba8003090a10742b88c911312350c218811b09721d0c27484910b62189468684050ade357474e8e8107e300fc1f888871122106a6aec41d023611ee2b685730ab611ea686c5730ada000c242841d1a8610c408d8ee71a1a3a8c25c8ef5088611046ae855b1e0603240108ca51e1a191c91544e98a7a079427484051dce129c7694d8383060072218cd430ae615b44c4857119221074242800302ea046c6c18ee70826129c1ff83fd08623b4a6c1c1751a8610e42b9856d131215c4648841d090a360c2488d8b1b2310ac2d84d8b8ae215b42b98c91215e4cdc304860d10ca2acc6518b7d143e140c0288d029b0705d420e8d43080a15cc2b689890ae2324424284e70856108a218c493092214c42d88431003a00d46c897489a871074242811b1a8635f66be84bd0972129c72d85311ca535f672b84b109863b2c2988ee29a8715cc2b6811b08f615c42b68573192210746a18989090a103420a85e102ea124469e85b09ac72df43108ca29a8715cc2b6811b02ea121420e8415081a17842b88c9113121d0c29a853d03ca13ac37a8ca30d9a350c6524cf999f23b9a6abc33b194534de2b9856d13121cfc3a18ca50c1234da6a1c55b083934f6215855b0cb2112269bc6cd19452e0e292846708da10bc0f694c30b6122360f384610a79107624285730ade15c42b6888d083a32b464c9207166313a427381ed0f7611b220ec4850ade15c45c1841d166232ca20ecb83111a121408d8d37195e0fdc20e4cafadb21bd4b4b4b83890a34ea446c4850ade15c44468d3d170634ec6594b83890a) (q (ReplayFast.packedGroup 6 0x15cc0e5811b0ade000c01885712e9d072e0018031023615cc2b8855527ee142428a851718ca239464a40038062000c21881cb0aaa06fe24285cf0b1a162c0ed87e72a9e06fa0e5c0030862173c018811b0f4215cc2b781d303961e6c2b88c8f09ca4a5463386c90ac2158c64f8b2b0ab20f8435596d915621eac36c86b9257d10c601892950236000c36487a10ae615bc0e981cb0f3615c42188c8f18ce13942b58c9f0ac62cac1cb83e1284a2ac431bc105027a4c122b5c5610061156610d8ab1042a0f8459544e58ae6046c2b78031252a319cb93858b15621f9c1a68c9c8863000c51380310ab2121494a811b00061e842b981d303961e6c2b8843109ca31942b58b288ab31564714456b992e1b241f08aaf0a321b72272c0030d6a1ae435b803109d60794b414431806210c4242c7e10aae162a218c00300621b64137c7e72c8506fe29c87a90b15016e2ab92208063046c00185730ae215b464884e504de06fc2038431156604f401884eb0d6a1bd4a2e40318ae215b42b9811b1922000c272826f07fa06fc20289890ade326435c85b1006234f436c40318ae215b42b9811b1922000c272803104de0ff40df8407080a2cb42188ab30ade32644c487430ad6074c3cd862124ea28245be8c6903c248a431b862f0cf234f4224844d183a329429f807d00b510c62b9856d090a18841a18b7c837f15c42b68573023632440df850f0dea00c459680030d921e840e981cb0f3622ac35c96f5257e32942188ab2915715cc2b6811b0ae232440df86f504de0ff40188b2d09ca262400186c90f4215ac0e981cb0f3616c44558ab3021a04746668d99131a329494f89150c5e32843458d9c931b0fc41cf8bdc915715cc2b6811b0ae232440df850f0dea15bc64c8031257e124c4558415006a0482455c1bf0ae215b42b9811b1922143c0b241bf8ae215b42b9811b192213940018ca3115607940df86de890b15cc2b685711922121462094d3246506fe35d86b90d6a13ac28881bf156522ae2b9856d023613942b78c99131215c4648826f07fa1d0c00188ab0a7224762ad86dc915715cc2b6811b09ca15bc64c89890ae2324413783fd0e86000c35c85b115a6000c27286b90db215b42b9811b0ade156c64c46bd8ab6527a29bc1871b0509be2b6811b0ae615c4648800304de1ae435a8d47076a139c6208ab30a1e355a137c56d023615cc27285711922000c1378537027a017436f45378ada15cc2b88c911cd23104559848586760ccc2428ca318d21bd43f4872884df15c42b6857304de3242242c33b066e358a0dfc33b24663102018c11b0ae615bc2b68c990aba000c08d85730ade15b464c8571192213940df89890062121485485b10dfa0fac1fe853725e22d7c21686bd089d14de242826f8a1e1b7a018d0a9090a10e4018808f2d0a47ec36c850f194d06fe29b8003023615cc2b7856d193213944c48571192215ac22981bf18ba1d2c1e08485215216c437e86bd0dc21dd43e292cb253906fe2b8856d0ae6046c64880030ade326424284e5131242a42d886fd0c7e05fc3d0856b0d7a06fca8a81e10426287c63488ab194a1dd439f865f0f8a32845ee92cb04de3072455c0030d921e840e5879b06fe1d7c698891d019621d41e546bd890a55fa29bd519000513962e880028837523c3b0411b9156046c16188ab09ca106c35e811b0f5a1ea400186c90f42074c0e5879b0ae215b44c69497084a3c2c3bb92050a6e2ccc36c8cb903be07b4ac087e902c631cc1f08aba95731f943ef86d8931b22ac4c64a278b861052455c41b0236000c38d94970eee1b72384c7090a3913966b2841b8236106c3f787e111561c1435e80030db22634284851709c9263600185c30b9e105249cd2332aaa48ba283c21d0799106e08d88ab0ade15b42b88cad0f5a1eac1fb94850836141a455c11b115615bc2b8856d195a1f9c65848ab9156046c3d680030ade15b465e871b2e1122ae08d85090585229e10f858c8d7b046c45387ef0fce1af400186bb0f5615bc2b888ab18e232c449c833527ae310a49cc5710ade139465848ab8236000c35c87ad0f561c22453c6bd00061ae408d87ad0f5615bc2b8856d195a1c261fb85068d7b000c35c811b0f5a1ea421285368c9750041e5453788ce223490245078e1211b224bc42507ee33ba217c425292910761fc8cee823710742178561023610bc2c8821b092d13962b78571114e31c224bd3f70ade15c46b28c71067e2ae220ec00327e21072242c6b70d7238da231c18919aa1274283442f883a1c1400186dd0ade15b42b8811b195a000c2ad856f0ada15c4656873f084a58dc35c8536883b046c00186c90f4215bc2b581d303961e6c2b8856d083a32b44c68d85092e2ccc089846306ee509465c873f2e5a1b5436b878509ca58dcac0842f199a1212272c73f2e5a1b5436b8785244258dc0f4842f090b49443e24463883a15c408d856d092e2ccc0898485157636142b78cad000615ac2728cd11af25604325934108c603d410b91d5145233ac0648d308c9715bc2b68571195a31148f38e1705d2317c0c485078e960dc2231c6f7268204ec35d83530312335492b846303ed13961c7934918e5125e20e811b0ae215b4001856f195a36142428abb041e125c65c817f09ca192c35e86e10a0e0e449a58c728d7b15c42b686bb0d6e) (ReplayFast.packedGroup 6 0x15626ebc111022629426d1cda314c537263ee872897bf279c5ef8bf49b8f2dfc2398b8e9b7b26f41628b049b6b156c9104da78032047a6d1c9a705ae2aa2481c99314b60b7453141418282240a6cec7290fba1b826ccc6b9093d365e3dd87ad0e51365636a86d70b6136460ef82b29b1f363c34895cc9b1f464434791a69b1711dc4164d85a3b20d1ca534d599ab20cb41948aa8980f0cb46034d83adde360c16d82d9142d360e51c82d719112d0eb4596e7168655c26bed15d1afa410425e90529afb12fc26091649af30e7462d4d6ba3be3e6a6b1c4ff09e62e226aec7e31ad5356654b833f1875355e83084b920b5354e6a99081097a42326a9c4bf0992473269ad4270e4d26264c494a692071bd427544958fca046a1fec30b2d950b0631a8d34857f240c1fe82c1057e28521fec9f505ae305a1efc3df07fa050427584950b6135463ef86a89a9b1ae40ba4d4393960cd44e34d378f561eec3544d3584b209fc03982b49a6311cc55a4d2ba4ca48ca694c7ed26ad347e33993e69a27447425e90fc9a1b02b415a4d0b827a1bd428984ea9a1308042a285849a0f18d46994d03841659ea67fc65f0fbe4d3a492c3771f86249485d4cf9802e1a8a679cdf31db133c6298955499d74b346bd4cdb87ee22f2668d13f1fbe0a4485e4ccd9eea031c87d4cbd84325baa65cc5d91c8532de01e8cb384b6555a455c0211155183e307970e996308f415a4cad89061e7c1f04ca18a36059264fc21b22e9327637b93c6992f0e743678766992b05c41c5819a9927152ca5f4c8f8fd24d2262fc59f0b561b8262ecc5d13aa0b745bd4c5d85b20b6c50c43ad963256bc587427584ea538c2e7427598ba363c1d6807d04ea3bac6478e3518be388466c83131ddd317e13a8eeb075a01f462e8c5f191f0f040f081e9077e0ea4b7b83aa98bf31746c783071c69317613a8e751dd50eb613a8eeb2a8a354213ac3c10786317477782752a8e388213ac27518ba546477742759aa200a462f8dd718ba3bbc2de827503160eb471a818d284e363a1d6c29101de0f041df83ad0e9a33b46ff88ed053a584a13ac29101de550c40692191a5209d262fcc5f060238d262fc3c5078255bc62e8eef0c7e0f94a9d8c5f191e1e142284c5f98ba3bbc1e283c12ade54ec62f8d8f09663b2435c81e103d206ec648c7852e35323e1e083bf0759317e62e8eef0f7207a4685853b1dc254b42558ec898bb12c426484c31d92363c770954d01ee38841848e8d1c693126439889d08ea19a405093ef014211d44398871103a23ec069970d00fa18fc2274c458af250d2621c11d0bcd240616e847512010d6613683589883483c08f812102b64d4a611c0af10520fdc432840d08724f420e4c859159d035e2e4823281a303440e480d6983b0eec0958820970b160c26788af915e23325c1c0a127492d7e050937f1a7d14be2c2944d0a5d2cce1cc939e96631fb41e7481b8e82206a594c7e3043a2b4e1d183d0958316742d386e095770e6c9444ab18fd24d2a4b2c27d00e62592557c6f70e5128c6164866b14571f5cb7c84772489289e3eb96f908ee48b2299c53309312886aaa8d46926b404c38590169267182c30b85b091cb112cb78845288331064b2f47c18b7a16e42df91d08f430d2caf24797959e0d2464446eb8dee0c8a36cc0c7010d173e36c8e651bde173c14b828b19e234d22e7cdef0db21f0c3d887970dd61a9c2e746eb9bde1b6437587a101de07cc1e183c517320c641998e1b14d2333c03e93da8b9f37bc36c86eb0f4207cc1e185cf058e54ec5da93db066629e23d0c7c3078a0efcaa887a12a4a4fca375c0ef07820f0c1e283bf173a2eac2e7831904fe09f470d85ab0dd51e861e183c52d4e0cd4b5a47978f861ec41e283bf0d4e454a36ccdef07820f141df86d91b56371c2e782872a911b6671783c103c207a41df8e7507560ea4aa296f68b9f03bc14e8dc688330f1ca0a4205840a08244d243f5ada63e8c0c88fcc81bf037c68440e987ea112206fc0df07b2008c2e780e9020e122c75b87c103ea1ebc0f185770af6380c35480e10d2209940668a21126624d402b8a311006202c3f9888111d6106476c8e250db23a7a06fce031a12037c75b8a271ab2032c2e787971102202c130973c8f2f1e5c72e85c711fa16fc77f8ea12532239206fc1f51d6e289c0f180df1ab2032c3cb8e5d0f423b940f887af0f7a094c134832524ce34242e794ad0b7e3bfc38e90e2944f289caa28efa944f3adc70187971cba342406685cf0b8e490c12992808f431e5c72e87a1097e365a3d0c7971cba3afc2528ed08f2f3adc3e081f50f5e15d42bc81e30f2e10e421b8d591df610247728e0301be1a9c065868f145613cc51947979d3e1e5c77d84051d063adc22b87c10f5e15d42bc857b1c061a9c34787a119251e5e22284051d063adc22b81f50aea15e40f1857b1ab2037c2048d091dca03243cb4a1b80c61fca4c6c5c728452626196947291cb365c2598ed09157031cb1147a1994210242798ee48f3751d447e4797943e13cc50d46d99cba10dc77d45cf8af215ec01e803f1b6915ae22b89de81d303ac0748e2329ee3b422acc7cd2ce113963f686a2890b154410094aa8863151c48b43e18a9251fa0e9c7970f2a120c26c852d118222da0e5c3c50cfa1f1208dd31d0d5100c6100939c8007)))) (q (q (ReplayFast.packedGroup 6 0x15342a08bf2aa1b23448fe94beaa13508c2e3888aa4b313fc98a45e38dee327439485e3049a05948f092589e070f042ba87e10e824cb248dc6d30aa61d8248cc91b10d2246445c8f02a9fb1bbcb3654ef8cae19742d854dd8cb21984a0d4a6194c213fc2808a6494c329842818b90a3cf534c07a91e7193a047a9f0c67327c1535639f95e0a99b2034aa1528982e64a22a61c7e726c552fe10580d2a443488421948898aaa4fda095c12b025a2222a58c5c30dc1529e2e08662a94b59fc53b84f717c937960248de4a93f152ca6e53ab8fae4eaa1b8c1890e96544424e8370a92f146cb81549380f218f4140548f841e4bf40dc45eb846a17ac2f196daa91302dc00e547f8416578aa3ec7850d72586c973452f82e60804297536b88ee082c9b5547588ea57b2a35c03f019a55a423754698d1a1a2c87748f3aab60fca456c8ad11e5519ea88843d19a95136399854311b6232c78548eb811a036a444c8891d35180634880cd0002202c47585ff8c0216542ff41538046054a996c5e5265912561cd92d28023004424a4def802237ba6cac0111b2950d600894a48c1f00443074933802224ca3a1c0110e85108e00884228a6f004429b411b8022046a428c01110a105e600881788c0f0044303542f80225bf2a16c0112dfd0ae600882b8a8570044ad1541b80225c3a0bdc01102f55056008972c8c27004430954138022598aa00c01128594ffe008962080f7004403d452580221492709c0111c254fce008950ca7e300449ff525d80224972965c01125954d1e0089346a63b004498e529f80224a7a938c01124e147e600891f8a3ef00448fb51fb802247ea00ec011003916c600885b0a7df086cb7153e3ac9a57f28ccc7e523314f46369854d0ec14f1629c88e4a7631ed4354538984024e229aac50126a90dfe3e7837e8ecf0e5c3b350af840242ba8bbc4b922ed3b763358edc9cfb086473e4c9b84b6326a4adc2dd2e1502d605a895aa75b143cb8450a78302429a360c7db2b1d14ce3608532993f145c64f53a58e7e5a72102c20d040932be2858cae9b0f1bc4b7a40038006361a6fdc0031bf5393e0018e4e99fb000c67e4ebb80063aea75ac0031d69387e0018e1e9ba7000c6e94d4980063522760c0031d813a560018e949d5f000c7574ec580063b1273bc0031ced3ace0018eb2a68700449a1539d8716587a994c20126514e263e6942ea6ab07ec9aa537f8a965a4a586c3c716194da60fd93ac8b5f1bec2d7535383f659f29a4c7cd29f94cf61cf95f2a6631304b4c530586f256ba980c65f2bad013605b804ca50f4dec94352eda1ea43c425590e8a59b02bc90250bb8fae42ea953c21b0b214a763f0941aa513152ca6052578a923b3a719c0031c654946a668584a49b00a4aa15245827a5cd2916c4ff2c8d481eb8c83a8a3df11cc9cb51af8aa24e5a480c20912010dfe1bf96eca333186c96d518d8e7e1e323b3c54b1d951d7e3e586470ebd1d963b387950ec9429e1778374900316fc012831910023a6a80fc37106da18ec2cd4e9780221f9430d90a692531c5438d87c48713407c49483891d2d180e00887450e92180a8bcc7e5046d45de25e84a7233145d625c84b70946467265fc5490aa6153c65f43f587ea4cf28afc6732da945767f4916f031e411a5aec20103fe07f450942bf857e2d726d1c15102aa3d4a481c9031b4542ee1058477271114d6a5d85349de31bbc77850af8a9e58ea840c7e50c3a1c8a836c7b50f19416e1629378a0a71bdc3f385152b953e6e28a950e9a4b0edc0b98d249e1b1bdc1924f0b8f9a160a784c2191e0b1f8c5694e9d804a3a72781c4831dff13640e693749df71f4c2bf4ef9a2be12c48bb49bf8f661e322b8c571137d3bbe7f98eef20013bd6100854f262a233493b963a9de3120cb364eef8962402a776c7e326253bae3f19596944f082c5134ee784164da2772c0ad19613b8e1c593309dc3535446649018cd2240276ec7d9058e1a6276bc3a3191d3b4eaac96ec9da31bdc3924ecf83fe05cc0cc4ecb8e661f3c3b04d1185a2020c6884ec98dee0c8275bc17d06d93aae376847724c53aa63f483ce9d47175c6794e9f8c9a48d447e4e9da826016274dc5db2b753a5e84184b3237d3a3e3918e8b8f661e2a1c4c4f12c5d075e1c481d69d07082c23b8f3a8ec714fc3b14e2f8a9638ba732c1711cc93a062a882010f9a13cc91d944d0b0539f66f8835f079939ce2b38450959b080c0288acc9cdb1f4405084750cd20b6c2fa93009ccf0bf46f84e658e6a0e2c7254df1843204ec6f883229cc30434b2b4e5d8a2a34e272dc21324d1168e334938c8023168c00882329caf1fcc40180589ca71f94b894e4b82261b4ca124e45a2f246042559160890f1fcc098848709b1390e0f281dd037938f68de919f0962472a71bc67308cd1e4e05c87929c6b55140e04e318dee0c8c0ee92689c5f1ccc91d87c90d9a22fcb634e2b841e53ba714cae905ae26ba6facdf50375389e2aa97269c4b1dec3b787c49c475c7c23e4e21a31a46cc264906c9c370cbc5d94e17840215149944e11a0ea12cc8d74e0b8aa208049e245d3867e174a703c62f0c621f12701d1452d3d376636985011bb1240e48182db05b226726ffc4771371067e0cf924c9be728ec16b8c8a9be31eac9334defa59616c431a82b29bb7043456f4dd98a9a) (q (ReplayFast.packedGroup 6 0x1bc5be81a9008e326a756d41b16553a863ba8d008b2b1f8c36e4239807a009402b88031016480c44082390b2a23f274ccd010b613a4615b861f2c0d39262dc8e48908300f42ec8265004a16e442085fb057655a2742c7df0db939ee3858ff08303166c03785a5030209f2737cc19057a3222726ce4d0e4e1724a0d4181803a09440c082ef203d396615b8b31297139560bc81f6963f03d400e44d785965a4226ac8cf119622e445f84d509ae1e740e6852c84eb2c7cb6784f30906394459287e50a36394c13a843b29de34148de4e5189e6212ca28962a883705cc399841a9c5b0444089899098730cbc61c4c4d93ba276419a89e890b314dc29c41c990b231340e44e2ba25e1d5489a4e2599660bea70ec7430a75180e1e086030f89386622b922a9c2f061400e4e0782a2098494646d980421b626e4c58d0b160774a9047258da613fc2a691ca8c2b077c9f44609878604ec0fb41878032061c918853c86df3bdc1b745e38dee146c3ee8dc90e4a182430a86211b2a2cac33c85e28847108c9784e038c3a4204b2786f30de253bca924e01a5fe18d4226458f8fc215842c74dfd8d9a154c3b24ded808e010c0fb4de988e22692087c025021d11be2378de922f911be133840322d243e4a1391890b6e11bca3588e300421fd47f78dc10872115c8b64de984ce055c387860121f1379613388129b9f06840fb4dc39b86373c83e84c320ad373e25584ad20c1370eb2d90869b7f19cc902846b2d2936c605c92089b5301dc0fb4da58dee1c8a6c9c735071612126c6c21302fa0e840dc4d7f8dea143c39440d981b237926b9c0d9265924a606c89289adb03647014d6381b2381a6a7c0d91c5534be06c8e2498830364620465381b2194a4b2c0d912c9072e06c81ca9a5b0364b904d2181b236c20bdc0d902f5346e06c91449a0b0364b914d0181b25c72679c0d923b533a606c972a99cb03647424cdd81b23942395c0d90e5532ce06c94309937036492e4c9981b253ca156c0d905592df606c9236922b036448a4b2b81b24a7a55ec0d92451286e06c920e8f8b03643e241f781b207da4c5caa709e62a8a3fbc599083d1ef623b8b7c8f5f1c7436e46b381923f22311c1731c2d15e62d086228aeb166c244c59f25650f6e2d386de87b318a46e742238d765c6a0fac5c903d507c6406924c83c7031c4eb410785f603ae0078fc481d3188409140df8016527206dcd631721036606d80df07b23a8408385c701b233946fe83db01d237a435d81e31ae60c3401180eb0aea37b4696878523ae1c7470086b303e21ef41928da905f2088c01e8cb306be200c50d8dc283c7171c019943723cd03a606c83d901b6037c18183011ae612246f640d98f5e078c93383d9020e07d40f887bd2a12057c2ba80d90af20c8c8f4871d0fee364c66e8d2101d2055c063832913311fde0f887bd06460f6418187f719d2031c0a8888b93320ca44ce4579820e171c2bc86b384d208b22bccabd07b115d6a8c83d881d333740f181f102be1ebc93381f50aea15e469080d9018e54a45098a0f133a1c7427d80e887b31ef40f883d9046a0c9408385c70f5e078c091942302be499c245c62123d10f6608385c70246508c1348dbf062235b2083c1070d660f643de87af0e4607c411a83251116078c93392fb23d10f661ec8303061a1744083825d046a262c3828abd0916538c70e8cf319d12af62e887bd03e20c9435d89b992d20bea4c5c0db01be4ac436f86bb1c311fdea8c8d2e8f6f171c13492988d5b1784200457b8126581a2bbc32d187107ae31a87830cc5043e064879a81d334140a88d9281cb18342d840db83d6036c25784a301ca03a420481f103c6364c0b3811c81d3036c25783d881cb036c25584a3095e039472c83d9021e14fc2e1871d0dbe16ac074845281b71edc35687af0a7e03943c7810f1d42036c72a84c5096e36347668d010aee5464a9c4577820e5b6c1ebcc9b1db1036e0878ea103d6036c6c6857b023a07c40f1816681b7043c0f58abd1d42262c6808eb101b6353c21c8e9908ae100c73d40db83ea15d40f1857700fa063c06480db137615044dc40e583d62af40878ea107ae1fdc72a8445086e353c74c8eb108ae39ec20280e50806262a3fbc10f1d420f5c26294271b190f5e08784af284e0f5a2bdc40907b1043e356853f0f6e1ebc2bc85770af61e2408796f1086e006424d87f71dbe12ac73747f7895a5472356c1eb0aea15dc65f86ad0a82151c59f46ad8aee15d465f8b390a9a2cd2087c1eb0fee1ab40878abd957a152459546ad9d5a12b43564b2b8aea15dc2bd8b2b0a9e3262087c457021e12b425184ab1d223bcc2018e6e8d5b3a6475f86ac821f043c25c84c30d5a3afc7668e7b08063952087cedf021e3a4255ec5750aee15ec596854116551fde3fb8eb11d7e3b1c356c4c70d591fde2568ec6844f167c11941eb8a7e07ac0f19509037654643fb8227157923ce01d8e568fef54242bc857707ae3634b748da50d5b551c3fb43d787b2128c2558d7f1b25089e29f81eb03c654240dd85790aee551c26384af098a3b7c73794f70932043c21c84451c5a1ab474884091d5a3b1c7878d1b044e0f5c01f81070c52115c2da848b11e5551e1ec8da5098635fe2048d7eaa733afc29f84091caa130c76f952d8f06114aa8ec4c31ca9543e32f8e5297e7) (ReplayFast.packedGroup 6 0xf1431a82a9162939ee4d98a112b92283a737ca010676269a72cc6d30da228f416a8cca9b7f0d9403b825892e30f143be86590cc234142d849459c5a0b546eb49378ee21df43e2493584ca3922497c39f155923a676f81571cdd1c3647491870e1a45ea474c70b0e1e45fa454d41b0e450a4e0ad815d03ed02e605c8f91256a08b409185cd052521061e683cf03be5082344ce4725650b46207841509ba147205cc0b911d2544c454861f0c42141c1e683cf03ba1eacaf8429381720a4c42082d10d120a5c8c2862f22c523a605c88a90b8e187c310835711d23a4415a81df03da508c0af891f88de0d1c5a148e9915214862e38520915302e413548419ee60a5c78b46899fda18bc7f342959cf63fa2149c29505263c8c8098fbf1fee18be34482bd108116b64a28d0c85a33ee414b90a280db01b404b42cb8cfa18ba05cc0b904eb09a409141818fbe184c3c540b985a209d405c81810b5a25c4115822d001a00cc2cf82831b1a0b2c48f45ada77e0b4613a818125a216b449b80b90b5a25c413a92d1030208f415482d1291e21fca9291e885a302e42d6823d04ea4b440c0942728460b2c49a82d08b5b23a42e6827525a202e40c088a91cea08cc1448293001a535c2d6948f125d23a605c8275048208f411f8e590b9a23a46f785ab26fa4b44a718e75038210ec6df8ef29cf7032c0638f689cb323a431782b31e1e159c73a81c091d3079c0ef8e75037109d60c082751cb209d405c818111d234a4957829b05e65d041e683cf0036077c3d687e9073e0acc0cf8f0f1f16515c73d4f8b873e3e4414b80831ee6458c8c2826105c61c2c4e8933d139d3c3e2e68d5e9def167412748e984ea060448f86a5277e09d605c94e304ea25c4474949301721132666c7df0d460c2c1ab931d0daa593a474c181047a23a45989513079e1fa45b248e9817209d44b882a9047a060447486a505a321fc16882971ee6031c8718a239942146c69a42d1a9c60b44a1385d119421b7c35c8fea85a339ec16848e991d24d3ca9287df0dba24d61498295061e405a474c87f1dee509c49a82d196860a1e28d872684eb08d407785cd0466002c007827516625d041e683cf2d96357c33193a72dbe076c0ee81df0f5616ac1b982b305fa4b1a13ac5cd0466003473a94e3017209d4a6b828705a122a60c080b91cea1734119800d29ae0a1c11a80ef1e2e3e940a8892f19420d5c5118e7b0dbe3a8436e42d191d20a247f68f171fce3e947c588a8850f0a1c149830d1f4109d67878ccd0cea08f412085cd0466002c73a94e30172060432f9729081e1aa477990e323d20fb43f5846b2df64ecc168843b0dba48941058f8b010609d458e4f8b9e2e03347f44f0f999a1734119800f001639d4a7180b9052619d411e82410cbe5ca420a86a90fd647a41e48ef30a2211ac9d986dd0876126c6e19225201a5b3c7fa4ccd9e1e0904317823d1cea173405c8181046a03bc43f861519420acc6f78b4321c6357c7508e7b0da23332787c23d1cea060477bc87f0792328487182d52c5124d614a8293126939ee73d8fec962b3ab433140b9a56a060405c92b3162a4b441659606962b4acc2cf859b0b4216740178181046a03bc04b82cb002600640368805079e0f343d587a903ba518496349378d4a581a43fcd5908de0b4c16a960c88df24dc1699644817300bc0c08c351c82025c968823f047a0904aa28253046a03bc35294e3162a3bcc235937b017210f45be92f71ab221fc2374b15a9c65514352802f030230d4720809725a208fc11e8241046a03bc1e48ef308d64dec05c843d16fa4bdc6ac8b15126d3bce20a840f184e4d1428791e89dbf3cac0aa8f6c926f267416a8aa88393072416a89369cdf05448254c9b846a03bc659831d1ac616c2474d0c321823d0c8629025019a22a62dc8e0683033b7c0c045ad9e86054481241819de616b40c080dc8b5b3e44aee840e8303538caa285ad005e3bcc207804b030243448ef86a50a0e094c05e8e6f08aa4f4c64d847d2c4a0a2c4548347218a23a42ff4e6f881e012c2f68415184e4d14b12850f068e0cfc7374ef38b5a037495a85072a8a02b49a68253047a11bc43f86a51ab121fe3478f8a88df1a948b98f73230a477c0e487050c0217fc0a888e920a221fc2378ed922c5326e8b98f73230a458c8ef8c9a8b5b16b476fc5c704d25a426c7c7dd0f1530d618592b28b5b538c2d64b159f12054483845ad81ba00bc4c085ad1d9a1a9414a8287081e012c0c0850721a2434c34883c9162a15ec5914b15873e0e1c64592d918ad16b606e94e3081e10542f685ad27464a1c28783568b5b49bc94d946d13024adc056934d1d9a02f495a802f00de0aa420a840f00961a9411a80ef04a608f476f828325aa528c31d8449268a138c26e850f0f8a16b42b492eb0eee2c5419d8c351de6363c0e44ef38f824a3261ac6a51f12072258acb1505a630d45854b15962a30ea76fc23d005e01bc207804b003a1054a8c91e90a1e4d1408e971108d6495421e8dc307923602766d54501b9388e2de8e2311f93b1e0f381df03793afe3d987a90e453ac628d870296fb01bc5be94868c5f1eec3d6830b06ae18bcb658d950e4510ce037863d25aa519c2194c9b9c463b62171c5b9018e0994348931f251a220443d885b0ff20b8c1a685fe8d13210416a868896fb))) (q (ReplayFast.packedGroup 6 0x6e75182cd1a2a007c6ec835709ca19f4929819f01723e4477b801b045608b4367800b0b3a174412782e2859b3a8c6ec80b91b7e0b3c1ab84e501723a8c6df82cd059f1fa47188da524d223241af82130eda0ec2166cea30cfa494c6ec801f0172067c77b864500360bcc67f82cd059e3c444d34cff85e6006c67f8f11a7da08b4367810b0ba257626dfcea30cfa494c6ec801f1e221fa49a78dbe8c8b0e843224ef787461916115822d001a19126dfcef71b7e33fa788c35709ca2d9277bc2cd059e280419b89a691931fa493488c919d139fe73f840e9d47381c6ec86a49cff105428793e69cb31f746744e07803e4f5433e80dc9beb08ac116800b1ded19f600f92b489bf19f426f4dd99bb2007c330822c9bb33c3c69481069b7f36fc16a832d16d136fe19689c699ff264c16a8a62820f02e41d9801f020e19741164c458cea0f143f2941b0f89041ea3693d4803f041c33a9403020e1a94083801f0172197c1d54c39898a370a61acdc309924c2200fc107003e4a14120937d03ce19d41e28c350fbe5c649a78cb3268d30d60838c350d4915de2bb8aa6986b30d4083801f26fa4a1402180b101720ecc9f88614986b041c00f9285047a09049be81e70cea0f142e6863106ea08cc0078e250fca47a2318c6310e8a16c237ecc450dfa16c24c5cc39190921fe82e870b20c11dfe2d582828d5f082c2ac462f9316140427b8c728b2b081c6ec401f820e34a40838cff003d0d9e2a38c7a803f041c35280b9020e0d9c2ca85cd1cea36fca7183b32a8a08cc107800b001e007c0dd843b08d602e41d9820f0dba0a6c0a48253184e169c2ea82411bea3cb4357901c86cf19d41e295250fca173431a941b0f8a0d9c1d54595820e5ca4a4c826a855315042a68c808393081c4ce41078552041c0e485952922396c135823f0c5e0d5c159861516c918be1ab82b301624fc45b245958552041c0e480b928f209ac120823f2b22165415987b50616593c96584df0d763c022cac5950c2a21fa2cac0b127e221fa0e4c0ad274630d49f54107855202e4083949104d609040e4926903b6077c159830b2c9e4b2c26f92bb076107260e480b906ae0acc0f381df24ce1ea43f183b106ea2d9430a846f806623620e4d5ab2745041ea7182a903920f1405c83a907661d04a3c826b0482137c9d182b303ce02c41ba92551a32041cac887dd1c4a03d430a8fad08dd041e95d810689bf0d5c33c8d952c9d0d963a485b085eb0bd41ba874b09310aa61b282a91cb602e41d092ab0b2a1dfc96a821329220724129925309bd16562e88cd31cfe08ca26fd4e309be2d940a4815f026e0bdc72c8fbf052e46ac7cf87c1018e4a3226fd4e32bf602e2171cfb905c60a5c75191d085c73fe480a862f1e490aa613582a906ca538ca4883c5017249bc17185d104660034a4684df1252105226fcb650b2a4c4a171c36524de25eca7181c905363c4414b8fa91c0e34544a284df1e6e417c17190729c0f0a5ca718365292207245b293130fc639648d58f9f211a1f040638e069e230d94937897b29c607241298fc90e0a34544a2811d1f6a3ec47d98f111f4e16ec34694429f933ea41b2926f12f6524405c8b6526261f8c1d88e5906be3efe7f283031f693ea61b282a7078a00cc7564f8b8fc60ec2756c11d04323392751d0b1235618bc7cf4e91a3761c2c8db4e73818e000261dcfb11e223ea47518fa689bf3ec414b908886cb072405c94e306ca137c1d292d50efe39ca26fc0b9075609ac13c83651f16137c11e823f27e23284ac8436584d6137c05c83a904f60ecc1e28241047a0aa41b282291d5a56421b2c2a9054e08fc11e81c909be3e2c05c83a906ce0d9413c835f12f60ecca7183c504663a448fb801d0b42174461d87272b2130ee0ae81031f9230ec5a185130fba56143c44c3b865e0d0461d4fa18a62564a7c5c4df04d608f443f44df817202b47f58f8b0752137c9ed8217005e3a427c5c3a527d61dfe7c592b289bf137c01780dc89bf3faca7181c9046617441858d0d047a08fc05c83a904f2007408e84df0e4e47a226fc30b0b4202e41d4836506be3efc9c7836706ca09e41af83c51f421dfc2ad87c509be12627d0c7891f421f7428e4feb815a02e4a2283b29f9302e4228877f0f8a34147e44c9999324b927d6cf2d02a23eb414b905f20f612c48464fad9f4e3ed42588fac9fcf1dfc3e24fc989be535424c4fc19e6e42248318ea320bd3efe95b81029f7342c414b8fc09f4347ec08184dd09261124a7295928597083c0dd41c98392173405c954501ba08cc0068fa11f721df41658d919b22499a7dcc0b90b9a08cc0068fa1292239d4b6582b303be18549348b649f433c3c1d182589b6736cc81382891f6136ce495870b05123ed2169c4c9098e467a0f5c4bf098212ec8d241c9aa8a037405c8e750b9a0f14165826b048208f4a718233001a003c0e482b303ce077c0f581bb0f0e198c1d593a70b560bec1b741eb87520ecc3be8e252e31072616580b91cea173478781eb162a09643c3897116860e94a8884150392145c6d982d306825b3a6d9cdb30e164c2237fc6ff0df616c2748c3c504f20d948fb81f6931f14dc29d44e389c64d12169c98f05a63a427c5c59f1a653c8e048801c85830b041584ef38c6a16c261dc9fb05aa30ea76fc78707653a4616a8a12962b) (q (ReplayFast.packedGroup 6 0x24aa0f5cfc903d6355a7e4d19f2342131c82c492b897a24aa700c5ab1c013f0e81a831122693f063f59364987305c4a604b6fa8ca1f346464b6da3f20c8a54ac4af187246722bbc577067e0ca454a4b6781fa07da462cddf287a48f20c2c019030a23125b1c7e50e452b5e7e08b6d15ae2d9c9c48b6f16c60cd45b94d79a60a35e261ad309186a4cbc6e14fc196325b427dfc7cd1dc216127dcc34116b1144e1948b4882cf04f428981669f6756fcad38a7a9f5b18743ef86a90d4a19c4a15465b8fbe08d4077865a8dfb1bf43e24efd9dfa56545eb4fa98fbe1e3a7d3c345067a2f527c5c6110b613c467888a6e9e7f3404a2e4f2d8f6a1e3a788ca7d072e290277ec391071e2bda77bcef71ee2096c8504ef784ce097479f4be997d22fdc27a8be497d313fc2798be89d5b481c1d94ea3ad1e2f541988bb69d2f081c2ac4df7aa2212741fe45eb81de17aa668cdf70dae3a5a5f6c54717d9135e66884d69d2342d4877909121d635b48764e898e9636ca3d3c0a70f4d39be84b911f217244546b6910c9c4b1f349b84e078fca34dc00885c90e45380e61380ab01c137669ff886485db15442ac40ed81da0bb26dfc343067a0d145554db3a5ca14f26d2cd950f152b5e56f8ad7066a2b6a59cc54116710126024813d080136462ce93509adb18b403484572a5e3b526a9c4571b9a3bf423e4cff94b60d045324b6d96da2dec19a8b96924b249400d91d31f85334e2ef870299a30374aa293ce8cb7091432d4c3b80363f6c14c913a980f0e341cc839b164d196e32a865b24e20b3a5b2d0b71f9e0a448834a7f8b7216d488349ed803633424cdc4090895265e10189ba8d63346c358496f8c6648124a2c6ff0645247e37f93d690ff187c09146a38c3e4a0a08dc0772191006e00d81230036188408d436f8aaa4f321abc3c5056a0ac432980b129190a2630a82b482370d5c08d86a310fe006c2e3826928460ad430a896f05110a5e204844c8513006c2e3942302360d5c13482b50c2a1a8c43f891e82371a8c43f96070236345414b926903ba006c134836e82371a8c43f960702364c4c3d5801b04d24f1c144887f065e4f8a08dc6a310fe046a237c46f068e301a237c46f151924c60f081ef02bd21fe43f812300350f7e74483df23e91d162e084e486cb0dd43a28364925707ac84348c9865e291243fc87f01b91d263a28749126521fe00d88058c324aca3b9c7bf03de13b2351c61f003519f6385919489cb358c331446f865e29fa1fec74b2bbd0dbe1968f0d05110c763ef86a282370a5c1a393e281731fa46bf408d8cc2196437f401f811a139200dc01f0d4a4efc00f80b9003619743f6811b0d52169c1ab8e0310fe1aec71840b9803e197c05c83ab00361734119800d29ae002ca71801f04d609f4207836f0bda478ca7742bb88524812145c31d1c4909f63d493b0844f09f413f800d044d0a26b2582ba803f007c05c828b07421dcc1448cbd1be20af6a1185a106a50a2600d801f0cfa0a2c3b982bd29c6396c14442bd9cb64f8c73a8cbd068e0a5a145c01b0cfa007c05c83fd0fc60e8c989828b052e0d1c9f18e31061603ae0759572852f574c16a82bd132d0a2e00f83fd0516006c33e94b91256538c3f1931308de094c135955d100a0a5a237c8c908dd24ae00f83fd0fc602e43c186610cb222a400f83fd0fc619f49898b6488df574c085965287fb02e41d8801f0ee611bc1fe8e3106161c26178971a88df32f42378df087fb19f43b983fd29c60a2633e801b27c60a2c05c844d08a6524c95882890e1224aa1fec01f05160ff42e68e751e1e198c9d38cbd12621fa4674493180364f8c6698db3119224ae1a395d28ee7538c3b94297823a3f0414b8c3a8577280415d8c0491930b5415e95a490ff09ac2e6899a8ee7103c00d867d0ee652e2384c6910d1a3a4233ec28b01b90a26144893120250a26144829721a50a2e00f867d00362324a5c80b905160e84a8c830b03623af410992670f5609ac1218245077e00bc04791f9258e4994adb8d6d197a0d5c1e9870908290a2e00f867d2a320a2c185c7e91b490a2e00f867d0036232405c8d1925660c2caa280711d7a1124035802f243e54641e983bf27c627b43f1824f26263ab44a28701125621fc28e828b1aa527b6464801b003e19f4a5c8d1900d601c4959830b240a3af4135824307a609142078415080248cc26e81870ad123260488093003e087433e80b9256e0384acb87ab0fc60c8c1d882ef27e519f675e867c900b201473782bb180a0cec545480585aa0af44cb833b13d91dceaae826a8cfb006c207955d0c8b09ac95a457b9a021b7c2ce870281b74c8406d401f8036201400f80dc863b0c7413544dfaaf20bea00fc01b2ba209ac26f802f003e201405c857b011a3af41d4840f0e82557402584e5a14e007226fc01b017215ec1d9424f8ee63f9a083d6370931007e00d880501ba15d400dc1071a52007c26f8107003e1f8c00d8d90803f041c127801b003e37c468a8cbd06ae03d415980332685007e083824f003e1fa471882231b49007e00d801f06ae4e8caf741079c0e1a94703824f0172041c33a83c505c719543ef865b0ee20b3e37f87c4859b0eac178836e849f006c00f822d04561674185800b049e0ac200dcea301720b3468a821906ae006c73e8cbd0276532c933817b1f15) (ReplayFast.packedGroup 6 0x5aa443f813f0d4a197432b86ff0c7e21fc1358a5b09e204fca9392f11d463b6c7a292fd0c2a003491194d707660a3456b52f792325c5a56bd52704fa34dc1b993c715ad4bc6975887f04d64d72975c87f0d494aeea93813ea53f01ac149528594260d0451a52718fa64c5c913c7d30e2134b609e8d2ca3f301cc1494fb99f722d328fbcbd117ee0cd45d951d7805600947954f0da4e21e2a623cc47065231da625c0730039262e4c583290682312a14ac2950196033478b4ec99f9a43bc0648f488dff1bfc9e34da9a3ee4bba6abc0731b512c5e007956094b3114c58b844c925f475c8fc461d812a023c8fb460382b60dbe68d9486827f29641b7813f0c05183e30792851491183e1c9892e8c07145420a436f827e09ac94f413f8c3e29641b7929f07a61a7432b860f0c3a174c1e18ec91e1a04fc30149939aae264a1b7c6a314b24f3c3f586a70cde489c1b7800d25154a7e94f8cfe8c0f181c925529f87a6296652c826b277e2964352529794820ccc5725259a4b2265292ed25d14ed3b863e68ee11e154a161ca8a54a4bb2f441998bb2a4b356244ee523795e226bc2398aea94b3186c52c46038fca180c69050238036408a91ac20b1e153c86535832f14f529667908a5904d633fa52ccf210fda09ac69b93a914b148a67d180c92061408e81d902305223e8a790c61f14b62964b0a851c9e2748a45aa49c19382570c4d94ef7932a27a419d89d8961b2c345858a4906762c92146cf131dee0a34790508fa46a0f9a790cf2104ce096c847523193ba27a41a68994a45311cc5a74acba4522b2c5535229868e0cfc64252258e820ea2565c3411595487e0fe89a4a2ff082c1008990953324143884a59953229623fdc5bd0ff64a8a549c3291525434668284989aaf43441a48d56a1a326741a589a88ba743442e94b17884a15a251dcb1714753a8e75196049b4745fc6d1520f8fd64d3a905c0831f994826a138164a40f0864a0951fb886e10328ead487003247528fccb59065e2d228f3c1df26e50126024840c9a87350c4e951db84ce30ea8ebc34506562eda6d1cda32069474e5aa8b57169e5cdc56a51d194ee53fc53c51bb88da02dc9e151b78d1617fa8cfccdd0b613ef637f83249327264c4e9834d13953c4e789826704b63ef2381c7c51ae61c0a8cec6ff0641461e00d910721d20a647e7517f82ae0554794516d8ba24a0202ed16d00b939b602882031cd945ce32387cb293d2dae00d971494b73e44091841494b3296c532832f14b1296e1a38b6a8de71bcc8b945d38ba6296a327c6b9296101768f8864f00b945f600d838d26051d7e1cd8d4b0f3e1d7a8bdc66b2719343e0418d0ea19343241a1834514f545ce37894eea2df45bc1a1832b14d545be52b832d1691434e07c82fca14f434c853414185f649540a05163843a1fa41e84a9986860d1454c4ca58a4a119a59ccb9108ee274a597ccbf0a9a2ce251dd16318b20e2c646492b925607aa51bc5ab165d289651d8a25146e11d46524a2588e211dc512516d8a1e39a28b4d16909ea13dc555516998ee140c5514d1f8a1e01722d1c4710b451a8668f86a0a2b712f4253915aa2c72c5c59251538cfe4f9a80ec1730a550f761fc83dc9b87079480e4d3188d64d12663c99f08ee34c22d6c4d70b5a454a654c68b20752d9e8389030947728ec6638473195103e607c8b66986b4f5491182b6952b30d46e184c7152945163f387e10db92abe3f38aae94b729641948a5a8e471efc3d887228ba70d0c2e951158b92358c3b48662a21b286c08f50eda05e12ac8194a9986562a625b5c343065a2daa869c343067a29ba84bd599212d43461a1833d06562a42851c5c921454326ab68b58a1871b7489a50c18fba1c8a85cc7832e8115e62bc945ca16f174439350b58dc21a063408d00a16314c424d5063a0c600ac0148fa29b7f02346df50a7ab7a295a6dfc0171a5d33fe6df8cff067e0d1c5bc4de98dae2caa4cfc9a71bd2267a851cc5f0cc5425e085937ea0bf0f0c37b8d629c032c6ca198afc86d31f7445442cf87860b3a17fd16f200a0634837428586d20a1417f47a18b4a167c70047978f2e298c82f8b768f2f1e843cb47218f661ea4390508993b211dc5d94fa1889a3e84229436f86de114a2bcc5a70af141f625591be9b8f5bcc6e39101098644ba6e3c4bd0972440a597c5a10cc505d60ba844a939b2cbc4de847316751ef64e68dc7139a51d43de507b8a4a11b2831cfcf004e40ba82fc34d1725417637396c2a0b307ec08685532739415e24e928ea09757742f69286862743cc89a83132069409e42e920b2aa540760ee81b896fb38e45be46038fca180a2f1c3c30bc514be2a2852e8c03154cb4d426584ca180248dc39d123524662a38918a02f1f349e84d2583fe34920bdc20f02f53bf61c69678980f301c77e42d389820b4a475c0a911d533e600d8cf8a02750bca164d4b8036352a6ddc01b1b75403600d933885cb006c17242e180360b8216fc01b05bd3fde10092969feb1f4c92c4ff188ea4e5205ac13901693fbe1af85a10b3e4e4c14145eb846a17aa769c1fd1da50fc60fd83f08f3700943cd4d258ade3492725c39d1c950b5616a930a80cf08940334feb8fa24e12688c3931a2133ae1488cea992f1f2464b4fe7870a52a27e4c38b2815005e00d80169aaf0d3c50b492b896e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cbc56a53cf8c26218a9e6c20503922a9a9b7c7cd0b0d033e0ea80cea23b43f49b7911ca787006cacf4cb1802e32c4b0353b19cea4a3a9ced39d13d14ea632c86fca747005cb0383c50f894e7600d948b17f54e56b0385e6a727386c5fb4cb387ee3292564ccb32bb611dc56441c9841607229c4c4c3095644b29c2d6e507654df67a580c91f9d4dce4ed89e513ba27acaf589e8a6e34cbc1cd8ae095b30cec4ca438187320e0456c4d899b1229229b7c4bf20614d463668a249937326c37f534f87ee036a984cf8d2016031c89241cb9b2a506c0e54faf8f921d726c8c8cb24fe416a09fcd912a9e04fa7aac0c71f553c7e7d78f1f1ea9326e64d891ea273047ca9893089f4f44a425891389ba31ab42064cbf9ba23e9a597ccbf165d4d363f385150e514d1e21d813f0ad1457620795dd026d3aae3108726925713c449547938f264572142c07705090bd624e82f498b7316ca4d40b7816e516a744c3a128512dae3e78b6a9abb0e8c6ae42ab8c720aaa703c7d71d551d3e3e4874e85171eac145457b8f5615ea1efc5a107bd15be2b7944c9b4b381c352441b8a96106a0ebc01b03ad2cfe3ee8da4966b062474442f581fe0bd249ac02512692cbe5978b3492d3082c5c24313a77e538c189446f8036581c2358bde862711bc17e83130b9a5d041e68969146e198c9d381db0c6614ec24c8b3e92d31734ba083cd079e28dc33193a703b607743d5863309d614ec4b4849e86270bf423785cd284624ac99e8312a34b54c459f43fb8cfe0fec15d4841a34a1684974446f85fa11042e6934d268e21041e783cd0f560774192942308de19ea9a6c26908294d1e2e694230cf64cf600d8fb29f2f2f5ca828bfc87f70fec7cb4bdf97be2f76b2e89e508ea2f726ffc08313fd2cb600d8ba913d60b245fe49cda0da5b2a4dac9cd165a11dc4e689b516592cde59b854f0a8237fa99cd6df146e37ba997c39d07322d6a6c2c38316950bf69df82fd255e538c17e85091b094cb631994b69b0b36142b093c120da1f842ab856503c24344990c11d1529361673a8f0f1b0a51e48f442fd9cea0bf2587c3991dfa0e045874c5b871a0e041cd8c5aa62f18cca53530b87ee103a17fc01b15c60b2457942fda6160efc98b9741079e0f343d587a903b607740ef8a372dbe173411992b31e1e37bc331800b001e0dcc31982fd13364dba0c8c19105fd4c5e28e930b0b9a08cc00797410cf60f349688a370ad23c3cb6581df1cd60acc17e923308dd4c2e33d801b2b7e2d0a78fc0cd01963c7a984c0f109dd453e968811c88df11bc8a782c92bf1456e879915b21f54c1631a961d280d4b6600b82b12c0d46364f28bf505ba2f420aac15502ae3cba8bfc20722fd03f617d82f901fa4b622abc7e10aae4632155c2ab2d29157e2af849e8dc70d4c371813b1a9d4bfe11e96148287169c37d81429f270b245024d859b0a19ea751c7ab1d45311e2798c469003096c4004f7d9f263df297dc34b067227ea672c03319c94bc612283248cf719ec81e830d21f519ee18783112059164623384690f5a16420f9c1f30f8648121fcc3f90cf6119a975c2dd2a453cc623595dd1e614aee2929204a2bb119c2348043181906460c8915c9be731746f98b949eab3d540648fd8a44744a481b84b5227146f683f91cb096a46f28d2ce9302fe46928cdc54d17093e5e8ba846c857700748ba82ba8d7f17a435f4cb39966285278cc1df0d55271e19789c69997332c23a8caa9d935d0c000459183be16424d0c0cd01963c62318c4f513410a5614a8ec8864f18c419382f106e932ce8cd8a128177011405d4193878632cca629204832306440c98faa9f1f3e5c2588f8ea4271e7c79d42afa6860aba799cf33206d473e5cb8b910aa22b7a802d50d0afd3ebe88f9005018e3e1a799cf33018e3eba8e2d0ff221212b48814d319a62103a8e1d6dd095e5b823cdc0070f35470644b8d3e9e6311a423380b71e6146969748e930b4e38728d1c4dd0939468626e93449af335840108b19a9d6550a0dcc1e703be06e21b0c4a321fd0c9e0f28361064d0eb61d68b191af1466e238847714192b2623a8c68933f267c55984751591465e33588dea2ef117c207517581665222869c04308d941b63d6906c937f1eac4df49b588e226d20d2c1ad034a07da6d3c00d1b4d423e66e9318a0fb52d437186c38d8653b21b5c1f706d6434a7dcc47518dd37468e28fb8967f374459f4fb9a33612b48d44fa7a39e468c25891c09df33be48c14f939f263de42568f7e9ba345d47d384c31ba13e9e8ba907d234138f63d58fa6967f38f48bb91a5094a470a1b3c367190d2cd659f854716693e9e3d987bb0df93c86225845f11c92cb64e689bb08ea2cb2751c7b30f761efc37e4dd1895a465a56bd4bb1ba1091e1238ad6986b3e9c7dc4ad7827605ec9774931a7e24bba450d5e7183114f6847864c851b3c841968347176d04fe3a1853c826f0a34135813714b6146c09f428d8c3604de43f813704d64fb209bc137051a04fc10792fd1142159c0dd48a1827e0a3430e92ee826f4bac73a8136827301d49f84137827e0a34977820f026e4bf430e81ba826f4bac73a92eb257621fc09f828d25de04e409b8931041e4bf430a921309ae157421d849b1142309c6c88ad6975f30fc6464ad784d630d4947428d851a21fc5d7428d827e) (q (ReplayFast.packedGroup 6 0x2bac33f8ae3013e19cc57987d1002e19943dd820b290a2bb427c8d031462233c46588d124c617c445c927f23fa243c06a8235007a008402c93c710062b943fa83f327b9121e27f80170416136c950802101421f4c3328d0325e6232c032927f112e116c1f6803f090e29041a6805115d20224406920306762b5400b866515ca3a6ca48890f15c5121e68188cf1172019401087bb12a625441da8aed0dce0224243880c89b7028433287bb102e47f444b88d108b6340cae283ed09f229041da8aec825704ac28087050afa07c44718af283e3135c339923682571404103857d0ada005c332895319862bcc26b86730cea14a44d78aeb15c62bdc6c280a1077a1f3491a94f9200a398c97988cb007e0084028927f15aa243c96e84db025618b436487fd0222019c0f88b849987140438288e38bfa19bc4d748bd86862b52337c66f15ea1fcea8386a1867e2ba2337c7ad069a565c57445fd840e1f5c00b866512a6254423b96f9271a232c46888d724fe225c8fe88fb0d3216d4337812f15c619fc5758e6325e634fca23804f00ca356c9fa8088825f16d423b82070ada0ef404f890f255a52fc06a803d0bb218ac01080630bfa238c90187f300ce531c09788208cdf23448fe801700a2498c9508ae30cfe2baa294caf10a02081c00b84d70ce619bc33a8671135e48dc5758ae30142135457a8d9509b62b5402880d523fa234493d858089b71eec84044d589ae26bc3e98d031cc6232c028927f15aa4de430f944083e71eb43dd85092a0104ce5788133084a2bbc0f9801315e61f5c23b89af042e22f466d8a4107da2bb410384fb0b06120c26a424d9d56296a0f9c42515de10d421c843703e6100c20488bd135e11dc5798e531aa24b6c57a8af70fda1ccc603947e83e707cc10b89af08ee2bcc7298af509fe093480741f39482140480791c903e622f44d7824d819644ba0f9c4051f2a471c064868b198504ce57892cd240a119c4d780b308ee2bcc1fb801315da0fac201809709e63772009caf109ae48dc3398d4f148238e4009853f0a823614577865f279e10ba009c51b15ea144457686e715e21f4c278944f0ce6135c4d7820b2d6e233c46588b9117e09346a88af70d9a14a49028e3707f207cc0f381df03da02cc1f686a102be394426d8105290e12040998b850896113436e8013268d14a620b842515de1ccc294424da89e187c30284071b62093409b4e39882a326e30f8a5a8d432bb41f684d7135e082c27c96b7119e22e49ee834b15ca2ba43f686a10cae197464d4d4f89ae48dc71c867315aa45e46a74e3989ae48dc339861f28062ba4b6b834d15e9374619d8ae49a9f0d3c57a4d178ce602f46b3809707d6105430d861f15ea0d3c56a43e98a7e19cc68b8425089652541fc83e90e85345e2a08aee99872bcc26b89ae9897312c3eb965898972e3c3e88b9096fb374420a477fac22047217cc2f705f200643bf4909877e0f0c48449658c5609da3adc75b058e55ea47acbd30eb7085c26b8cc28b671eb479640fba5ca4ba407d816285bf09a409b4077854e2df2039c117022a00740bc91f88027167c2d9815d02b605241f28077022a045c16f8e391a9e004c039817b12c90b7e73a83e500ee05242d98e9d1f3e1d6c40a82de8eb718ac74e83e5110223d41f380291e8e06c40d98f751f320a3c3ad865085bf05242d98e9d1f3e0f9403b818b0b42057416f8f75051e49347a381b314124ba47be42df83160f940a481b1189649347a34077829216cc74e8d170b3e05740ad821706de3d1c01483e710f2220443e9219102a216c47890cd0b9a171c7cf80771c7233b4aa18d7b0e9a0d441c583b11ff101de7ce803300ee0a4cb4a82a704d608aa03bc11b00ee3dd4140829b1eb60f2434682de9a2f173c74e8d16a19b006c0a485b322123a747ad4ff99eea3a748b24d4f85060a049a18d4e9897068c0d88115022e06ac4c6822b189627b27a3cf251d3a3fe271cd0cd1d3a3d1a625c26b1c7237b46258292a827504c33f94df1989504e23586352d2a4812a06c4411399434eaae90d304a138a600d8e2915a9502e5e5847117a5501e31d82809e073c0c93553a980de517a26fc59d0b42137a935c509080131463be8771275117962f2926a977b2bc49308ae8962358245e9437b977a3144588837b163531461c3839318a14e969d296df1c3935a600d8d6915d12eee77e8b0f17754ffe00b902ca7d7503428e51d1842e135c8e844e189c232629f4c01b042e135cb1353e78042009c79453e38b7616d489e53db8bb208ea2bcc71d0af1311e4c584ff188d35aea71841486bb35ac1ae522581ee54fa6cecd9d0e4d3de62538f789c5f38bc5f74e038f061b6a510ca212465085e10b8e0301c23f1e4c686149ad335a45794e0381ba085ca7192b30b3a3f1c7014d859b0a153c2a68af68e071da43ba87029b0b2fe42a98af087030e046c28ad48af715ec3e24e179d5a0db24b2c15b14360a4c70b8964a3571e249128790977b2f2c575837d177946a619e832b17550f6e2ce83daa34f153c99444ef9d4613ba2dbc7c10b6e46a42dd91a68b6f16d42db91aaa60b4c146af4bbb97760e0c57453d38f661ea488a428587523bac1d840f983ee03e41424205803643d20e4c20503914f3610293cd0406284a4fec6e913f94f465ad855116a9487e0fd921ea65f) (ReplayFast.packedGroup 6 0xa48aa8f6104ce1bcc76c903f110205444058e7321cd1bcea71914b1cea1bcc8ab4863932a0cb44ec43cd90c6439c00d83cd1d520f3ca8981dd0f560c8c1464863a28e218c873801b002e0f24186903f131a39d49f6915522ae1a345e9951b2a4a51ecae04863a1ce451c00d83c9061a40fc4c68e75284645548ab859f0d1a2f4c4318ccd276e526a421c5bd1d3d1fce01286f38d82439a29ec5bd0a791b0634685b5003624d42cc853c8113018c900881111e235ec044838b19d91a863158629219d16b600d8ea6856f16b415b466f873a0e4456d462d8fc61f7c9ea46179696082cafb45fd8f8a24a4a0b458f80ca486ca1e941c8adb13c449c8abe8a5322841a0833f151914169cc92ac89c31f7430586171e19136e3d58e8a89ab0f6c2e88e9888db34cc23644878f120d2439e873b126511b608d81ba87d313840fb43c1a38a4e247d343499d7e1e22195d543287a33b2060c1cf0182066a17fc3b11aee0eaa179c7df0b861da432a869d1d42467a0f9c68b0a7907c60f981f085d305cc9c342bb802e5494b034133846a03bc6f4412f8d921c9a027c711121a22ec4348efe8027013c520801315e2327c572812f0a322bd2097c01315e20f4c19a8ae88257086c286858e8027013c5208217135e15f4095801308ee2bca095c04f1482085c4d7820b0afa04bc27884ff09e62bd457686f5248a04f423283ed15d602840958af71b0a53e4334970315e504ae0278a411a161bd409587dd202633a43e2925515ca0efc1e08ae915ce3bf41d482e91c2904be0278a41042e26bc2be813315e604bc15d8ae32a4e2ba4162832a85770bcc572804f14820bfc5748d1505750bfe1e282f315ca013c5208217135e082c0978af726de233447b87cd02662bcc2be812b06622b5419a8af52a4a18fc37987e515ee04ac3e290810e5a1b246c2875c85e7013c5208217135e04bc2be812b05e62ba417f8af50dee0cac71482c528f62b8a195cc0717790bfe17f82f3809e2904099952715e504be0998af3009e2904097952715d104be19582f315aa1b04465834b117e04bc57a432b95ca0bcc1958ad485e704cc5798fad15ea013c520952705fd04ce0998af505e60bfe1a08ae885e70bcc0278eed14810bce0998af5009e290410b89af0d062bdc1a48ae50d9e0d0457482ff29222b5417985f50f490bfe0278a41042e26bc1059631069223448fe88cb24fe1a0c57182ff0a5219ac956809f1462243c6bc80d2869304cc15dc32f15e904ce0278a41042e26bc105963111ae21d446588bf02662b9415d832915d10aee0278d15148104ce3eb804f148204bc68a804f1482085c4d78ae905ba301cb76412f809e29049a0812b1cb21d0439f8ae715de55542a089171a162bb2027c12b117a013c57a81330dee0aeca3d812e85770d242808af082670cb4572412f86922bc4103813315e60aec4d784772c62234447d91fd119649fc46b804f117a094c2368af70f9a254c4a88ae305fe19ac0978a30809f37441a48af1117a04cc57982bb135e11dcae2834d15d223448fe88cb24fe1414103831729222b8c17f85290cd64ab4487809f1462013c6b08b1901a50aee45e846d0fe62bd415d821d079a565c19d87ab15ca03744758de11bb20244191961900390aee3f984d515e904ce095834722f22bd2009c4d715e204ac009923707d604cca2782bb162e0fa2236c6a10256136c56a846d0c3e500a236c4db15aa11b424389af06922bc4280874d040e2bcc3eb96f91196234493f91fd11f60cb4572949115c60bfc294866b297a243c51892ad0b6a3584315954b108514a657182ff2675136e2368487135e01441a48af10a02081c26d8af32df2233c468882723fa2b340ea811102b1136e1a78af50256543a243c9af06922bc40958477246e2bcc0998d5100260fa42048d1688db3bac350434986920f4c5748149069a4a5c8298af486932b541e9834915d107c628483f705863c64236412b8f7604ac0f88af3090e525c57a4487825614a410b81f115e65aa491b8af115d6121c4d741f182561eb40f8936715e107c634181f1025614a45758217135e11d4243c0a1002e082c26d848701a5074637387330906540c45b88b9118223740e89374825729041a3812a89ab0d34574412b948204ac57a96b10d4107c657a8af303e21352294c7bb290a15b226acaf50f5a1eecb518af5148204ac3dd934c83e307c4520812b09aa2bac0f9856c89ab29043108ad502565b044d780510a2a17bc4ad929515d107c628d973a825f04bca5e412b95e207c40958af483e32bc400b85050a522bcc339867503e22bac26a8ae28a53141400b866f135e5be423b88d10a5247f424394468adb2bb422a86730cfe2bcc2b68af10bfa11dc31645fd8bfa14a4316c9af042e19bc52045fd95ea17f44d78217025629022fecaf515e61f5c571820b0bfa29044a18ad524c613cc2c345fd89f617f22b6c7ad26ce29042b6834715e915b657687ad26ce290400b85152d624794574855515de120c27b912706925ba456a86212c7907ce1fb81f28a5314a41018aeb0cfe2b8c04f867315e61f4400b86650a0a571451888cb11a2498c2f8927f23fa4ab448794bf01aa018c010803d01122034901833b047514a6575867f15c6027c00b87bb148257fc5788529297e52148fe8aed11a213e468145299482))) (q (ReplayFast.packedGroup 6 0xdbe0f4836e8c2307a4358460f8c1e3c4224dc3c31b7d11e633987e51a0222a2161c673266e144427483f7290a0b0c3b984271a5a3a8ca7786112a350fce52b821713850dee21292cc85fb15443eb81730e66188c3478b448503081c2808f0a84ff355c14040e58c32039212cc1fb03fa07fc4ce41f58fc21fdc6d58ecd0a2a4d9c0fa87b3222a1dc417e41f5a782076c2b093f70fc24d9c3fb85090cc2159431a86c507e6210c0fa82590032126c2b2847925aa18d413f846b1a0e4fdc3f08dab1d9a22949e5837b0f3611d40c88b0f00251e6e2b28efd0f35229614a85fd1c5a4ffa421c3a90f191e6e73d899c8d8b4f040ee856127ee1f849b387f70a2a1e6c3308dab0c6a210c21b840f1ae63bcc36286611b561f843cd8843086e103c6b98ef3087e01e49e081db0ac24d9c2b2805b1e423a8499048438ac23b343fb879b1086538c22548438aca536c03790c72abe11ac781840e8f3715842b287f71d9a1e6c4bd899a8f3719846d587e10ac210243cd874119ba3bcc9e081dd03b64fdc9b384070a2a18d4a498079087e53949e286c58d8a25148f447f79a763c3a3e1c44701b91e6e683946e8cdf19bc5bd838f15c1176e8f185b1048a0bea2b5c26b14b5150eb3592ae83af1f2c0eb44b79eae032489041b99d8e111c0dc441d82fe109420e8e1c87e734cc96a93a5089d08be2e4866280834cc48de40059e720104846903d045e422c00287c2845f3ce481e82611e7240f400d800520c2010484685bd045e3ed406385da845f171c1f9800520c2010484685bd07ce220440592811e7208bc84183f304d232dc81043f3800a41840128f38845f0fcc1178407211508be020908d000a41841178f3887e70104846800520c241d42de90651e72009447e803f1102202c81e80cd04c2015a117c6c1207901069df8041045d0b962dc85da845f00148308f39211616e481e82611db2220443d885b0ff241d434880cd05ca17fc1a6928c800b001420490831e72055c0b29075045e40f400d83f301ba1114846868f14f10fce00290751e7240f4066801b0812420c0ab8165132900160028f388637019401080c90636573a132ccb925c232da002d03d000a033483a4005a0ea422c25b8fb5088a423413290652c4600141f944b7a11601f4063801b045e41d406e869113cd09962018265210508be25b86a5096e423481e801b045e3ed479c80c70ad641842de85430bb71e6ca5645438a8640f22b5c40520ea3ce4832803f006e40f41178fb5018e008400d84b7211a1a0c6a99069086a421c2b58057100e229440888f108fe022c2a885968ad7094c945422fa07a006c79c84d7045e41a483a80cd0bb6419471b856a8bb7176c20284b7211a08bc8348629207a006c79c8683108641823e1c6c120c1176e25b86a4845f12dc352802f0b8e10e416f822e896f40f425b854384c23ce225bc4b72a8a3ed225bcf39096e40f4063903d002e006c26b96d5280655f44f444b789ae187c81e90750036032c4e143f3887241a2020d075008209a48104041808210241f94041a0c212dc83280410a86200c79c8253004a015c066903c8a87176c02082530fea480c76a8e0920d20a6ca4990291e0e40f225bc40707e73ce484184f102ae059483a8269207a408400d8017019a265406e8d0d29b629a414e9028872b03244db436d8f621f0c354436b8e66150c71243218382004a18dc8830fea00fc22b87f707e504660168b1703d20f3408c41a1a68a0c8206ccac9144a0e545ef407781b2508c2cf859b00ee263432240d9a3aa06c496880d923aa06a40d09423256a07a47238ded06364a7c9f8431ba84e538caa2898d284616848ea81b303624ad4723831b06a61e4401695310782006ca4d88f51efa32fc77c84c30d82462218dc1e9034206a46f681b1005a3adc1b694ed163e0c6c035836a81b3475404781a903422634a7181e9096e4fc406c8410896f4754a1381b329c600b48d24361896e0d848804a41a1223d2401e8a40896f12ac25b9126951b43c487984a521d129067a490f921d226be2de8e9c92b7435c18290fa8d5b4dec50493450d5a09aa360c0250d81254e221913692a30c04187835692732c8c97589b292131eac3d987bb0bf923d68a0830522c907a603e8ec3199e23d4a1383c5077e07a4484960712712426a1380ef046a085ca2a872304d6242249cce0f1bce0c246f541e980fa3b0c66781e8926b14ec97a48f58f861ec43548c9b01de08d4204813683d354ec0f483bf03623ab2423cbf317da2fe239bc4d711e9097e12f88471ac10bae39b82eb28ed1bfe12286fe8e8b00cc2e88e5f11ba534a34ec7c30f5a1eec34e8744922f1fac9ab48e391c6131425f912e91c740d425b903691bb146c45ec1650e3f146cb9d8d3486db05f483e836c8557119c15584688e2f1c7c38b874491770eec1db8baa916f08042a884f90ab122862808ef483af19ac32381d68fe71fa4768479984c609847b846f3825a07ec2a482e9021a1e62273ce3d09cd09960ab870f04c90f360ae83cc8c071bdc86043cd842e180a1abcf6129c6452c1ab8fe52a8a455ca2a87f322a90d5ea71914b079a00a437985c7024626341348f61046640fc84f800d21ce006c00b80c700a612fc40391511022021caba8065217e453431e8281233a0d5c15a8d0d0c2a57e2379d4e32296) (q (ReplayFast.packedGroup 6 0x203e40785b0910f111461c84090806352475d8e7707de221c4488437129e3a5261ccec51d66110425c8eb4888b3b1422384451c9e2fce2618eb48a5b225c45f845b0f3e14b207cc73518a5011e023824301f12fb60be83a103792ef62b286dc83c307844d94b7b8c36361c668408b880e1024045813690b302a40704493803a124c42c4b45aa320372595c38f071a004a58cc38318712bde00d86471e7512be91184af206612b400244c7802e0accb034041898e010483c8004909321246764af5802607fc0fe89dc898f01048de8005095a41da257d223095e131c8964af3823a0152217c673085d1abe2a686ae95e31f2c7254479a76a1b72077c0ef08f1242607789088e2f03bc38b4aef81de443226ac0ef09a917f607785fc85e703bc17944e781de139a576c0ef18a101ce07780728af703bc2bd4aeb81de3392381c0ef0e0503e607780f885c703bc1714ae181de423a0d2c0ef03492af607790d0944703bc79f44e581de139250dc0ef27a5266e0778c988d0303bc340493781de24da37ec0ef0df9093e077824e851703bc145429381de0a4a4c4c0ef1d41256e0778dec92a303bc6b9492981de24a248ac0ef1ac522ce0778d2e914703bc620465381de194a42dc0ef1a4120be0778d1a901f03bc68247c581de34023dfc0ef19e51ee60778dae8f6303bc66e475b81de2452391c0ef258d1c660778b2a8e2703bc55e470981de286a36cc0ef0f8907de07781f68d830b7423b92608c8b1fac2aa92a687d303bc1f4460b8126494a2f1c30306ad175e26285d6850f0e0c02a42618732044c02a40fd81fa4c8a075c5e3050e4d040758261050f0a1c13a8c9c84c31c249a0415582aa3e1212ac25513363ca212ac26104aa3c9a183c30715c117aeb5893672d82057a23fc6211afd11f6077820f1ca90bbe00782ef16d90fc607790b485c303bc66e85eb04d5098e1ee92ba84bb0974130825d04c609547a0426384c6097612e826704b6426212ecf3d04ba3d5a155c2992429095e07785c10e321c4c3058d631b2a13920d4d3d71b4d02ae077802d00ee085c055811f023a06a450d4239a9ca524c155408b8ce653948dd405580aa538c82040559e5608e4828902d00aa1b04827405580aa411a030c03d04ad015611c90510b7a23f443e88f11102216c816868f019a01547d2928304a60b8202ac23920a20094322902d144618ac81280cd0b7a23f443d88a30d1e11f422a887d11e2165c23f87cd0c4e220440a83e500fa1b6402a808b1f42018482484b107e1191600d902c8baf130c00245cf84d24c3a170c01b04724144170923d19c20a6c8129493208908e6823902d002e08e400d8447087611047d29045208200a40658065010e205444096cd209e173c077931f0b7e00143c093d3157a1b6a2e7c239088e3e948238441208200a481680cb08764114032801b010e205444096cd209e203c4518683193611f42038457208508e611c8e3b047240b482690471e56006c0668445086e070400985490a9e154c4f189e50e8e27aa11ccf2b1d9a410481685cd208e006c13080cd1386173c30f860d04d2406c01e8239053a52b414d90250b7e4c1477986bb0009173e766902d0036411c06682611386005c820904f0b721a4494689e70292500cb6b923084ff03bc13f44e385ba42121ebc55527dd033e0fe819d105e20c441391fd019e05621e2c035005a114a1e1cadd01062d5a1b6c7872e810ade1de919684bf176412f4285906a22ca056c0ef005e4fcc05681df03ce515475e92b3056e16741428cf2815703bc0ef802f27e603d405580af015a079ca7192b3131a0db415b43bf92a2256a1b6c59d19e648cc9924285881e02bc9a2923305de024c1424319a242175c88542df84d24a0a054c2b7003603bc01780af015a02a40ef81e7042e4ad4a719519256609a42ce8cf3082a103c8d084e316da397c94742b7a8aa191212cc2c9013e52fa0f7c113147d057e12c95991b1103bea71815f01de07bc2e783d719c507be0af85ef0f721ec43df83bf03de0db49d141ef83de54ec0af85ef077e0f149f48217003603bc1e1831908321d6c3918b9d19b20a746e241ef82be17bc0778235078a0efc135813724fa0afa0f0c3831409057e077823515da2bbc15b927d026e07bc0f083c3078a0efc0af8988856f2bac5778aed01de08d43dc87b10f7e0f141df807d199e0adc16f93a315e20c646ba4af1877e0f143d887bf0f724e8c9f4815119ce0c661df83c527d2006c07783c306321d6c5d54aef95da35c45778cd90622383a577cde7060635c2576c98d15d738140778235078a0efc13582b695d31ae4a994ae789ba5632572ce7327021b62571cfdd0192448a570c30900092b6e06380cd20112b5626b821714c5231634580c911892b3698480c9019a3f7a12bc257248501060209331098e12bc8df42d383d60b4c49584c52395015606480211016205402a8007248d288e347853c854719ac15149b7a9020c524cdc25b20310c6e01f831a91eb12f481748a5a5f2348a1efc5ab07bd0f3664d8e4c83d307a41e642e98a920ba2421c62114450a062a6828090370e8c40d47f7a79a07262be81c88f37080490f4773805a025c0d481e91b9d0c9e2d083268d8b0e7484b46b18416381a145c7bb0515064e37d81928adf1f342b74367acc23e3a154c2a906cd) (ReplayFast.packedGroup 6 0xb0241bc851046e1a0c41b48518036085c864483980822d6a257c3d30c3508de00d84af0c362d5c3f68017046e006c257861b16ae549c86444af9072186c3f684ae9073006c30d85e9068a2fea045c08b0d5120de1a2819e8c37006c25c45e984a609f6091825304ba515c1858df4828720dc6bb80411072050c13e42bd899244120d0d233080217a40d0427d9f660eac62d801b21f60c4402a82bd077d050e42881430c361a9413e826b048a34dc9fe817d0cba53bc17894e106e9214641b8d7723d120e641b80410db920de30d87e5106e20e42d585a111521f148af94e328a6002c73f48398c3636920a1c61b0d4a20e43f28d770c36174c37b905f16c6172437b8b6304fa369462286bb028520e66bb8cfe906f1a9430dc61b1aee187c67f482f825a58fa410caa1065a30da3fec79f0541022e0458c9a8f6b1d24961477389f25be20b3c21902cd1d5e6dc923e8eab1274b0a92548c2f00ccb8d80410241091e123821924ce1f8ca8983771a2a0f4c1d0875516aa2d6c30b8b588eab086493387e31a2a006c36e93072249091e10c92670fc61eac68a83d32a26085c4e989cf13aa1d544e389c9278e20b44d689c32522091c4e247558742270cb3489ac8e9f266c1c446ad97ea49845e94095812a023c35641ef822207ba356c2ef003919e6471902f0976440233ad35f0ad1196e456864c8cab2b6c571462da45203347aa41e9847e05ea021c15b02ba20bc0f4877300864fc2023c043008d181eaaa947c8b7f4bacab245bba4ee0aba2b9d2b3124911fe36f86f708fe36722afc42719491236529834114911226a738341159111fe310945c88db47fcb7c43a58c5e15dc19f84f315250bce0068db6856f056c52d411b8ed21dd41798ae08083010408d87810f06509c71a400380060ada0e8c00303a10d4e001874e8633000c60e42e3800654aa160c00329050abe00188388527000c41b41d980060762127c0030ff908ae00188208453000c47041af8006237a0d5c00311b506a623f94a4834f40c418c8f51221654dc24688128237046c2b394e308a5046ea8c804081631c4c511407b86020c3486e8745206101062b3807b008208ac955811b03521e4424391e903764acc0d781a70b3a02c20d4c04100f6046c11592ab03521df43b8954528a606ec00582e104a253448f441a980f638d208dc07b008208ac9fd92ab02361734a7181a92c0e005c32d865505c6390c7de41a980f6179a08dc07b008208ac9fd92ab0f224be469394e3049e4e5203dc041045639d43c892f9074a508c11485a106a6046c6f081a900f5046ea11859d0356068c058c7bf1c8d01ee58f8b6c8083046c0208567045601ec693829301620ac2149c0410ace046c03d879125aa0a4c0dd820f091211b2149c1b129c6114208dc041041e159c0be943f074a09e42dd81bd23ba4fc203dc11b0582046c020820f0ace08ac3dd87ad0f6a41b42af81b10346045408b82af268608fc15682930d5a47ec03d455f8ace0104aa281bb841e4bf40dd42c1808208ac16080b1856608fc0f680b11261046e020820f0ace18d468392d7023639d40dd40418ace08ac02087ad1a4e19e483685bb0abe51e4b5e8e7508d9157e020822b0abe1884b2740418ace08ac2b980410b7e214492545bf8ae6197c02045bb8e8228722b9c567045651ec11e92f9137e0e9416040418ace08ac020855f090f1f74243455fa55647a2020c55f074a159c1158565058209042b98e750cc22bb44b8851d008115ce2af94dd126d157e2b3822b27f61e444df83130c424302127c24f0c0e0c72289c11708f912e68538c3501d646a42898b4c84574fb4955822b27f64f5431684afa77e048c67c422b895e538c115822d0bce003c2d0855e895f159c25744ad827611f2169d1c321da5b720f5c92b03d60b4c2eb907e849719d40a1824b026d10e656c89d887df1fa41bb83d08657401c34690088613005c64d94028557170c3e285b08007000ca8c82aa831b17243ba865912a216c2001c18d07de000a0c6c4390ae610e42df84b91d82063475d83091cee0aac2568eaf08721ae41f284dd2b0a1132184c3091a91063615584ad1d5e352421c84b91d8216f435c80290b8612fc759871d2a9e1d343b587770f0a1ec471985b1031a0a64195858f1ba618f474a44b9855612b475786b9087212e475d85bb2b0e1c742dfc4bf1d6516ee2b98438897310e425c8573898a3ad225cc4390b72352421d95b51d2912b62598438894f286cb6589290db511163c08929299110e6a718e4e87df509c155c2ab1d8a35241f784391d5e111472784c9244a000a222c2ab1a92110c1f744398962110c72743ef9d6a11147608ec50eaa16ec1558d49098612e47278eb308123aec21c8e9519761a346fd42ab888a3b1476082ab1d6a130c72784b91d6610242018ebb1cee0c2667e88ab1bf50aae76284451d820aac759857306121324727843508063a542048e771b9a3aecb20888e86133b142228ec107de3abc2dd85730006129c71982990eae350474a8cf10612387a155c2ab097a393a155c3ef1d5e15cc21a8e950c52373444188ed055638cc25384c10005129e07b8e8c87df12c472783ef1d2a12b421a8eb487df12c472785731b9a223c44284a71d66102475d840307de39da222cec5088a221c72785bf1a9256d474a843b17e5)))) (q (q (ReplayFast.packedGroup 6 0x2f5401890d48d6b006c15689d88c97006c7af8a788c2f006c8c6460f8d1a3cda099c133042e006c3074133802e067c686824100623b34772862102660104a8384871d7e363c00d8217149a5ae432541338dae04cca718909082900c610b801b0062183e0cf80171dca0a32018c01b0d6a085c94d8a7714fa1534a838a6f09ae29e43e58617002e51b406e80130c1e01f435f8a73294a3a0499f803114ea233c0b888b914da53f424094668d7f085c53b86bf275a474235fc0132d7249ca35ac32d0c2d192e83887368c2f005c0cf8ee50036185c5db95071756085c19f8a6a8c2f49bc00d8017033e3b9410b933514d50c863ea87d117a50ab65d582dd1769069e3e7864b1d95064600d8f96823f041429f818f064104060ef972481e7067c01140f183820644009807b8036008e0789125004600dc7e24023804601ec88e40f181e201ee7619427224a344c011c11f00f640c408086b5093a137488584d11ea20544011825301e6200c0d387f504d2493c84a411f80f603dc892811f093a0c1486e411f80f600cc288953081ef03dc35c8616820300549b08015081243f403d90310992040200ad1211f220052080cd1d224901ee03d91252236040425890fc820304047619030820301ec08084090edd040689094e3002901ee88d94e30202102438e90fd0956447c958807b21dd040600a912081e71afc7a840f1862240c200ac5ef081e105487e81012062005489284b12236468c86e830522490056019935b15d217443a2811f1212446c00c801501e603c45b684ab04d6557488f877b0082367c3bb811d02ba0ab23bdc6e10dba1adc38d8d7f22a624a2080c5ef081e105487e84c90966449488d8ae702021ad208fc121023e0104908476fa24a132487e46bfab06442a35ac30321b90a4e14988550541095e3c082570db510de3c197410f06196435a86d5086d1ad633081c38cb214942d881c30b4910dea7296070f0208e433086bb257a10dc2c8846919de07b44a287931d222f04737443784724af435d86b90d6a5394b0380410eea1e0433084370d7e4f5c3b795c08d7f4af435c80410d7e0f447d9876f961e4bb235fc6bb03ba2514ba091e88b4b1da42d2449b908e3c7c9b9446f8f0e1e04330846f093622122e9c6210c0511be3c385d3281e159c2208447087615842ad865f0cc219643e1877b0ede1e0429f888711661bf4a6e8abd112211bc447801b2b8111be23784f10d7e101c23394e71592214419a9303052a27fa35fc4f10d7e539c5648bdf10a226d4b288335260637fa35fc4670d7e0efa448c891111e229c8f39204914f21448ad4891803631345f48dd4911f43bc1879124910f005c3c386610f022216a11867a90cf103c698955c8ba71e1cba0888510ce174a442c65f0cc219643e187870f020da418948678f0e1f0c32f87810c420c4a42dc66b173921464da8bdf07262b2241cc6dd048d20de35896f88e9f1eac3d987bb29da216a3a4c30f061a0012296c52d11f11bfe663899e8d87006c00b8d6717bd1aae7168d8105ba375a274c42509d11a6e3108aae8d0f04445794593858a5bb22b5c51b1d5513ae53c899514d228c453b42fb83b63ab207fc0ff2d490bde17b86c305f5037e7c184571f01012602480df125a5d3206fcd3b01be5aac02484eb0e4e0f4c20a84412e4e1a1a275c0490ad634ec0248413082a012c275844123ca1b6a275c5c9009234dcb8085930fd6245c48a931d181a077435d8944804f009c0118f168093012406fc7c3114d012664d8d3b2d564a5406f804923ce1a6a06fc62114b5012669d85c119365b2c94a86630c66481437f8441146e5aac36d87490d561eac02481e525720c4c1d7961b09d62df406f874e80935b7c0fb83b300920c4a3a4c6db04363b7c18946ff9a765aac94a93ef23ca326c51b83b326b20c4a34dc6db0d0f0ecc18943319a864bec19846538e92194a30dc397235d0cc64e98a170662280a2f4c269033d16b6a978dc08b4b1dd436c44af8a223ac21b1c59d0b4a1bfa1acc21317d90c5e36e9307046f0474002419f8036186c0cf85e9046e0f4c5aa423786b2186c0cf85e90fd208dc341801700360c5c5a4950724d238c47548ce92966270c0ef821305ce0ddc1b182b308ee004c5a5826d10cd0c5e00d861b033e345418b916e86b313c452d42478da600120cfc2370d06006c2578851033e20dc5aa84ff106e186c00d83591696091c3438b5a848f006c8648837003621444e184af16aa08dc341819f08ee1b3c2d6861b2a26091c1bb8485002516b600d883706b22d2c11b868310a212bc5aa89c308ee067c30d85ad0d0e2d6cb3790c9048e004a343c3a32e8116b63d1879f0f3a006c41b8359169608dc42889c3095e2d54b7c88cf120e232c341819f0c3616b41a98b5b1e1243221acc23710a2006c41b89c3095e2d54b7c88cd24ee0d6439a8b5b008242bc00943598d3620e41dc823710a2006c41b89c3095e2d54b7c88cb10c21a0c23b820b033e1f44a5981ab0d0e19a49388b4f060a0d649bd469b907208dc428801b106e270c2578b552df2232c430868308ee52cc00b879d0d3622140b8801300823f9c5ad483986a220dc00d8381070a20e2442c837003608dc3418851033e1ba45a4879d0dca270c2578b552df2232c105888500822d6c1c282c0910b0d44465820b0702) (q (ReplayFast.packedGroup 6 0x45408b84ad22ea01d418f80990dba083c50480df19463214616905b07221f3c93f886b0b25037ea32834112fe25f460a8c6918e61b9c06f864917a1037e35084f106c6037c7c643638cda031c064890f0f4e214c42b87330e5e241c44e941f0e210c7e36e898d0da607a63508ffd202a3c947ff92df0b5901360228041131a0414b72820f042e438c4c58a09041608fc623804d0da615345c283e5081d01365d783290682313a022c20f14120fec0ad81e906c610a4026831f278e100437d80450dc510a608a8117009610a49a241e987f6056c23e81e92ab911f64c6826a87f726348f0826b022a045c9a283fb2ab910a68ba851282f710a4226404d822a045c8ba804d08f902d605a817a829f3794970814e847f1f6c5b7401d803a08fca1a44c186224422222d5450d461a92217d3b52355072e3ee81ca81171684045441d864e192a08fc07d023d0f7e1ce9288870f13dc4174043842e010a12cc47704b10dee3f385ea85df1be41ef401980320bba1a4c5c70b9d0c9e09993e885fb067c8e942c38b4e0c9a147c18b0d890a1610082fc8423157420e41d18a8e07420f9c5b903e50226147808883b3262438141d789ee1bca0cdc7dd069106564d0937c82eb0bdc3a78de0829b109479840db946e5b7c0ba40918f0228dc50d8444811716ac35d891e80b727a419789d88063022c5c883d300b6022c5c8809100621f849b38cfe8123022c5c896e519fd016e0458b9100b6501456f405b96b2062c00d805b0117036c0a6819f01162de40ca8030811705345cb80db15be067c0488b9309ae274c5ac8083299e022a048c14d172e036c56f8b59073e1f342be91cf040224b43238b3908e208745c088eb24da02bc94993a916c201f404881d719262dcc5c6837b084a0ff405b9400832b036c2be814d239e2e5c56f828503362e320a6cb5901b62b7c2a7814d1726036c56f81951666274a0cac1950afa05346258b9301b62b7c100821703b2235c9d5894f0b05076643a8d4516522de20cac57d029a312c5c980db15be08045b981710a9e2d641c3939f13a6085c5328a61021a4c9a0a6c4d713a6036c56f8b590106067c9cd8b81288e206493b814d171a0e64687414d89ae274c06d8adf16b2020c0cf939b1702511c8fe8871103249dc32f87df04021cfc2ad878f06ee4e845bc881b16e605c40ca95271289036e0ec8b93029a2de40cf804101b62e5a0ecc19f0afa4fec59c8022829b15f40a6821113a62ce42398b9301172e043f6808a829b07640a68b9283b30b0c0ec8b610c16274c2a68abb16b107665ac8647033e4a444918b7311fe05f41d088d303b2274c10b951514ca14fc103972e83b319ac85d8e8300fa14fc74440db8afa15340ec80da8423135c5c9847104222e020a6c4d713a61fb40cf814d00450b1e36984fc80b7016c5c842c380822e5a06dc0db280a016a06dcb910a9a135c4e9939729d24c0c2398a6501b60b0c5c041d983b20e445cb41d983b201041c78ade83b31f7c5c884d713a64e5c0a6c47301162e02060c83309ae274c5c8847317020edc10581731d9e03040ec814d14ca0b0c06d428582e61f6c26b89d304160e5c0d3930309823b4a0cdcb9109ae274c0cd8b97072e4e5c9818473170219cc212934f08cd066e26b89d30cbe156c39f8fa9085e0ddc8f78b8080b72b7c3f5819b0a7e154c2a49409172e2e340ed865f29c6535402d8d3d0d72211c907915c83372b7c1638a65033605cc5c6855527ee0cfc5bc419b95be0b1c532810d0fd6135c4e981fd09c62e342aa94090b164fdc0ed84f116f224c45cb865f253a538ca6a805b08a60ddc364848100fa066c14284cc89c72b7c1638a65021a135c4e981fd09c62e5c32f93b529c615845bc9301089201f420b8197105622fc46a87951a222d62271cadf058e2994086874d062d0b1e322950b1f822e345cb84f10a1a2e2491d8483118622c4300403180622e4c5cb8b7915be0e5c0ff87cf058e274c6c1854b09c621cc436883310d223dc9f789710a7e2e34b058ecf096a1d9a163c03117262de44a882c725362d824a8cb9716f22b7c84288731066085c5328b9716f22b7c1cb855312a1152e5c98d830a96008a4b8c5551aca31245c0454b96f24214439883314ca0e5c0ff897113a611d45c081f11aca2e245c6812d0a96030469249718aa62de41cb908510e620cc5328951a4725a1a018cb93172e2de456f83971722473cb9889d3042e00c45b082c726064e5c4a7c4f1157e11c46118b8080632e4c56f8b79172e2e44b9889d3042e473c1cb803126064e5c55f84712df62e024a2cddb14c924c6842839728924da2496c39f040215443238af70f3e382a42cc85901b924ae28a8048922f142402447b38f6602c426d4909875601041d4408b8ce64f84045436186c244a489784a52205238628d88a691bf3dec7bc8f7e91b70fb469f8ab68ddb1bb495248b3abd20cfc1a08ace915b22b41a094fa915b30041978c18915719ac82e48a996820d3452848a78c421052448ca53067e2c92447c6292b65221e93b90ae83971b5c0e548858db60c4a42ac01b2739211e3028f8a8fab0aec0cf47938896113423785688ef7082416e81a68a67179c299928e8edf143c20047458b9a286c70187832d9624a239bc4d72a0e2fea35fcbd309ae277211bd6b9046d00c600d8bfb1686) (ReplayFast.packedGroup 6 0x15f40cf81a303621c140de87e91d521cdc9348d151cb606a41bb89e703f229e400986211afe2f9c09681e9018e0334ac5968683d304349aa81590196209493b9686839b3cd40638fb0837b06c40c98bd3067e29e20d8cbfb03622e940de8bd3039a56745fd41cd8346067c10b951304324c4c4f38a0906ee1eac3f1820b013e2f9c5fe884b0dce1b34af188cb241a1e7c399873524fe17bc5f78bc504d608d4152832f04da2ed4b508df6837b0f1cb03834d064d06c65fd8341033e2f4ca48832f1769068e2a7854d0302004a0c9c843033d061e1c8818180822ff20bccb2b17a505d61d08ab0829b4cb4059c4670f761eb40a6846702ea538c02084690f0e16440f39391016634643c9417582ea172ca06417582ea384c20741758b4228dc23789cc829b17342724139a8361ca208bc6811921037e39981d681ab010c10781bc813314fc04c80d50ab6037c03e811701ba270a08bc0df00fa2d6c5aa80130402067c23b8f1316ae10940a683f91c6e19cc1f683f716a213cc78588cf11ae22e443a93dd210a2d245a687ed032653bc96d840514b1037e5ad8b550026080406f89c308ee3c4c5ab84251c6e0fdc5a884f31e16233c46688b124ee32545a5811599aa120430040df96b62d5400980bd09ae085c1f99383021a0a0421280af119a4ebc93b8a5b033a14741bb91630cdd035604c8b55033e14fc06a8b4d272e156c33740d58132156c06f89c30132147c0098b55040225544ab819f0a7e2d6c3e68fd711962334468927f112e49dc47b91fd073a20b4084891b0da6044c427879f0e624d2454081cf02de020406a80f9168e04549d98b4e822b116471f973f007e51c207cc90f27be0a8206fc013043a037c5ad8b5509ae2d5c3eb80bd07e6004c100853f073a4d4c085932900fa07340b588650f720bf428086d326aa0b948cd40df96aa14fc26b8b572756233493b80bd07e62c645948b4a8133004c5a985690132270c1f98b5509ae2d5c3eb810d0a024c5446692772cae0ddc95484b8813302645aa8b57018311dc07940b585d21e741c340998ad22d4c0098b550402067c29f865f01322d343ed80b507964e5c981887309e213fc5bd80c0816b2d341c78012813315a432f87df00262d4c0b98b55040214fc08980991e264b6c33985ef2332184c01886d926561b941bb920d0d92060204cc0130ad2044c32f8b5302e62d54100853f013202d4a938a570a02160446588cd117e49dc1748cf516a243241bb86f507021d6c3a0872b0ce22cfa05ac11304021e5439c85230b0a2d2c4678d5d11621b242668f090a02295a04cc1130cbe1f7c0b98201016a01f404c85850a5e4ca446788cb0e5a1e7c39c8377116222fc3c58b4b124e1b245a88f0914ae140497984cf169e0f94339847b089a109c37e409982e608043ca87d311aa00c446388bf106a232c67a858106ee140404c40b582e608048f981970f2a256204ccc8f14ad01d689e82bd207101ce10b81db03ca0dbc97e405f8e661252026c36711bd011e30f82308087010c9f64045a83243ea021c115022e083c02180452686544c93381b503620e843d682b325aa538ca298450808b010ca898045022a010c1d094230b42399a022c20f03462634a11859d0089010e38f8042808b1efc1354043adca010404c805f08fa010c36e8115022e085c022820d008e28643688c3f048612b48ba8c6f08e64c22023c34101310116107809914121b3c023834100be5b94020809928ca01140ad80b5009a11f408a8117182a31cc373898b048612b40bc93f100e645d403a8c690cda037c489971718f62b5ca5d8db3093a16ac2d0891e81bf30541de81ab05c61ccc62a8c7b07fa478c59a404781321b3c10782172dca010423e804d00be01140ad80b5141251941a0854d008e283c37390e3042e27c41de8115022e090c256817927e201cc8ba8075141a19b406f875d11ee08a206fc72d0e661cd450880df1409011e020847d009a017c278804502b602d404c83410a9a1b3c36e8115022e041410592350ab23b8446783770e5a22c4266830109020d5c02382f702ea53b425693f101f201d40c340df9b66478c1fe40999cea11f402f8043022e083c06f81b50346228c04c844e81bf011402f815b016a013402086dd131a085c35291d901bd011e107804700e5037e87c830f227d02664ad813880bf01144c694e30821013623e804500821b744c68115022e5b9410b804d23c208f4121804327e201cc256805f22ea01d404c820d047e037c1548cab147a323461981e908e60c3c92442a98da207a2106cc870682332206fc099042e045408b804d08fa090c256917523c213c411e823500825b9411f80df195628f46468c331b2259ca06fc217008211f402691e109e2045408b8243095a0264b72823f27e201d402f8073008604ec36e898d020a083c0c583410da228641fd8a090416037c5c2853f0552210429a4099842e11f4026824327e2045c256807500be4784039804309e2011402086dd131a0414b72818b063e026411f83630da60fec06f919b041a082c50b40df8c7e037a1b1c3410d9e090c039804309e2085c1fd824327e2017c4c6810503160d8c4ee854d12d10fee31f89ec86c718fc3e089ed1b35037e3e08d9a81335b943698217250a0104022847d046a01348f0823d0086090c03993f100be))) (q (ReplayFast.packedGroup 6 0x1b3415e83d717150af61cb87cf0c6e4dfa095c12b02cf08744e881fd171e153c15e8b9502ce00c44258341119a2ddc93b87e3043258ec5698b7082cf08744e881fd171e153c15e8b9505ca059c174c54f16ee45f45ab42e5971e04f410e89d109fe00c4232816720261f7437a924516fe1ef45bb86d907da02843ed86651c7d0af65c787cd0a9e04f410e89d103fa0e7415e8031248a0fb42328b7f0f7a028471f8fd70f3e233447b9016858b3fdc4578600857b1b4c089839d0a9e08744e881fd10960cbc4678b6910be1c044db42b780863282152c0b7054a0e7c9da8b94854b0af4018818b043a27441e1822103fa4ed45ca87c90aa61b3420d8b8b054a298c36e8113000a155415b91830c224042152c2a5057b4ed472e8b950aa602dc1cf818b043a27441e18113033a20ac45f8555171648ec5c3850b25290a96085814903160c5a10ec0b7054a08745bb42a980822b7210ec21d10b10a9619f8ad484c701045ca423fad1a3d5a114d33324f24cfa106c50d2b5a1eac9b241fb8b3e16ac3198ca483e724e42df8dbc83d327bc60582c5140d075601988d90086397a0e9d54105a5073e3458022838f1a340d1c01b0199061e1f582ef194d0606287872682f30e6402a4163937e1f0c26d4145828a21944758f228117022c5634115865a0cbc19489a71472345450a410980860482075d2791dc502de0398a79068e058c5f3807314f202dc5fa84fb025a2fec07587e9022a004c0848bfd02f22f141d181810a7e156c5f7817303a64c5446788cb117222fc05a41818e82004c0398a7902c62f9c3c686d5022204741b884991ade2fba0bccbfb022a004c0b883b901d6058c5f3807314f202dc5fa8207025a0e0c1968343176a2d5c39b949113ce2e9404f854f0b76213a0b7c2070b0649e458c410997f6045400980eb02c62f9c0398a79016e2fd427d8ff70aa2233493b8b19178a058c5f3807314f213ec7fb88cd24ee232c93f88cf104e15443f48207025a03344b6896b02160f7c1ce94c102b206745f78109065a0d0c0e7816f00421d2c5da8b5719d2565ca4886210cca593c4f38ba505421b2407c862b0ab1045607587e9022a47b45e2411581d601cc53c80b717ea05e45fe81150e6a0cb41a18bb516ae1884b01830a82f34aac075411581d6084c1f740eb822a03ac0c38bd2822b2f4c0b18be700e629e405b8bf509f6033498180eb008215345fe40eb816e2fd4009854f17a6058c5f3807314f213ec0668179260502de0758bfd03462feca6196b123ca004c5888bd30aaa02dc5f740eb80e607a453c40b78f9e03340398a7903f60f2c439886910de22e40b180b517cd01ce05b8bfd00e62fd428c8bfb2dca004c0b18be729424fbc58885551c5d02de039950b17e901ce10b89e702c62f9c066820b09e601cc5fe96471196233446b88bf11ee21d405b801301d62f14218873506fe2fbc5e9855d04520ddc80b40eb816e004c10b89e70416058c5f384f300e62ff4b2388cb117e233c45c81810afa2f7c46e8bfb0dce08fc3638bee816f085c4f3820b02c62f9c279807317fa591c46788b1030215f45ef80eb17de109405b8115178902de3e6820b1cc901ce10b81810afa2f7c020801301d62fbc2ad84251e3a02dc29b83eb00e6112a075c54f042e06042be8bdf13ce11cc0b18be709e6082c0b981c717f603ac5da81351de2074c45a88cb2629071e0b9816317ce120c2a784f3019a3fd437381c71ca2233c46583ed117249fc45f94e509b214ac1748ba503aa24443fe418183e6004c0c081f300265b945fa816317ce13cc066820d02c62f9c0f980132dca2fd4279826307420e9c5e28fe717f9098e0b18be703e6004cb728bf509e6085c4f38c8f17f61b9c68188cf119622e445f82290aba2fbc11f856717f908fe24184f30a9a3bfa114cc8f17f65b945fa804302c62f9c1ac80d5178a05fc0e38bee83e707cc5fe950b042e279c0fe816317ce2fd42a784f30b02233493b8229043258ec7828bc48453058c5f38bf509e6062c06681790d5907ce0f98bf51fae233447b88cf11621f340b18be709e6154c10b89e702261b4c48d93491502133c39880810a7907ce0b18be7019a52845e9908510e621a491d83d717dd06f6131907a82c7058c5fa83d30379058e0b1801303e606f65e98c1b037a29e40758329176907ce0de8a7903e634545fd41f3837a29e408981f30a9e3fd427f86d1119e22c42668481228507ce38086f5176a0cbc5fd416380822ff42a68bfd02c6004c3e681bd14f2085c4f3820b09a208fc5fd8ff509fe1b3446788cb119a241c93b88f7073a246c0898229192e06743ce879f0f461cc45c28353010207ca11fc1630afa06f453c813d042e03340b3846517a62c445ef939684531f341058587119a23dc93b88cf11620e7448d81130da6180408485590c461cbc3988b85091e16f432d4163837a29e41078043027a14440b141bd837a0d1c5fd41bd837a18842878a5a837b06f45fa80cd1afe1f743f48bfd17a60e44a74420d97a60e4435641bd836208a41068b11029206f2106c3d317ea083400942318a1e48ba114c01303d22fd4106c5010292047408580cd068e2fec287903483d34ed4abb41bd87661a1a0d8c5092d55068e1e995a0819b03345fa83d317a6306c0668bf5033e414c5da80cd17ea0f4c1948bd2819b) (q (ReplayFast.packedGroup 6 0xc5e011841b084e464c8c8801b08523b34218845113d219f4a138e03062e544c4ca44518836109c8c980231eee1734227c0c725663fca218c41b084e464c2148ecd0046067c0f18f770036581c11e9545086110a60118f770852106c00b801b0d06500c35484450fbe3fcc06386bf07920ecc8ac44399cea0c5a219c01b051910c67f980c7189910a620d84272326010473a905506060c448a482232329106e0f185e900450ac65348d551329078e011819f03c6008c135819e83c7008c00d861f0b8e078ca2a841b1fe61e848c98663008211bc009918f031e39d482a41e39eee171c8528023002e432c158829d2566008c00d8ff301ba078a20dc4271eee171c13494551fe6106ca119054884f18fc01191910d4a071a20dc1050046031c00d807d01ba0084852831700a6265440380170c2a204415a8ddf2926462a208cff111364a92080c58b02021632200c09f05924daa1fdc311060a40aa1fcc54d0da659dc14041e983d230247c981e918ad06ee02181ba848f044412343cd98be0f3485143f3aa26538c8a787491af90fbe05b885508720b24534833b17310b1e08e82c686530fbc524832914890fbe19f832d16150f2e246834711210f0e31889a8873f16ac35b86bb276d0e6e27c8a26870b13dc2818a2c86ff1cfc35e4371a82a1c621b3c67724090d4e0888982849710147b241ff8b56109c65941458b86092c203814503a61aec2d5840902561c74134919d0472546422986dd256215ccba095c083a7157c072414583fe0d4c12584090256187c0a2871d0b8611e436e87e31446005c989877f00462f7c2b992b103a50beea7383470dfd07fe38e81ff177a0d4c125861f028a1c74244836683ff0d4c125812b0c3e051438e85c30d9217bc17d81ff028a092c1a9836685f71b7c36e91450d6e1aec2b093c105f61e3a1b7c0711a310d9e30f826925b2008a0ffc4f129ce2b244da8bdf10a2320c0ff801b079621bc1a689070dfe1c4428886e7201a512c65a4353849604ac20483532a3211321a9c3530e3a2474ac943539a3a1024125840702560d4a1b1c8fb061319a4184431f8f3a49c2155c0a10cd248749dd424b8af21c74302824b02361a7434f86570555092e30284090e3a0c7c2d586bb04963a1415543538892114c11c8432863f170c98e8ab90d4d0afe15f8022828b1ebc9c78407042e1c742e186df28b2147435c91f509de07740a243179eee054482a43098fa21a6217ec11d02ba1c2215cc2b90e25097e12f890e85ef082c928407b80f602da05cc62101710bbe02192ee81670fdc05942e986ee0b043c642e58092145c28a8312858f4c1c0f78004858b18d413f42c197761d0460342bd8e9a20e2154c79b22fe265a0e5c76903950a9639e873b12663afa131c043291d08863ee84e11d1d03ee23a92a081af296ca7180d71d9a088420a812b19364c5c12b831301f6112cab181ea81f7538c07d42578b9a5ce211bd419046d0886a71804108de42e43f19313023a07aa10ec04b0fda1aa49f093570342303206bc8a7049a0fac06b413f9c26365a09cc7e9027103ee94a813f087611bc07d81b525a103ee2b4811d2a26549c10c83b1146e335493a80fa82ff1ea41e7413f82fe1e1c94a843b043a195c1e6865d1aee1fb4184856924ce5a240ed813e843b05fc3c39295043a088485196888443229c0cf421d8f0e0ddc21d853f0c7e1b6cb44801b016e05947668e711c422f7434894d908d613ac59696490d9a3a5a0bfc46f1d522cc42839513110905d647186792205059e02181648257187c12b94e3284e04ac70980170d720b4a095c61f0c421b6c3ba8a22819f4dc499740c596aa295c5ad80d51695017e02f8a63019e0314110926900be57d2062cb8f018a2d5a06ac6d30e6a0e1496740c580be298c0628281067e2ddc4669277043a27441cd82c7068e03545b8803102ea2b7206ac55301065a1a062c05f14c60314067c33f16ed03165ca80d500822b741528b8f0a9e017caea8a63021a08744e8820306ee0e8c5b8819f078605c40b790af19be033c1968795189620ac0628b690dee0b0206acb9500822b7402f8a630d0e0e645ab405f82562b74131805f06ee03545c5812b15ba5b945c7821d13a21ccc15e405f82562b74b728b8f01aa2e2c10e89d100be2ddc0b38b950e6605fc018839128fd05fe09582b715b9059e09582a880bf017ca078b9480bf04ac56e96e5171e03545c58541043a27441058c8f0062212c46688f700be02da06ac12b15ba05fc0b3855d01a9059e0958add00822e541bb82c516ee067c0b342c586ee04ac56e96e5171e08744e883a116e21cd415ed47f056e00c20b3c12b15ba5b945c7821d00822e542a69303272e13cc3de84e9170d04ae10e89d103fa059c018812b16e20af45c7854f1096221c46642bd854a2ddc0b38229868200c2095c167006204ac152834116ed04ae0b380310da2044c0958b8709ea08744e881fd171e312c2a7884b0682233c4668b77116223dc2668f090902120c5ca8b8b057a246a0b3c16702562e1c28c8b8f09e608744e88229172a1f341ce8e810da60b145c5848509020af666a879f082e10949798b7e8453059c0958b870a322e3c2798ed705d1059e0958b870a322e3c279854f16e2044c1148d1516ed04ae0b38519006208744e881fd02ce0a945bb812b172a) (ReplayFast.packedGroup 6 0x3d8c8eb80bd1ed21a2c7a480f10f32017a05ecf69254621f4478868b04a639242cc8dbb1e9102b6013806181de00e47b48f4900361a4405b4027804e011e0568054804f009c0778145025605944748f492506037406b8902804f171c7b48f73004e3d8c8eb8047028a1aec7a4801b0d1e14f420686250bc216c2023d3d9004f011c7b980551ed23d2400d84431e2e009c14a84351ece48ac22b824a808f3dcc7b480611ec600dc7a4801b0d1e011c941861f016d011e2e3930d0382037414a8047137902b61888f7480c301847b740939eda3dbc2518f6a8123099c2f787991e91023e43f80f0810b0cf4114407ba6da5042035c015042e135c05b807b23a24974199940a804b2cb43678854803f4acc2d0859d256a538ca2a801d005e56dc03b84452a32007c01280850766025c4bd83b107a601ac0479689251e0fa410c93ea811f0c2c0c24087862244fa042d51929c60074017844500ee515495a92b30b3a007c01281b70bcd0096344801b004a06dc0478da9010a581c20e823d065a0ab492c40858036396c1d0931b0f560a345b692651529009600b801b019a01f41d980972abe004c1e98e412c922cb41288551061632f442a83470561007e95985a129c6551400e802f00ee1114a8c8041012e0dbc00f801d008200bc04b837f162e4acc2d094e300ee54640f1849f0525007e020837f162e112424f85610d864a3a00ec2171d9a0a7400f80dd2a323bac00e852129c64ad434491e9090e10f4433401d853a010410b811d01ba0a74775804107524ad434492b329c614840568981256e07dc10f802f2a32007c0428575061e01bcb33801d004a040a042c0411302385c92a84df02664a3a00fc29d1dd60374017829d25664ad434489090b3e08f412187410b36007a03dcbb308e22eb2012c21703020b4200ac0150b8e5a4400a8ecd023e538c0f180bd04a609a40438157090a52b49218169028a46c200acecd023e538c0f1807b017a0054129808702a200945b394270b6e52b447e800711022054132818b01260214048426584ca3b3403d8087023e05445b3829d0a0e085c75c80dd1302008c1ae8133203e0eb214ec0dd012602b492f83b284cb148410b8041023e01ec04381511d9a04745b34015833e005208fc11f0045058e0b190c0823f0c9c06e8507015a497a065c5b500420992043cecd00f6008c2908f8880f7135c03d406583fa05cc5784061898a015201cd4e300c2461401c95451fd900e608f916b21ee45c48b08061230a006c077803900fa00a406580650896021c237880d1e1e486444190c52ad6217422a8457053a459c8509345122e2f7a08fd0f700c2461421f843b1fda460400d811f1cea0152030d0f7003603c431f835d019900e6a719161017a00e48508f711d9a461403090f680730cac766918500723dc2195cf7101ba45848b88ecd230a103c20a80bd087a0cac22a835d1c450cae8d08e44807302f48b0832b248600fc8b385ed0072001c2de88fd10f2220c012863f22d6112422686290842024c20f851f08aa105493585690e9a0d743fd432b84a6067c87b430f9fde08ca148c01b21ca3f2c14890b285ff006c5b242939c2212c4264906a843b263c9de955e83b303c430f80f281230a4c0788090824f516426a40f181de1a92048c1270046005c10e83e50526105406e9007038e40240ec88552caa509c3a2809101e1076614980f3200e008c0e3900904d6049c00b821d07ca105420780dd003608f417f8b4308325954288809103b2036a17fc0f30526401c01181c7201209ac11e821d07ca103c2f685cd082a0bfc28893132a264a1c3be8d5e85ff008c2198127843a0f941498023082a103c06e80f300360c3c470850f024e265405b82c9065629a42e6826b04822c54943429385263eac17f900b043a051425f900285ff087414984c91f550a4e10e83e51e360a4c801814520163bbc2038ffb0f6e3eec40087551fc10a4e10e829305fe402a187c149091a3c6c0a88fab2016123c526830e891f05447d5821d07ca39d4229430f861e3fa2246cf1b02a2509c7d542ff81ee12948004293897a0876a718ff2840b03bc3314143877a0a4a09bc0810c864b8a094d4e30cb2103c08dc7690eea04ac3d88d95023503be43f93bf088a34dca7186570cbe197426b8d6b01de5aa428d85112a4e09ac20793450bda16c40948867087610940dd8b2f1e3e438a094d527088a197c26b93d7027639d417882ef0c2a4d7c33a8b2f028503be6b594e30cae197409b840f0bda012c07781288287126c1d783ad040904a6222861f04d6195c32f865d09ae538c119840f001617b42d8814302522cc4694821d23c60bfa094c3b3180e0a54a9440ef880e16c4077876e824f1f9400b86a88013049c094800889131ba40d74485807a42ac20390ac88fb1b34a78447ba4263efa1fcc50107f1061675f818488f33ecc1968e59175511965eb833f14f9114681d8f29248640ba227d17b0b46303a190c7d906422f5221cc4f5179910c62ce942288533b0c0f14427a9c6078a20dcee903c50c5e2ef85dd126e5b7a0f1c41b084e464c766802308363ddc21391930b9a113c011801708360c5cb6a819f03c63ddc21391930b9a094c00d84292c0e090411e9545162a49647f990cb0292018c5724429862e008c20d84272326006c68a84391329))))) (q (q (q (ReplayFast.packedGroup 6 0x5c5c0db83770d92143c18940b3803603bc31f80410cc6357c1e190a903820dac1bb92d11cea06e4263402d81de006c066802909e218fc28d85110b9a02cc1b883a5036e1f4437380d92dbe28dc33183c30d9a00b485492f7038100b600d863f002600b445b83772a250366776801b01af0dc41a0837e8167067c014851b01de006c06680b3091a152c242847701ae0104009854f01b21834120826a81b3005c016898908de1b448da402d81de00b424640d78b9a146c07796df146e198c6af87f1122a51e425740b3803600a428d951326261f8ca0c80ef146e5b7c1bb801b019a13c431f802d09c21abc2b3402d8b9a37bc73a86148053538c12b8029033e00b4755801b1ce2035c059803303d5035e00d84471b96035c26c40b3a34a07aa016d4e30052067c0958414805303bc01194e30052035c0168041146e0364059855d01b65a2497a81b51519036e0778041146e33ea059c0ef008228dcb6f83611b8e05d407f8a1b1a9a24d2016c0ef29c602cc21f844709b60d846e381751b32286c016821c8167008c077802901ae12b424a853509ca123ca71863f0166036c29f846f09622dac43688f71bfa1d9421086c90c423b6cb4440dba9c603bc2258dc70c66046c98b40b3804603bc06b84ad092a14d4272848f29c6102c05983611b8e286c35c818d01b502ce077863f0a7e11bc2588b6b10da23dc6fe8765025e1082014d4e30052041c0598dc7027f03bc2e486db0d72070a059c1070052538c077846f087628dc36d80b325d25a22083c02929c603bc083846f08761b6c0a69689082a03bc36d85c1294e0d9c9d3888d23ce15a40da8312820f538c1b04029a9c600a41b0824d08de0f32014c0d701de041c237843b146e11ac09f93ad240a4ba424c92e503be07b42ae82c505ea0ebc1d68028820f093407785c914360da411786b90c6607fc083443781de198cb65896e86d303bc36a8769031a10da0e5c66103960da22c5c0ef2145040e3c1804102060e64089942700a9161e35b8ebe8af341c42bc903881ab0354581422b877a027c1154583827a14449e488288af332a40114575ab3646e2030c4072d11005600a8060804b005401242bf802a0afa10ec015043915ce00a888a85f7005417d456d802a2cda1f7c01507dd0dbe00a836e8177005405d42a9802a0aa2172c01505c902ce00a80b2822b005408a4119802a04620a6c0150299159e00a96488a97005430b40d9802a03622a4c0150fa9150600a88548a6f005435a405b802a016a0c8c015032114d600a88508a5f00543554437802a10da295c01515e9078600a81e0898f0054263415f802a057a291c0151be5148600a88628577005415d4513802a4d42285c0150fed072600a81c88a0f005465844fd802a3bda27dc015274513be00a89fc89d700549e144e5802a2b22271c01517b90c4e00a831289c3005459644df802a1bfa26dc015162d0cc600a833089b3005491844d7802a270203bc01500ed135600a899289630054512428f802a0a3a256c0151369129600a9088894700544bd449f802a1ef2036c01500d9126e00a8e2c892b00545ae448f802a2f7a246c0152c0d122e00a8c5c890b00545a14471802a51ca22bc0152a51111600a95f888670054a6c4421802a539a04bc015012d107e00a89a6883300544e143e9802a272a1e1c01513d50e9600a89e4870b00544ca437f802a27721b8c01513d10cae00a89d8864f00544ed430f802a282a168c01513610ac600a89d6855b00544fc429d802a27c2143c01513e5099600a89de84a3005450f424b802a2832114c0151355087e00a8a34842f005451441f7802a28ca0f9c015142907a600a89ce838300544f141bd802a27da0dbc01513c1061600a89a4830300544cc4179802a26a20b4c0151479058e00a89fa82af00544d94133802a26f208fc0151321040e00a89ba81ef005450040e1802a27d206ec015133902f600a8a0e815f005450940ad802a285a054c015143101e600a8a2e80d700544d1401d9422005600e93fb002a02b410b80790a0e01ac5658fb307963b345a287910ab604742b6900d1b0205e2035c0a90dee18842e98de10dae01ac38c837129c639fa035c6f701524bc49598864802b02b405e850700f2005410b84d7065247a42bb8d5902c61f7436a84710dae35fc2a780af00d6208400d8393074a4c0a057c0af037902f60548507042e122a056c0ad002a085c26b85211d9a047402a91df1bad02b62838c068123024401c40a9a56a037203cc0dd043e038405496c107a6085c7d94077870a0f0a030c1f303d2044c1434047803e19ea014d4e300aa43cc25f90e8804f009c0238f490036067c30f80cc804f047c01c80271ec601847b980bd0052475c78b807709ae071c7a44027804e01847b94027804e3d7403c83051ee9024e221829480f3047c1298039008e009c7ae8f6900f23db438785ff11ce23c47a4801b247e3d9c05680f7086a024a056c30300a901e601c85b5006e047c12980471ed2100c7b285f911ce23c47a480f1003633842cb923f1e861d347b386dd2e36484403c8ea90b5e3562023cf69020602b47b4811f1e921a3c7b9812b008d047e0cf8f48815b3da473a8f730d1e3d22013cf69015a009c081c0390d223d22013c98d004d02b6013898d1e9203c40d14027804e00e40568f7329c6) (q (ReplayFast.packedGroup 6 0x46409d8323197a03d401981088233006c08d406f820e345400d819f0c3e01cc0378e7d0232150408dc05b065e0b245cc4119931a067c00b8269051101be0838eed2a2601bc02183b080df4b540cf810707a600a413486151d4a01bc14b41079f8e067c30f848d002e09a415a40cd8872375204ac3bb0911023610081fd0749022e23b846d297d012624180bc80330124066804701de28dc00c8cf7011624ac28d84b109be0474123408b808e022c28b8028811701240778a3719ee0064066831305f60f4c1d9401980325b940144019809203bc51b8cf7019a0064a6184b109be39d4123401981de012451b8cf706260334a71804705f614249fc856326c608541d587ab0f5205f48f48cff0032378404a92e505e64f12024c029278207740ed866108de022c3f085430aca538c0779545277e514c005800d001e07d447285571b6a0ea47569255011a0122045c0290ed2011c3f093bf28a60b84005926b0115040e07782e50051036e2c4844a81b33eccb7595c080f303bc03c40cd808e00a428a851700460f4c99e408b8252022a03cc1f51e1d012648a95350bb60c92023c049005100b623b8ee72df100a601680230052011c045802d01de5b7c06685c1080e1c5c98b93191abe01e421082530a26444c7ad9119217a0c6c6b68fdf05be4272066c0cd1db600b402394e3019a103c06c83f70052022c0778a37251e4b940078f4481b300b402394e3019a103c014808b01de127c12e8edb23424a3a066c5cd04d6538c066840f0052011c045802d29c646849d840cd81de011cb658d5f0052022c01694e32dbe01e41fb843726f6077c0f690d3019a1474375849d28464a3a066ce752dd5022e07785c9094d01e60a681fb045d011e01680290116538c23780cd008e020c03c8fd91f9e131426184ab1f463f7c7ea8ae9025101e602084db0232179c1698ae70251011e023846f005a538c0458041005201e422581190206179a03cc04701de07dc04580cd005a538c2378107015e3514439886907261254014863f082e03640c2851b0a22087c10b8927069601e40f4842504a219a434985ef0941036602380ef03ee022c066802d29c611bc08380af1a8a21cc41983930052043406c82510256495c03c40d9819a011c07781f7011600b4a71846f020e02bc6a28873113a0e4c24a863f0cd21a4c2f780d907da103a06cc65908ba0a1c0e5834d043d03360168023008e01040668b2108de00b4a71802901de12b409580d906d20d0459e40d9a9c60f0406d84dd0a1e14445108b0c808f11bc01694e30116010401484f101de011c06680d9095a046c23b8157025615b48be412b8082109478e84971bc6060cac680da823711bc02080ef1646046c1b483411681046e07794e301b6143c28888a8819b11bc01694e3020d011e01680410052033408c811b2172011a08dc02d008203340118029023211bca71808b09e203bc80685e705a6046c27240cd805a022c014846f29c60104278854f201a3f64041812b019a0374086811d206d04ae2a7820108de538c27880ef0c7e146c2888eed03e602f405685a32d6e092c46588bf0896105c21289270039041e3f193130199022e045802909e203bc05b83a50fae01040099315119622fc31f8201005a168c13294e308de041c22581190bce0b4c08dc369027d041e1d2854f082e10940e08927203a06dc240850f0a220fdc6a384fc811703bc05b802d011602ce23b8022811702cc01680230cc211bc01694e30052144428d80ef016e010427180db2172022c8fb40db8782179c749811928c502ce07780b7005a0364a718477016503660168022816711bc05980cd808242e462140b399ae2f42016c02901de006c0cf80cd005a02cc16e82c901b20104009810708ee153c06d841d2d72046a06dc0ef0036033406d873f0082004c2a7847705ba043408d8017003611e208dc04106da0474837410797a22e8c53b949101ff0cb45d940db81de006c06682c905ba067c06d8a7517422f3ca48832d1761036e27880ef00360334b7c88cb117e233c45c8041002611dc16e819f01b65d04246841d016a2f3428792ff2cbd036e00d80cd0fae004c1bb96b90c450366077801b019a02cc164802d005213c431f80d901b6147436d831306ee03fc2b38ba11752082c1b540ff8036067c31f92ff2cca006c10580ff020e0cec5d8836b1771041e5f8836b17fd03fe53e836b14e9036e0778a372dbe067c2e68ef30036033416e84f10a1e534406d9339047a4dec0ef92690a96142c0c88bcd179614dc5e788bb0cd21bbc2b740db81de006c06682c90c7e12342b38ba117523aa4105837706d5036607796df146e067c2e685b10c66005c014874301b21c5c28794d1125258dc2208d3110ce0c2c24640d981de5b7c51b85cd0b6242a400d802d0db608da059c01b074a00b41c2820701de03343eb8017033e00a427885cd0166004c086854f262a233493b80d901fe0ddc06d9657038103fe00d97411cea01541e4837e81b71cfc2e683770efa1e1c0cc82e102d6387429c8633101d036601484f101de006c06683a50fae00b41c282070166004c98a88cd11ee18fc3318d5f078618cc82c832701b207041fe8e6b19aa0ddc24e8dfd0a1e0dc206cc02909e203bc00d80cd074a1f5c98a88cd11ee232c45f802d070a043431f923b050a) (ReplayFast.packedGroup 6 0x13c40b2903b02a2054c40187f5042e54dc92785d5213609a41a4805d14bd085e26884d3225640ec24e8215860643920ffc3ed09e217bc20941fba20e12fc81d41f5a20e40ec01584c9227e051489d8a7f07cd07b625f910683d73a4c97a86f9076907a60a28a5a83cf004445240df80a2037a0f2c7c5024e0054b8d41e18da20c1c1ab41d98106034a0d0c0dd07d2135419b86f702c5066e1d98c07004d05b60d091f082c30d7c17c82271fde08b4a488908820f004439340f98f921b9c1c3810712325c5c45a86851531019e03380f92999002618c824f1ac2002442240f9813e03e20a1c03d011103e60b8816d01f1022631580630042016472b8803100e486441f808905d625920a0d4e3114d04d6008856a81fb0fb45af40b58b620bc48ce40af80221f74af040a785fe408c26489ec809300443ee8789285e066a01bc11d004614bc2bc4015802a00443ee8221054a571c0144015802a01040cf80110256146c2878d8f023a3e4429940158022011c6c7942f0e41004636b8233005e00dc36a86d7002a1c5400885a50a4a0062008c011006e00bc22940158022011c22940118daa1b5c0088015014e1b5c28d929902c90056053819f002a1e14020811d00aa375c0248022814f00543c0878500821884421811d00aa0d746eb4049823a015424d84770ac20d4a00ac0150f0a323c36a86d7026a4c7496585250082250c2b08535037100562b0814300920504020814d022203f436a86d7026a4c7496585250cca1e1429f86c90e0a1d34053838f07320e0c27280af0b02233c46588b91162225c45f8343065a133c2668481002a305c6048c01181e104469f841707da33546a38c13016a304200ac4810b02232c44b811d013e0584164801508e231ac22d943307da105c6a38cd52621058604f858111a247f4465927f121e52fc040938b2cea02da057c74d0d92010429f81350dae1b5429292cb263a03f40a08049014e0e3c58984e5022204742ad86070aee02bc1188c72815f156c63d848320d5029e0a684ad03d235a40888581119e232c46888b1112e47f4267833f16362c8c57e844f1c02511c513858e8093050407e86d50dae04d498e92cb0a4a199429f80410d92050c024833f02ad01260a68111071e02bc0f984e503c20a7412587d70b020cb405388cf1196058c71f88b1112e0fb426684590902105c66a8d47009200720a0c0410282047c1cc83848283158407e86d50dae04d498e92cb0a4a199429f80410e0a137c0a08a4f14a2290c525820b0b021f5c2008d551462027c1648e3f24c6008497185b52719050607e86d50dae04d498e92cb0a4a1e141c181411566252c4a68a85153e046455a414187321b5436b8135263a02dc1cc86d50dae04d49658a690a7e1b5436b813507324c7429284df01fa19943828a77059202840fe87d7258a10046aa943b271a38fc2da8e0c81fb15840ec838307320e3c020814302be1b5436b8135263a4b2c29287850a7e139407e81e5155103f60ec838f028618bc27880410daa1b5c09a87850a022c4c0b08b7508fe03f40a0863928fa5afc27341e5954e0374541894712922a743eb81e683b3050c27880410daa1b5c09a931d259614943b587850a7e35a40b08561095a07940f58a49127624f408f8a4f14860e3437681d883d714040f4c33f164107965288501167505861298a5a82871e1475441358f0a04d43ee83ce826b010459586d70ed61f7436c941b0dea24a467487810f0a1b540208bbb01fa09b431e827b08c6152409a839913724b9c19481e503b6058209ac013173a22ec1bf852b17562f345e7809f026a05cc1578143118232b20f3c6b10b09004698e82b90021076602083c70afa00a43ee81d90a02079c9cb853f2d75079e1bc838f148d0766020926106f20e3c19f8a4682131eec0844169999605a20e8c11107f1072e341832081df03bc70141c78a2249d20e1c0ef062d06e60ec82be832703bc98b418d804a1072078c59f01e106160778d5e830703bca53417581de4e9a0a6c149055104fe0778a36825f03bc787412b925600a2094c9170051046e0148a588233289c41b41098f561eca083c7c903a103d637d82c281e316ac2af40738a0e067a037d4e3071100960c980f1003601bc0398eed033e0094135823d2b8101ce03780732a26121407a96e5180e145c904870c81eb01cca898191090a1b3c037801b0a9613fc07a8043041e036207ac1910036004c603852b05da071c01c4073820e01cc27880f4820f0f4c9c24073803600940cf80730a962fdca488e1a80e701cc07ac025002e05948f3803300860acc1d983b104f2481a039c0f500e60ddc012806f033e006c908826b283208f400f805b041615640e38fe281eb006c012819f03222ffca48832f177101ce29f801b0aa2004c00f81ba804b03d41e9801b2a4e02dc2b38eed2a260ddc68a807309e2041c009808d09c23fdc46688f70aa215040128c9725a6071c347831e820f03d468a95270a82006c05b8043197a046207ac48d01e301bc078407380de005c0cf8073043608641078029091a0aec275831d00de05941d99427180e1c32039c06f033e479c95c816504d6182421887be80df5cec08393130f523bb4a89801700de01cc15981e703da18541778033076223641ba4073833e187c083801b00e634542a093130f56))) (q (ReplayFast.packedGroup 6 0x4438d805d24ce4c6c75481db0ba23f14116800d02f20ec202ec14300ea05f449285d10e360514a2b823304d60034b3389290f8a18ec02e940682fb1c6c00881451f8a0eac0069457076605f40bcc26b0ba2088c560971b06ca599c3e241438036000403a94e30a3603a400740a7854e09fa03ac01b1ad601d4a13816502f2050c81a40759ad6263400d816502f23f0a007c63f00ea09640538075001e130c0c88a4d04d1029e31f8075001e029c00d80231db221ec3fc82670e1646da0c8c01b1fb2064414c90f4814f006c61d8191007101d6007801b0c7e4a3c053807509923ca431f8fa1004615e4316819588aa388a03ac01b00ea40bc7a58023032a1a2c0a8826484d3006c14142598036461c0c8c03304b1003e00d863f02f244d40c8800f00664a3c2f3844d081e1374858419180363f7c14c90fb0322096652695310781064600d802a82f309a42e394e3003606440bc942304b10a0e78a8299004d09a6a7184f10829096647a8004832305e4278801b284e515c7d180470002538c9f38f29205e16f41f388811016105400d8269196e40620bcc179020a13c4a71801b2d1105e605a84a9097e174400d94e30dc21ae487f4143820a02d400d94e30c9e088c181817881df1f8421740b5816a041400d80ef024f0c4401540efa9c6546407787852a5903bea8c8011016a010400d9741061a115c90583ca816b010408e81910022010400d9519016a54f407790b907ea0f2a05ac1910ba208cc006951928ae050c8118055291a1de417087790ba208cc006801128b2049c1419667074602d48f44191803600ac33d94e307f6007c00581612045050e00d8001053254647d1408982860a8a004c4770fae342446888fb23fa232c430927f11ae05cc2a2820b077a19ac04f822b05464ab412c840124c652f4962803b0bb2018c04085b5001202220b4d4e329864fe40c896e50082158cb558509004605a46b2804105763a4c36e83c085770b4cb7485e682d305a414b834d03da08a423a8ab6852f078c7dc80a883230f4c020819084bb02dc15884771745079605b8bd106fe5cdc23b854f179659d49bd885a825301e408481a31f1204a429f8443087a103c1f680ab20e200940d1801b02a206341c283d3059229dc53492a508d6232c8e08a708253042403c81a31f12538c22480ab06de41c40a8818d003e4b42084d2b504a6042203cc12b0252097403c81e484bb00a41e9858926c615842c583b3020504a601483d30036067c143818d04d608f46d64079a9c6094c2e6826b021200a420781292c6a17b422580790c6645dc1ee9287040a434c39d87e1059d0796a7180290162103c0948079209502c612e80b082135514a7180ab021240bca8c84c0821304240f280ab2a320a5c76c887b0ff217fc385802a852f3ca41888f5a83cb02ac81c83112a3244f2084c001005e02ac01185790d160c447e2913c8163008c135805f1f2202c49ae916d015600043458074816309ac7c8805f00460424000868b220a16f4058410984d64efa058cf571fb60e5484c408f887a10d42ad876b0eee1e143c0801107b6023c0a2810928ba02c4ba086b9081a117c14b9593250e24948a18fb2811f023c00894590ab61ddc3c285d103ca08cc22f8ac4811f10d42074037811e00da15cc08f07dd017e047805e822b023c08a41a3811e068a08bc08f022d02de04780b6831b023c0c64191811e0642157c08f06910aa604783f0854b023c2914073811e01ca14ec08f09f505a60478168852f023c2f24293811e137a145c08f0f2d0a26047848e850f023c2464285811e121213cc08f279509b6047843284cb023c20f4257811e305a128c08f151509060478c1e8463023c61241f7811e07da0f9c08f03e508be0478b22844f023c6444221811e2a5a10fc08f14a108760478c7c8437023c61840f7811e03da070c08f01c1085e0478b04842b023c56141ff811e30120fdc08f155107d60478c7483db023c56841e3811e322a0e1c08f1851063e345800082472cac0098bd507060e745e38d5d17fd002e07a802b005255142e68047003219ec1fd83d302c2514c00593be81eb014c09182690eaa4a3a029c3fb005719ec02994e301ea078c01580010052514caa285cd277e011c00c83d30017002c007826b26f6242414585db0c66036c48a402b83c60b9c07a837729c64424029913d0b72001400f90bd0c5618fc884802b1fbe27b40e1806307aa14f46cd8735031e0d6c8f592c083c7178c00241c3a21200ac7ef811319d503d600281610bc5014e0918f5b29c64424002825304d219ec344909d02a20c0c01e835701ea014c4d7800080a744647ad85c7000a006422a9413217a55ac44a880b159a014a07acf5b213a00f42e381e3000200a40e1863307a6064c6fc89092a1616c407a8acd0ae5078e7ad89af221105e686c90df096640aa0a9c08f116504ce0f193eb0525021e047808716460b5c099408785b60b640ab405d848216c2000c00100ba0754872405d80ba0c1489f405da84e000681d8f5900ba44cc000826722760514043400180ba44cca71903b1eb205440fa888110160004188913f0ba24acc32a405d83f60174888840522761c3c7ac84f102ca40ec0a881530e4e041c111821482a73d6481d81790976254c32a405da07607b4774808f03fe44ec7ac803f07da) (q (ReplayFast.packedGroup 6 0x3bcaaa806b03c24dd49dc847c81df157424b40a38e0a1b7400281050afa028c19780ca81bb13fc10596f9245a07b2065c18104422a6c2a68abb14d5028e6a3922f07ee100c20382930265001627f86d1019600140e4884b119e232c4588897099a0cbc24080a301de0d0406e40ef86822a440fd8701028e351c1f68d3f295e2a8205dc3411559028e38280a3000a115c27f857d0a3a1b4436e834103f611dc8d940058da21c1405186dd0afa00a427f80bb04ca08a4002851d239a191c1c24005814602ec11480cb0da21c1436e800509fe1f4c222826501de15fc46688d111ee23ec07dc75f070903be380857d05260fdc01991388177032c27f857d0da2082c42588cf1162133419784810176088407d82930a4e028c05d81ed0da21c1436e80050afa14740778a4d0e4903ee36880cb01461c1436e8005023a46d40d9930881df1c1405186dd0afa03ea05dc0cb065e03bc55d8a6b019611dc36884ff0416212c46788b1099a120446588970e0a028c36e80051b4e04742be91b52366147438081471a8e0694a5783ed017634fc1a2949114b903be23b86d109fe032c105884b119e22c42668481065e232c44b870501461b74002811d0afa2a6c8da81b501de03ee28e83f281df1c040a38d47295e236a065c6d1014613fc2a6822903da0cbc54d8341155a29f400d8a270f4a2a3c2fa949114cd028e04784ff0da21c14020832f148a0f2c10f811f0026006c51387a5148617d4a488a3e811f13fc3e9857d0da21c140c581130402153c7fa811d000a2e1446686dd07ca49dc0518293011e41fc28e81452615023e04782010afa00a42ad844d00fa065c0b9806b08ee0852051c6dd0226062c08e82bd005241bc8398785011e3cbc130888f20cd01c6b58800b0dba0b1a001c20b06961f5c9528d5500e2490446588d111a6028c1be833524fe23ec00140b5859219ac42b88ff121e1a6411a85ef04d5026e32080710fae20f441d880b0ffe02d4a6782f70136368205ad2a511a223ec8fe88cb112e082c04082491a7e3facac180fa814b004424340a38cd6232c468927f23fa23ec48788771dba032c34b4073802a0e9c00940038fae19ac76e917b0be61c1c00186270ca223b490c920300e609dc00380a327b60a8a039c2a1053e029411d40718be2199ca7a401989060062033c01129a9018e487803d00c600840334055920a244c913868b1f5d006645a88bf1dfd002e69d850929c615840058453089201c400c93c103be076c69d8565276a1f8407784db002205143b6958d016a45dc2bd80730211002e00c950b29c64ed43f085650ee21e0c08e80a729ba0a740054019802a542c69d8561276a1f842b2811d0206015400c85b30f2250e4511857904f1006600a866105d22eec1608019073e1b7a081d50b0aca0034b5c40838226469a034c0ad044e35942aa8c6d08ea19a40418c8d025e01a40b5853b082e049a034c0ad07ae2aac101810318b2020c1138d6518da19a40508475077201a47f88e87113204b493b8c770362050c6464069825e02b41eb8aab010632346b28c6d0206316428f8987130a089c20b95a9164a28ec05084750cd20b5410187350f96154c0869059284a4da47e486410c861b2c415883100d2409c44b88fb0592507c34c4143964a28ec9b4412f8f520f5c5558083191a3594636810318b204bc63b85092c8504be3d480ad014204b4056820307724d8c5928553021a05c42dd8ee28107159459280ad03fa089c6b28c6d014211d41428bd50106034c40b88971fe2105c3a34103815a089c3a581891aca1554636853b08ea028420b8ff1113e207c0818565164a0a145ea81fd03b1040e1138d6518da02b40c4874b0aaa14ec20b8ff1112e23e4334847502063232093cff1112e23e4081cd4b17a902d6a2c92210db9029e0068fb28123003402e80b680eb003405b405d8d22063a01cc521016e129423b832d14ed009e02182ca8033172400c867f0bf9003e2989585216216ac3ac400d807200340558027020a003a02bc0ab08a500e6006801b284e07541df40279cea00360068027007205940a280788073009c00680b50b15009e00685cd0036538c014803900ae02d4023813f040a18cc00c8027080e329202bc1650a1a415a01cc00d02060034023802907a6173428b80b5025e05d47804027801a01e4023400d801a007c00d867b2a32003600d800100ba00340488027014e09a40a88039061a3f3201cc01b000209a402b8299007216d400d800104d201d42018295251a461a013c01b00020174048800d024e009c14c8f14804f009c093c01b0002015c09380390b6a51a40a7412780ae006c0008c3b0b6a073c0a740918036015414c8fa280af476c048400d80ba003403a801b0002101c2049063230e16f413480a707ce220440582af080e424c011805702a2204c359825b1f6d029e00d8fd1053243aa02ec0a700ba049a053d02302c2006c02e83fb0009003e00680750036003c15785c728463ca412a9019007a3ca4316840908a1003e007942700b9003e03a801b0002538c007814328464fb40ea815b02ba010c2cf8e4715d6029c4f683050521050e00d800129c6003c0a493e3205e40e479482670c5a4a32093c01b020a049a02ec00d0036174495894e32d660b4a02bc2af080e0954316909300ad003603a8143028a) (ReplayFast.packedGroup 6 0x2027c5ef00f20172026c0b70786013c035400f801e002c00680b70a2a145c026807900c205a49fc82850d9a1b742ba40618016028a026c00f033e013428a851700160034204806108a6158c05140618c32102402685150a12002c0c1813f0326061406d947919a62452007c04d0a2a142428b800b001a01840a28409080e2634a7285e7251e003c2aa8499027e1132030c02300f202441e98fdb096e1362026c129003e145495788050099013e0db837101de0702026c085003100761dd86ef035d0066006837f0032003400e80f2807f1f5c041401d88ee02da00cc019001a2f4200cc00b003207cc0f1803f043a1ccc00e96e526ce08bc3e380d2803b006400581e3007e087439981f3023207ec028801d298608bc0eb81f5195e1204b0588c7106a0f7a01fc55527de479400ec28b0033002c08c80a9007e07c46b280192dca4d9c28b85190f5a007416d804d18fe31c436684f52185013600c93ef0a7e1464b72803f03e202a43e58119009a2c7459286e709ea120c2fa86cd009d01360548733023200fc0f88d6500325b9428c93670f5a019400ec7cb017a007405681570dce13d407c85f50d9a2a6200cc03f1aca07c405487cb02320064026801d00d602b4a61815700c206847cd404d823202a401f81f11aca00643e5804d154a2aac39994c306f60424524404d809a046402884f7023202a401f81f11aca00640cf8069001a2f52034c5151ea5013608c80a9007e07c46b28019033e1f2c63b8aa318e21f9c28a812b29864794b6c8051163a077c030804d03724ddc11f8435080a11a2026c67f08d62af421a804c80331c148b48019069e2a8a00cc6cd0bea1f2c373834f0e222a94482854700310186364828e807f018428485170a2a13c40548119010e00fc6328c771cda2a8a01fc03f18da01a463f8aab08ea1ccc2a380511f0e075c2b18b24807f0b6c3e585f5069e1b9c3668aa10e2211d401f4087801a0dfa030c19f00c202a408c80a118ca5aac58d87cb010e31b42fa834f0dce13d43668aa10e224fbc486855510d248ec6334087ad562c6c12587050a32021c55080df18cd028601180612d5602a43e5811908ea055c0508087015a007428c873302e6057c72540a18aa602f43e585f50dce13d43668711121a21a491d801d0aaa44ba030d6ab01521f2c0308087014231fc0568b250e66034e0fe810881430184043819f2d5602a43e581190a325b6437a815f03ba13b41f680a10e6603cc069847502122c6a069c73302be1f2c0848156814300746338aa508ea01445af408784de01a2030c11901521f2c06980a12c861ea42aa93ef0e0a011cb55800b01ce39a40a383ff01fa10b421580870926061c1e2841503d20182050c01d0142319a07ec0470aaa590c22487a907d6263a073c0d301521f2c08c80e7014203f40b140a185b6028207ec3390231039e6338c370aaa0cec9f78aa081a7034c05496ab1636092c8b98bca81a7067c05481192d561f2c05080d3117e244c00584d708f9034eb55815701521c14b058481245e0cc2050c5f5008e5aac23a80a108360c2415583e511fe105c226881d113a01f469f80d307da08340af40a980160464054848b01ce5b949f793670a2e1464593853f0aaa1eac6468c8102e603f463c81f1257e0ed4637829709020fb4050852d1fd503f600580fd052e03ca07ec00b0232122c0738519191a13d437385f527de155464093670f5a1f1cb728b2701f22414ab340f9890613d445a88bf2c56249c1f6841708cd039e00580a9155a080c02880e7191a1f9c28a94c32db2590c59381dd190203e463c84f7025a075c08684830f3a208a07cc00b015207c468f8c6f052e03f2073c00b01cd03be36680f8810f046404380ef05490436096810d09ee0562073c34f155902fe05f824f0296039c4794119801a2d32084c1731c95040e28296f880735b145374037a9c6003401b8039014f18847d94039828a067c9b080f4806f003425c80a7001a02dc00580290022174c01c803681f70e8c00a40ef823a039608982bc81bb39aca498462807f0d8c485403b9cae00ec01f9732819700bc6c6406d88ee545a017c01f25a2128c017806d02fe0dca05dc06b127624f405d8a4e81471b7411b408f884a0fdc07888ef08ce124429280e52c2d01be24d8af280d700341c240058da21c14002806b011e01bc24e830300821b741ab406f811e1c142be806b0a3a001408280410dba01ba047c005011e13fc3e9811f043e0d0423b96f91b02234c1a288c903de524405a8a4280d7023c27f80a300d6047c10f96f91196225c1978a450e02051c6a383ed1a7e52bc525406b808201aa051c06b008201ac002808f068236041978a451a5615f4014881b1aba156c303406b811e1b4403580dd119a234447b88fb0146295410f84770ebe004a05dc1191485028e05180cb2aaa49940028105017615741ac40bb81de1c1436884ff000a1b74051806b01ba233c06595551162120407d84cb0a9a02ea07dc57d052604142eb855d236903be1fb80ef01f5032e1979233019503ee1978a21019501ae05187050dba001408286d10452040c46688d111ee23ec035810904ca15f414980fa8213023c077811e80d70994aaa806b03c211f2081c2290a9a023c08f82650146120438286dd000a041427f87d30afa3c2c2bf81c50526)))) (q (q (ReplayFast.packedGroup 6 0x212025d6c910f20c5407180ec802b0054024c00500f50056754800f80f2020c0074005867e0014024800b242e0d04005801500ea0f1c02881bd160e13ac6198209009630846b2805d1855012e3ec96ed10e223ec439889d103a082423a8901170634fc95081370095012600a8341001f30b404b808c800b005403b96e5000a01040468c2e800b5b9400a83c7000a003a00ac01500a2050402640158092013c00a84f10a2a146c04d80750d820e4419f8a8e8093012415b833f00d501260278015055a0b441cb804900dd013e036804f01220034a618ba28123013c048808706ee01d43ec82dd2dda21b447b8051009a027428a86d329e208243f3869b0142590c58087e726ce1454b21804f0122021c03a82dd041201741998a8681432be4b21805d18050276027804901370cfc544404f86ee01440268621025601d403692410d8214fc2a6854f09e214040f38a8f056e2c22024c0511086013201fc049001a29a468a809b00920034534803f011a52845d1403f94d2002c955940f00260ddc5d180b704ba05c401f4049809e021c0248091801601e2024c075029202443eb857d0052026c028804d0c42027402481070a7e13c4006816f00e50276043804f801a013c04e8ba3042649a4002409d8136013c0a680d5013601d43e58e64809f01d4b58804f013a191cb568503173e03bc4448ba0813b1f2c04d905927f2021204dc00d1735025e036821b012e30640208b070a9e0e3c92040979dda0246294804f0107020c046c005010f00345d44083868e020a042c00d0025020e3f1931300ed0016002806d801a0ac2002c005009f00345d34005809e0014294404f800a013c03688ac80f700345ce406d8086083cb75400580da013c002807500a202140a4820b0f9a11dc03d80832df24e342d188cf119a23443cf88b911ee47f447d8695010e01f4a5f80d1013a030c02c82ef100604f400687f517322e7c6e093dc810f098c0dd83770ec502162788166810701ec323832f173101ee0218cbc800b0d1c0024077801a29a2036c02500360d1c534404f809e2c1c03d820b00da01dc366854d010648343738aff038e0d1c52140838a9a1b3427f88cd11ee085c2be868d1f5e156439a837715f6544c1a380ba80f702cc10b4077842e11dcae287731486071c57f406d95fa085c97583b708ee082c3e684ff0d9a48b42a686c108f61e9446587070ea61a140d5404f8106021403682570c36013c03b406d810a020cb988c1908ee25e42a8897704161d341ce83470d9e59bc03d806d0c861cbc04d8411181e109436e91ac810b020c059821b068e0944197806903fd020e0d1855108ee4a9446688f70da60e742a887cd26921d84346879d003630f45d3406d84ae01b4609407788ee01da028c25300a101e60068ba280ef11cc1204069a4b6001c65e40578416081c035405180ae01340cf8069001a0ac40288a69294209740114069801a01a45d3819f00ee2e8c0058ba90dba1b347ad4077801a02dc06082b080d3003402b804d1a2a0d0c534405780320cf4026404fa10a21cc4698551072e4c0c0708209050201742798251038613a4118404d801a2d1a025c669112500d607a80018812296c0258165006a00940268621000210142e285ef001a008c05b801304da0a2404682391cf2074c90385af03ca0cd4252404b809a102452d8621000210142e2804f001a0a2473c81d307d6025c2d78e710095013e1f28426809b102452d862100020f940b3804d009e10a40aa404f801a29dc0028a7a809b003405b80410812059c52d8621000210142e285ef051253941f58e7901e2074c108825d1ce2108c2d7866b009a0ae451596648003102494a800b008e1014006804f0002015c1e1837f2d56004c295805d0382590c2aa87e71b925c9c0df80771c550176842887310d220cc1cb85530e66069c76784b507c1015e20496ab00ae013c011800d016e11d4204840500f201a4ba596d90a32110c0ee8dd51a3e017453884f717b10176204840500b901a60348be080f3003400980b708ea002c0348be3072e154c366834d0ef629c47138bda80d3040402ec43508d2119c0ef951e80af013c011800d016e11d42049295080a00645e58621020207c45ea84430199013e2049295033e188414283470319012e6ea84fc806729b41c58a7c801f30541a08c2c800f00cc1e98007001e0a1a019c0332846391c9f64033a9c61edc20787b700520754a1380ab00660034201804b0bda114c226804f008606d40d685a915de1184144404f880604740908c2708c20bf2003c0071cea538c02b4007800e145428b898d009e0f4c0558fdb096e115a027c007004639d402e83d30a2e14540a94007931a003401480010156075401180b1000e013c2da807907ca01a4207887b10fa012c3fc88f10b2e19342cc85f70bf61b34129935b02da3d6c566819480f300a4000800d00f23c547e78403086a099c7e883d91fa501e60148001001a01e47a58403086a3d343ab8f4e80f300a400085b5009e14fc0068021118a032403c90db086a436203cc1f709e20c0408a930301ee07cc9198e311be21472003c0290156008c4c68001001a3d5c7ed8021096e001c8828403086a443c70c9116800f02ac7ed8f57001a16f408780070d660d0ca564069ad9223f478a406597ee082c1b84061850e) (q (ReplayFast.packedGroup 6 0x91a00dc34717ed002e5fc80431765000600e801b005a5b9400583b3180e0094a7190e9000243cc25e920921f500b6000801b2e7600b4006801b0002059c009816500520094a139131024609b45ea8bf70a9e4e5a016c01b000222f200ac0e91a690006006801b004a0524129803104d6146c00080152b81006e019802d0036029a019c02d0066006c1358015007100b600680a7005900c60038034805b00b400681411f6500b60068fb302561454a718037000e09ac006803908ca1bdc00a8243048a1b4c01595190e361744111971b007600b42c387c502f6046c6e18031059900e601c833f2c1d00de0208036806b051401a40438022180a01fc1130a9e06740e680c70c1d002614d800880030a6c000403d8536045a01dc29b055100ce14d828680630a6c6624005a9220012017c2b5000900b614d8722804309ec00240198566001200ac23d0009003e1af82f88013004c085800e8007000c00c8021001a004c00480c527da032a001c009000600345ad40038006003420c400380420024001805f001a2d549e88d8b00be4a9446688f7119e22c442f84770316033c9a9810b0029008600c92af00420064b58800900e22ef49838a4d033e00aa010c0191a72067cb588009000e4c1c36e802a8033006400140098006002400cc33f003100260058009001a2d52004c00d0012010400580290132206c5a540098082003402f87d7000622840094003801a295a000c00f001a0014143807500021d3400580410052004c010801912aa255c20c8b55001211dc5a9873f015e00c42a780028043000409a8001001e0084143800d001613c45f4800b00460a2404783e30b060fdc0f54021801e01d400681cb00020014010802701ad0086006800b17a20d045fb4001801e00340108000804f11dc01396f88043083c15b804301b100060078075050e003400280130a56066c60383b3005a00044b1837f12c200845e893670fce45140224001800a003c03a866b050e0034842886b24fe00bc01480610c860004487803d1d3a538c874400180520e94946861b21d200048ef402f8cd615f428b802f121e4de47648022805f011c11a94e3148100b600783b3180e003400280750cd60a1c5eb83c30fb25bb4435927f121e08d40168517008e290404993ee805b003c03a800d07862f5c5fc8d852481009e46980b4803b003425c400f800a003c00e805f001a2d5452b895512ae106468a8031004e00bc5ad40279a2a00c40068f0900820e045a596010025007600e8eed003a003c002800d00ea01ac16487e3005229dc49f8941004e29ec0398067001229d2013c06b00ea29dc4a0893f005a01042a78012803b003c002802700d601d400e800d14ee29f449f894114f600be2a6802d8cd60b24741803f1aa900861648551005a0e2c010401d800a009c00780b9005e00341bb870500ea01ac5398a7714fa24fc4a08057005a004c1d08a6d0e6a153423b87d70cd60b247418401254a59d432188cb11a649fc00e825e805b11dc3eb82c9013e0ef42a88fd70042100401682f6805f1fa403a800500d60b2404f800f077a0f449a581f9001a004c53b8a7d127e25043eb84770aa21bb4b97802108020bdc019802d919605c4040807f017e4ca2013cd1500ea003c013800d17ee01a470d4027804e0d440e38025000a00ec006802d09e2059c009855100420dc427c81b6804319ac04f8e830802355495286410042232c93f82a3054200f4964880900b100b61a88005004a00bc04f820b08ee5be40458103005a45ec465862b2592008493f884d12420a8a017c02f038e012402583a1000e0394009404b836e098c06e80131d020702024d25b00b500ee0e38025001a0d445f58bff078613e404f820b08ee28c4045810322f616d431588492591009e002866b038e009400783bd00921f5c013804b001a2fac4b98bff12ea0f0c37384f9013e082c23b87730116040c01688cb04e200840d5803b06aa04c4127404b98c62f24187839b18c1009e002800f00921f5c33581c7004a0ef4013800d12ba2efc4af8327178e13e43b9809f041611dc04586e7119645ec0d58751007d009e002800d0096071c027801300860bbc97e80510a7e1874013405197d21cd43eb866b00ba082c032832b00a2025436682e311a6015477d405d85de04943eb866b004a3c2c46588d724fe0b8c028809f0116040c200822b00fa0894139806302ee06ec2ae896680a313bc1b8404f80961f5c33581c7040215441c58171009e05940828199265220ac23b826d09de0b8a027c4f12832364a025c21902765bac92d82ef020a13c400680131b0a3fdc10080ea809319ac0e3804902760bbc00680131b0a2fe45fb8bc317ca1b343e58570809300349c9403f813e19ac95292c50802232c2da85f124fe218404492ac801f003400287ef2d62002c94a888929424d8c28483bd016e29f453a8a7b002629cc3e888aa800b0014024800f001a5284534400f800a002c0438149000a012401f87ef2d62002c36e824723da0472002c005001e01ea00ac5010da607442ca832d202e133c397804a801f005401f83a3010e003c68a804f002a00fc1d0837700f229a4521825127ca01aa027c03f002a0e841a8837700f20534026c7cd0a9a044414085010da607442ca88cf119a52ac5c2832d10be49dc397804b2d0e) (ReplayFast.packedGroup 4 0x1f8c3d687c72a26009427880070016009c30a80050032003c9088052801700040068007001234540128bf917ee1b3c908802a8013003400490c90007000413e8002801300340048e7100ea0004006800900361f5c013801e801301d40068001001249a40ef800b002a005c164802f000a0044006832d177209d40834015801a002c0048015002329f4008824c802b0054005c0750002003400587d71cb6004c00484f1004e5be400288cd24ee007453e80fb215e29b200ec0010fd20f3c1bb800d00021fa4014832d1cc22ee40338bb0801700340008075001229dc5fc8011065a2ecc00587f3000a0b240184009801a0004004801d003f0014146401d80ea0034004801b0f9639c4013401b801a006c53b4009800201d400680090f961d3472d87e91d5249a400983b103be1ed400e84771fae234c05a801f002e006436c80210de224cc85b8138803f00740598074803b000400f80050039007e03a800d14ee00241648015802a368a004c00d00020024002828d0002003403a80070012001400e820b09e211dc9b788cd24ee1d340148e5b1d52004c1d88377003e008c00b8653007d007600680ff14ed0026006807509e21f2c0138a77003601d4000800d0f9613c4013874d14ee538c00382531cb61fa47548009003e361408d8f33007a))) (q (ReplayFast.packedGroup 2 0x1ac7548377074a015c1e183b106a20132002c007000a296a003c0050012000400680071a2a32f4497400580020034004800b002a001468a927517d1001603a800126261f1c012800f004e0c1400281651982438200ac001001a002468a8bf71c3600460348000801f00949049134801701d400080092626) (q (ReplayFast.packedGroup 1 0xe006800500d6000c1a383708007000c00380750002003472d80130fd2001403583a50fae00a405280fb0a7e0c9c0d4816e800f00040068e5b000a) (ReplayFast.packedGroup 0 0x183d30001000e000800d000a000c68a801100b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38561 : (runProg 6 (evenMask 217) (s38561,get4 s38561 0) p38561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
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
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h42 h68 h82 h86 h88 h90 h100 h102 h104 h106
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z7016 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4835,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z5432,Z1817,Z1817⟩,⟨(R Z2673 u36 36),(R Z6384 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z258,Z3641,Z7165,Z258⟩,⟨(R (R Z1072 u81 81) u86 86),Z4954,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2083,Z5746,Z2083,Z2083⟩,⟨Z2855,Z6587,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3832,(R Z7526 u88 88),(R u65 Z452 65)⟩,⟨(R u28 (R u26 Z1289 26) 28),Z5097,(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨(R u42 Z2255 42),(R Z6008 u68 68),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3063 127),Z6702,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4540,Z7727,(R u79 Z656 79)⟩,⟨(R u26 Z1505 26),Z5290,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2476,Z6136,Z2476,Z2476⟩,⟨Z3220,(R Z6855 u68 68),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3408,Z7067,(R u1 Z36 1)⟩,⟨(R u79 Z794 79),Z4880,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z5486,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u100 Z2693 100),Z6430,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3689,Z7350,(R u15 Z309 15)⟩,⟨Z1153,Z5004,Z1153,Z1153⟩,⟨Z2135,Z5832,Z2135,Z2135⟩,⟨(R Z2906 u104 104),Z6618,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3881,(R (R Z7549 u88 88) u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1389 u92 92),Z5144,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2300,Z6032,Z2300,Z2300⟩,⟨Z3118,(R Z6728 u68 68),Z3118,Z3118⟩⟩,⟨⟨Z702,Z4745,Z7762,Z702⟩,⟨Z1529,(R Z5322 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6166,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),Z6886,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,Z7118,(R u1 Z104 1)⟩,⟨Z950,(R Z4905 u86 86),Z950,Z950⟩,⟨(R u102 Z1967 102),Z5628,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2755,Z6532,Z2755,Z2755⟩⟩,⟨⟨Z357,Z3735,Z7434,Z357⟩,⟨Z1188,Z5047,Z1188,Z1188⟩,⟨(R u42 Z2152 42),Z5867,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2955 113),(R Z6647 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4059 u86 86),Z7578,(R u79 Z551 79)⟩,⟨(R u28 (R u26 Z1407 26) 28),Z5190,(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨(R u42 Z2349 42),Z6070,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3154 127),(R Z6776 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z722,Z4767,Z7837,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5358 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6294 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3260 127),Z6931,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3589,Z7136,(R u1 Z199 1)⟩,⟨(R u28 Z987 28),Z4933,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2016,Z5697,Z2016,Z2016⟩,⟨(R u102 Z2796 102),Z6559,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3774,(R Z7496 u88 88),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1205,Z5072,Z1205,Z1205⟩,⟨Z2219,(R Z5970 u68 68),Z2219,Z2219⟩,⟨(R (R Z3016 u90 90) u106 106),Z6674,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4269 u86 86),Z7694,(R Z613 u68 68)⟩,⟨Z1479,Z5220,Z1479,Z1479⟩,⟨(R u102 Z2388 102),Z6094,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3200,(R Z6817 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z745 79),(R Z4793 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5395 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6340,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R Z6964 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7020 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4847,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1858 100),Z5443,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u100 Z2681 100),(R Z6394 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3649,Z7170,(R Z272 u38 38)⟩,⟨Z1079,Z4962,Z1079,Z1079⟩,⟨(R u42 Z2089 42),Z5750,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2870,Z6594,Z2870,Z2870⟩⟩,⟨⟨(R u26 Z465 26),Z3861,(R Z7530 u88 88),(R u26 Z465 26)⟩,⟨(R u26 Z1295 26),Z5101,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u100 Z2273 100),(R Z6016 u68 68),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3085,Z6707,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z660 79),Z4636,Z7732,(R u79 Z660 79)⟩,⟨Z1509,Z5301,Z1509,Z1509⟩,⟨Z2492,(R Z6144 u104 104),Z2492,Z2492⟩,⟨Z3224,(R (R Z6866 u68 68) u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,Z7081,(R u1 Z42 1)⟩,⟨(R u82 Z906 82),Z4890,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1901 102),Z5500,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2706 49),Z6440,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3694,Z7361,(R u79 Z328 79)⟩,⟨Z1168,Z5009,Z1168,Z1168⟩,⟨(R u42 Z2140 42),Z5836,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6623,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3886,(R Z7553 u88 88),(R u15 Z517 15)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z5166,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨Z2316,(R Z6046 u88 88),Z2316,Z2316⟩,⟨(R Z3122 u92 92),(R (R Z6734 u68 68) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z708,Z4749,Z7767,Z708⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5326 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6240 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),Z6892,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,Z7122,(R u65 Z129 65)⟩,⟨(R Z964 u81 81),Z4910,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5643,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2771,Z6538,Z2771,Z2771⟩⟩,⟨⟨Z366,Z3756,Z7443,Z366⟩,⟨Z1192,Z5051,Z1192,Z1192⟩,⟨(R u42 Z2156 42),Z5871,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2965,Z6654,Z2965,Z2965⟩⟩,⟨⟨Z565,Z4079,(R Z7590 u104 104),Z565⟩,⟨(R u28 Z1411 28),(R Z5195 u86 86),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u42 Z2355 42),(R Z6075 u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3165 127),(R (R Z6795 u68 68) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4772,Z7844,(R u15 Z728 15)⟩,⟨(R u28 Z1617 28),(R Z5362 u86 86),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u113 Z2572 113),Z6311,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),Z6944,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3613,Z7151,(R u1 Z213 1)⟩,⟨(R u82 Z1000 82),(R Z4937 u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2025 u104 104),Z5728,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),Z6564,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R Z7512 u88 88),(R u1 Z414 1)⟩,⟨(R u26 Z1236 26),(R Z5077 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2237,(R Z5980 u68 68),Z2237,Z2237⟩,⟨(R u63 Z3025 63),Z6680,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z4300 u86 86),Z7703,(R (R Z617 u68 68) u92 92)⟩,⟨Z1490,Z5244,Z1490,Z1490⟩,⟨(R Z2397 u106 106),Z6100,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3208,(R (R Z6832 u68 68) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z749 79),(R Z4797 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5406 u86 86),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2634 113),(R Z6352 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3297 127),(R Z6985 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z7033,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z4854,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 (R Z1868 u68 68) 100),Z5458,(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨(R u100 Z2685 100),(R Z6399 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u102 Z286 102),Z3665,(R Z7309 u88 88),(R u102 Z286 102)⟩,⟨Z1086,Z4980,Z1086,Z1086⟩,⟨Z2121,Z5824,Z2121,Z2121⟩,⟨Z2878,Z6600,Z2878,Z2878⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z3868,(R Z7537 u88 88),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u28 (R u26 Z1304 26) 28),Z5130,(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨(R u100 Z2277 100),(R Z6022 u68 68),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3092,(R Z6713 u68 68),Z3092,Z3092⟩⟩,⟨⟨Z690,Z4733,(R Z7751 u104 104),Z690⟩,⟨(R u26 Z1513 26),Z5308,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2504 u104 104),Z6151,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3228,(R Z6870 u68 68),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R (R Z7088 u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4895,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1917,Z5506,Z1917,Z1917⟩,⟨(R u113 Z2731 113),Z6495,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3710,Z7397,(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z5031,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2144 42),Z5855,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u49 Z2921 49),(R Z6632 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z525 15),Z4008,(R Z7558 u88 88),(R u15 Z525 15)⟩,⟨(R u28 Z1399 28),Z5178,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2326,Z6059,Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R Z6742 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z714,Z4753,(R Z7825 u104 104),Z714⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5347 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6272,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3252 127),Z6898,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z158,Z3538,Z7126,Z158⟩,⟨(R Z969 u81 81),Z4918,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1975 102),Z5655,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2778 u38 38),(R Z6544 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z376,Z3761,(R Z7472 u104 104),Z376⟩,⟨Z1196,Z5055,Z1196,Z1196⟩,⟨Z2189,Z5911,Z2189,Z2189⟩,⟨(R u42 (R u26 Z2981 26) 42),Z6660,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4125 u86 86),Z7626,(R u28 Z579 28)⟩,⟨Z1447,(R Z5202 u86 86),Z1447,Z1447⟩,⟨Z2364,Z6082,Z2364,Z2364⟩,⟨Z3185,(R (R (R Z6799 u68 68) u88 88) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z733 15),Z4781,Z7852,(R u15 Z733 15)⟩,⟨(R Z1656 u88 88),(R Z5369 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6322 u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3269 63),(R Z6950 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3617,(R Z7155 u104 104),(R u65 Z227 65)⟩,⟨Z1037,(R Z4944 u86 86),Z1037,Z1037⟩,⟨Z2038,Z5738,Z2038,Z2038⟩,⟨(R u127 Z2837 127),Z6570,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R Z7516 u88 88),(R u65 Z434 65)⟩,⟨Z1274,(R Z5084 u86 86),Z1274,Z1274⟩,⟨Z2242,(R Z5994 u68 68),Z2242,Z2242⟩,⟨(R u127 Z3045 127),Z6687,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4308 u86 86),(R Z7715 u104 104),(R u15 Z621 15)⟩,⟨Z1496,Z5255,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6114 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3212,(R Z6836 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z753 79),Z4802,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R Z5410 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,(R Z6363 u88 88),Z2652,Z2652⟩,⟨Z3316,Z6991,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,(R Z7054 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z790 79),Z4858,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1886,Z5462,Z1886,Z1886⟩,⟨(R u100 Z2689 100),Z6408,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z300,Z3682,(R Z7317 u88 88),Z300⟩,⟨Z1096,Z4989,Z1096,Z1096⟩,⟨(R Z2130 u106 106),Z5828,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2884,Z6608,Z2884,Z2884⟩⟩,⟨⟨(R Z506 u90 90),Z3876,(R Z7545 u88 88),(R Z506 u90 90)⟩,⟨(R u28 Z1343 28),Z5137,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2287,(R Z6027 u68 68),Z2287,Z2287⟩,⟨Z3108,(R Z6721 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z694,Z4738,Z7755,Z694⟩,⟨(R u26 Z1517 26),(R Z5314 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2514 49),Z6159,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R Z6880 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z7092 u88 88),Z88⟩,⟨Z940,Z4901,Z940,Z940⟩,⟨(R u102 Z1957 102),Z5604,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2739 113),Z6522,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3719,(R Z7407 u88 88),(R u79 Z346 79)⟩,⟨Z1184,Z5042,Z1184,Z1184⟩,⟨(R u42 Z2148 42),Z5859,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u113 Z2946 113),(R Z6642 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4044,(R Z7563 u88 88),(R u79 Z543 79)⟩,⟨(R u28 Z1403 28),Z5186,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2344,Z6064,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z6747 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z718,Z4763,(R Z7831 u104 104),Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5351 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6288,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3256 127),Z6921,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3543,Z7132,(R Z165 u36 36)⟩,⟨Z977,Z4924,Z977,Z977⟩,⟨Z2001,Z5661,Z2001,Z2001⟩,⟨(R u102 Z2787 102),Z6552,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3765,(R Z7491 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1200,Z5061,Z1200,Z1200⟩,⟨Z2212,(R Z5958 u68 68),Z2212,Z2212⟩,⟨(R Z3012 u106 106),Z6668,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z587,(R Z4256 u86 86),(R Z7690 u104 104),Z587⟩,⟨Z1469,(R Z5206 u86 86),Z1469,Z1469⟩,⟨Z2378,Z6088,Z2378,Z2378⟩,⟨Z3196,(R (R Z6804 u68 68) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),(R Z4786 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5391 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6331,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R Z6955 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3632,Z7159,(R u65 Z239 65)⟩,⟨Z1063,(R Z4949 u86 86),Z1063,Z1063⟩,⟨(R (R Z2051 u36 36) u38 38),Z5742,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R Z6576 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3826,(R Z7520 u88 88),(R u65 Z446 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5089,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2248,(R Z5999 u68 68),Z2248,Z2248⟩,⟨(R u127 Z3056 127),Z6695,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4327,Z7720,(R u79 Z645 79)⟩,⟨(R u26 Z1501 26),Z5266,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6127,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R Z6842 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z758,Z4812,Z758,Z758⟩,⟨(R u100 Z1797 100),(R Z5414 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2669,(R (R Z6374 u88 88) u104 104),Z2669,Z2669⟩,⟨Z3320,Z7000,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7017 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4836,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1846 100),Z5438,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2678,(R Z6388 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z261,Z3642,Z7166,Z261⟩,⟨(R (R Z1074 u81 81) u86 86),Z4955,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u42 Z2084 42),Z5747,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2859,Z6588,Z2859,Z2859⟩⟩,⟨⟨Z455,Z3854,(R Z7527 u88 88),Z455⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5098,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u42 Z2258 42),(R Z6011 u68 68),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3068,Z6703,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),Z4544,Z7729,(R u79 Z657 79)⟩,⟨(R u26 Z1506 26),Z5298,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2477,Z6139,Z2477,Z2477⟩,⟨Z3221,(R Z6862 u68 68),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R Z7068 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4881,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z5495,Z1897,Z1897⟩,⟨Z2695,Z6436,Z2695,Z2695⟩⟩,⟨⟨(R u15 Z314 15),Z3690,Z7351,(R u15 Z314 15)⟩,⟨Z1154,Z5006,Z1154,Z1154⟩,⟨(R u42 Z2137 42),Z5833,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z2907 u88 88),Z6619,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3882,(R (R Z7550 u88 88) u104 104),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1390 u92 92),Z5145,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2312,Z6040,Z2312,Z2312⟩,⟨(R Z3119 u92 92),(R Z6729 u68 68),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z703,Z4746,Z7763,Z703⟩,⟨Z1530,(R Z5323 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z6167,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3240 63),(R Z6887 u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,Z7119,(R u65 Z126 65)⟩,⟨Z951,Z4906,Z951,Z951⟩,⟨(R u102 Z1968 102),Z5638,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2764,Z6534,Z2764,Z2764⟩⟩,⟨⟨Z359,Z3737,(R Z7437 u104 104),Z359⟩,⟨Z1189,Z5048,Z1189,Z1189⟩,⟨(R u42 Z2153 42),Z5868,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2956 113),(R Z6648 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4060 u86 86),(R Z7581 u104 104),(R u79 Z555 79)⟩,⟨(R u28 (R u26 Z1408 26) 28),Z5191,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2351,Z6071,Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z6782 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z723,(R Z4768 u86 86),Z7839,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5359 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6296 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3261 127),(R Z6932 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3591,Z7143,(R u1 Z200 1)⟩,⟨(R u28 Z988 28),Z4934,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2019,Z5707,Z2019,Z2019⟩,⟨(R Z2801 u86 86),Z6560,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3793,(R Z7498 u88 88),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1207,(R Z5073 u86 86),Z1207,Z1207⟩,⟨Z2223,(R (R Z5974 u68 68) u88 88),Z2223,Z2223⟩,⟨(R (R Z3017 u90 90) u106 106),Z6675,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4271 u86 86),Z7695,(R Z614 u92 92)⟩,⟨Z1480,Z5235,Z1480,Z1480⟩,⟨(R u102 Z2389 102),Z6095,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3201,(R Z6829 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z746 79),(R Z4794 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5396 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6342,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),Z6968,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7021 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4848,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5451,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2682,(R Z6395 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R Z273 u38 38),Z3651,Z7171,(R Z273 u38 38)⟩,⟨Z1080,Z4963,Z1080,Z1080⟩,⟨Z2099,Z5751,Z2099,Z2099⟩,⟨Z2871,Z6595,Z2871,Z2871⟩⟩,⟨⟨(R u26 Z471 26),Z3862,(R (R Z7532 u88 88) u104 104),(R u26 Z471 26)⟩,⟨(R u26 Z1298 26),Z5116,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2274,(R Z6018 u68 68),Z2274,Z2274⟩,⟨(R u28 Z3086 28),Z6708,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z671,Z4637,(R Z7741 u104 104),Z671⟩,⟨Z1510,Z5304,Z1510,Z1510⟩,⟨(R Z2501 u104 104),Z6147,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3225,(R (R Z6867 u68 68) u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R Z7082 u88 88),(R u1 Z44 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z4891,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1905 102),Z5501,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2707 49),Z6443,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3696,(R Z7363 u104 104),(R u79 Z331 79)⟩,⟨Z1171,Z5010,Z1171,Z1171⟩,⟨(R u42 Z2141 42),Z5837,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6627,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3976,(R Z7555 u88 88),(R u15 Z518 15)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5167,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2317,(R Z6047 u88 88),Z2317,Z2317⟩,⟨(R Z3123 u92 92),(R Z6737 u68 68),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z709,Z4750,Z7768,Z709⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5341 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),Z6242,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R Z6894 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,Z7123,(R u65 Z130 65)⟩,⟨(R Z965 u81 81),Z4913,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5648,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2774 u38 38),Z6539,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z369,Z3758,(R Z7446 u104 104),Z369⟩,⟨Z1193,Z5052,Z1193,Z1193⟩,⟨(R u42 Z2157 42),Z5872,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u42 Z2971 42),Z6655,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z567,Z4089,Z7596,Z567⟩,⟨(R u28 Z1412 28),(R Z5196 u86 86),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2358,(R Z6076 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4773,Z7845,(R u15 Z730 15)⟩,⟨Z1630,(R Z5365 u86 86),Z1630,Z1630⟩,⟨(R u113 Z2573 113),Z6312,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),(R Z6946 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3614,(R Z7152 u104 104),(R u65 Z221 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R Z4939 u86 86),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R Z2027 u104 104),Z5729,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),Z6566,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3800,(R Z7513 u88 88),(R u1 Z415 1)⟩,⟨Z1254,(R Z5080 u86 86),Z1254,Z1254⟩,⟨Z2238,(R Z5987 u68 68),Z2238,Z2238⟩,⟨(R u63 Z3030 63),Z6682,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z618,(R Z4301 u86 86),Z7709,Z618⟩,⟨Z1492,Z5245,Z1492,Z1492⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨Z3209,(R Z6833 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),(R Z4798 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5407 u86 86),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2635 113),(R Z6358 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3298 127),Z6986,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,Z7034,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z4855,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u104 104),Z5459,(R (R u100 (R Z1869 u68 68) 100) u104 104),(R (R u100 (R Z1869 u68 68) 100) u104 104)⟩,⟨Z2686,(R Z6400 u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u102 Z288 102),Z3668,(R Z7311 u88 88),(R u102 Z288 102)⟩,⟨Z1090,Z4985,Z1090,Z1090⟩,⟨Z2122,Z5825,Z2122,Z2122⟩,⟨Z2881,(R Z6602 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z3873,(R Z7538 u88 88),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u26 Z1307 26),Z5134,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2278,(R Z6023 u68 68),Z2278,Z2278⟩,⟨Z3099,(R Z6715 u68 68),Z3099,Z3099⟩⟩,⟨⟨Z691,Z4734,(R Z7752 u104 104),Z691⟩,⟨Z1514,Z5310,Z1514,Z1514⟩,⟨(R Z2505 u104 104),Z6152,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3229,(R Z6873 u68 68),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3456,(R Z7089 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z4898,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z1923,Z5508,Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R Z6507 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3715,(R Z7398 u88 88),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z5032,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2145 42),Z5856,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2932 49),(R Z6635 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z530 15),Z4037,(R Z7559 u88 88),(R u15 Z530 15)⟩,⟨(R u28 Z1400 28),Z5179,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2327,Z6060,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z6744 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z715,Z4757,(R Z7826 u104 104),Z715⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5348 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2541,Z6276,Z2541,Z2541⟩,⟨(R u127 Z3253 127),Z6899,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z162,Z3539,Z7127,Z162⟩,⟨Z970,Z4919,Z970,Z970⟩,⟨(R (R u102 Z1976 102) u104 104),Z5658,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2779 u38 38),Z6547,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z377,Z3762,Z7486,Z377⟩,⟨Z1197,Z5056,Z1197,Z1197⟩,⟨Z2191,(R Z5954 u68 68),Z2191,Z2191⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6663,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨Z580,(R Z4127 u86 86),Z7630,Z580⟩,⟨Z1452,(R Z5203 u86 86),Z1452,Z1452⟩,⟨(R u42 Z2367 42),Z6083,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3186,(R (R Z6801 u68 68) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z734 15),Z4782,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5370 u86 86),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6323 u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3270 63),(R Z6951 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3618,(R Z7156 u104 104),(R u65 Z232 65)⟩,⟨Z1038,(R Z4946 u86 86),Z1038,Z1038⟩,⟨Z2039,Z5739,Z2039,Z2039⟩,⟨(R u127 Z2840 127),Z6571,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3816,(R Z7517 u88 88),(R u65 Z437 65)⟩,⟨Z1277,(R Z5085 u86 86),Z1277,Z1277⟩,⟨(R u42 Z2243 42),(R Z5995 u68 68),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3049 127),Z6688,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4309 u86 86),(R Z7716 u104 104),(R u15 Z622 15)⟩,⟨Z1497,Z5256,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6116 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3213,(R Z6837 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z754 79),Z4809,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R Z5411 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,(R Z6364 u88 88),Z2658,Z2658⟩,⟨Z3317,(R Z6994 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3395,Z7057,(R u65 Z32 65)⟩,⟨(R u79 Z791 79),Z4877,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1892 u38 38),Z5463,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u100 Z2690 100),Z6410,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3684,(R Z7318 u88 88),(R u15 Z302 15)⟩,⟨Z1129,Z4990,Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z5829,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2885,Z6611,Z2885,Z2885⟩⟩,⟨⟨(R Z507 u106 106),Z3878,(R (R Z7546 u88 88) u104 104),(R Z507 u106 106)⟩,⟨Z1381,Z5140,Z1381,Z1381⟩,⟨(R u100 Z2288 100),(R Z6028 u68 68),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3109,(R (R Z6724 u68 68) u104 104),Z3109,Z3109⟩⟩,⟨⟨Z695,Z4739,Z7756,Z695⟩,⟨(R u26 Z1518 26),(R Z5315 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3235 63),(R Z6881 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R Z7093 u88 88),(R u1 Z90 1)⟩,⟨Z941,Z4902,Z941,Z941⟩,⟨(R u102 Z1958 102),Z5605,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2744 113),Z6524,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3722,(R Z7409 u88 88),Z349⟩,⟨Z1185,Z5043,Z1185,Z1185⟩,⟨(R u42 Z2149 42),Z5863,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u113 Z2947 113),(R Z6643 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4049,(R Z7564 u88 88),(R u79 Z544 79)⟩,⟨(R u28 Z1404 28),Z5187,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2345,Z6066,Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R Z6764 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z719,Z4764,(R Z7832 u104 104),Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6290,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R Z6925 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3551,Z7133,(R Z166 u36 36)⟩,⟨(R u28 Z978 28),Z4926,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2002,Z5662,Z2002,Z2002⟩,⟨Z2790,Z6555,Z2790,Z2790⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3767,(R Z7493 u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨Z1201,Z5062,Z1201,Z1201⟩,⟨Z2214,(R Z5959 u68 68),Z2214,Z2214⟩,⟨(R Z3013 u90 90),Z6670,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z595,(R Z4264 u86 86),Z7691,Z595⟩,⟨Z1470,(R Z5207 u86 86),Z1470,Z1470⟩,⟨(R u102 Z2382 102),Z6090,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,(R (R Z6805 u68 68) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),(R Z4787 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5392 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6335,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),(R Z6956 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z244,Z3633,Z7161,Z244⟩,⟨Z1064,(R Z4950 u86 86),Z1064,Z1064⟩,⟨(R (R Z2052 u36 36) u38 38),Z5743,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R Z7521 u88 88),(R u65 Z447 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5090,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2249,(R (R Z6002 u68 68) u104 104),Z2249,Z2249⟩,⟨(R u127 Z3057 127),Z6696,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4460,Z7724,(R u79 Z646 79)⟩,⟨Z1502,Z5267,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6130,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3217,(R Z6843 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z759 15),Z4827,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),(R Z5415 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2670 u36 36),(R (R Z6375 u88 88) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3321,(R Z7002 u104 104),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,(R Z7018 u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),Z4838,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1847 100),Z5440,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2679 100),(R Z6390 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3644,Z7167,(R Z269 u38 38)⟩,⟨(R Z1075 u81 81),Z4958,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2086 42),Z5748,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2860,Z6590,Z2860,Z2860⟩⟩,⟨⟨Z459,Z3858,(R Z7528 u88 88),Z459⟩,⟨(R u28 (R u26 Z1292 26) 28),Z5099,(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨Z2261,(R Z6012 u68 68),Z2261,Z2261⟩,⟨Z3071,Z6704,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4545,Z7730,(R u79 Z658 79)⟩,⟨(R u26 Z1507 26),Z5299,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2478,Z6140,Z2478,Z2478⟩,⟨Z3222,(R (R Z6864 u68 68) u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z7071,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4882,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1899 102),Z5496,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,Z6438,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z317 15),Z3691,(R Z7355 u104 104),(R u15 Z317 15)⟩,⟨Z1155,Z5007,Z1155,Z1155⟩,⟨(R u42 Z2138 42),Z5834,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6620,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z512,Z3883,(R (R Z7551 u88 88) u104 104),Z512⟩,⟨(R Z1392 u92 92),Z5146,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2313,Z6042,Z2313,Z2313⟩,⟨(R Z3120 u92 92),(R Z6730 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z704,Z4747,Z7765,Z704⟩,⟨Z1536,(R Z5324 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z6890,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,Z7120,(R u65 Z127 65)⟩,⟨Z952,Z4908,Z952,Z952⟩,⟨(R u102 Z1969 102),Z5639,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2766,Z6535,Z2766,Z2766⟩⟩,⟨⟨Z360,Z3739,Z7441,Z360⟩,⟨Z1190,Z5049,Z1190,Z1190⟩,⟨(R u42 Z2154 42),Z5869,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2958 113),(R Z6651 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4064,Z7586,(R u79 Z556 79)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5192,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2352,Z6072,Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z6790 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4769,Z7841,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5360 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6298,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3263 127),Z6935,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3595,Z7144,(R u1 Z201 1)⟩,⟨Z989,Z4935,Z989,Z989⟩,⟨Z2022,Z5726,Z2022,Z2022⟩,⟨Z2806,Z6562,Z2806,Z2806⟩⟩,⟨⟨Z406,Z3794,(R Z7499 u88 88),Z406⟩,⟨Z1208,(R Z5075 u86 86),Z1208,Z1208⟩,⟨Z2230,(R (R Z5976 u68 68) u88 88),Z2230,Z2230⟩,⟨Z3018,Z6676,Z3018,Z3018⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z4272 u86 86),Z7696,(R (R Z615 u68 68) u92 92)⟩,⟨Z1481,Z5236,Z1481,Z1481⟩,⟨Z2390,Z6096,Z2390,Z2390⟩,⟨Z3202,(R Z6830 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z747 79),(R Z4795 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z5404 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6348,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),Z6970,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7023,(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4851,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),Z5452,(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,⟨(R u100 Z2683 100),(R Z6396 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u102 Z277 102),Z3661,Z7172,(R u102 Z277 102)⟩,⟨Z1084,Z4964,Z1084,Z1084⟩,⟨Z2102,Z5752,Z2102,Z2102⟩,⟨Z2872,Z6596,Z2872,Z2872⟩⟩,⟨⟨(R u42 Z472 42),Z3863,(R Z7535 u88 88),(R u42 Z472 42)⟩,⟨(R u28 (R u26 Z1300 26) 28),Z5125,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨Z2275,(R Z6019 u68 68),Z2275,Z2275⟩,⟨(R u28 Z3087 28),Z6711,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z688,Z4680,(R Z7749 u104 104),Z688⟩,⟨(R u26 Z1511 26),Z5305,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2502 u104 104),Z6148,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3226,(R (R Z6868 u68 68) u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7084 u88 88),(R u65 Z66 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z4892,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1906 102),Z5504,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2719 49),Z6448,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3704,(R Z7378 u104 104),(R u79 Z334 79)⟩,⟨Z1174,Z5011,Z1174,Z1174⟩,⟨(R u42 Z2142 42),Z5853,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2912,Z6628,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z519 15),(R Z3988 u86 86),(R Z7556 u88 88),(R u15 Z519 15)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5168,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2318,(R Z6048 u88 88),Z2318,Z2318⟩,⟨Z3124,(R Z6738 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z710,Z4751,(R Z7802 u104 104),Z710⟩,⟨(R Z1549 u90 90),(R Z5344 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2535 113),Z6250,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z6895,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3524,Z7124,(R Z139 u68 68)⟩,⟨(R Z966 u81 81),Z4916,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5650,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2776 u38 38),(R Z6542 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z372,Z3759,Z7452,Z372⟩,⟨Z1194,Z5053,Z1194,Z1194⟩,⟨(R u42 Z2159 42),Z5883,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2977 42),Z6656,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z569,Z4091,Z7611,Z569⟩,⟨(R u28 Z1413 28),(R Z5197 u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u42 Z2360 42),Z6079,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3177,(R (R Z6797 u68 68) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),Z4776,Z7848,(R u15 Z731 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5367 u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6314,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3267 63),(R Z6948 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3615,(R Z7153 u104 104),(R u65 Z225 65)⟩,⟨Z1023,(R Z4940 u86 86),Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z5730,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2826 63),Z6567,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3810,(R Z7514 u88 88),(R u1 Z426 1)⟩,⟨Z1261,(R Z5082 u86 86),Z1261,Z1261⟩,⟨Z2240,(R Z5990 u68 68),Z2240,Z2240⟩,⟨(R u63 Z3031 63),Z6683,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4303 u86 86),Z7710,(R u15 Z619 15)⟩,⟨Z1494,Z5246,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6108,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3210,(R Z6834 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z751 79),Z4800,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5408 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6360 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3299 127),Z6989,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,Z7035,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4856,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u104 104),Z5460,(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R u100 (R Z1870 u68 68) 100) u104 104)⟩,⟨(R u100 Z2687 100),Z6406,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3670,(R (R Z7313 u88 88) u104 104),(R u102 Z291 102)⟩,⟨Z1091,Z4987,Z1091,Z1091⟩,⟨Z2125,Z5826,Z2125,Z2125⟩,⟨Z2882,(R Z6603 u104 104),Z2882,Z2882⟩⟩,⟨⟨Z486,Z3874,(R Z7542 u88 88),Z486⟩,⟨(R u26 (R Z1313 u18 18) 26),Z5135,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨(R u100 Z2285 100),(R Z6024 u68 68),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3100,(R (R Z6717 u68 68) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z692,(R Z4735 u86 86),(R Z7753 u104 104),Z692⟩,⟨Z1515,Z5311,Z1515,Z1515⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),(R Z6874 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R Z7090 u88 88),(R u65 Z70 65)⟩,⟨Z917,Z4899,Z917,Z917⟩,⟨(R u102 Z1955 102),Z5587,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2733 113),Z6514,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3716,(R Z7400 u88 88),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z5033,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2146 42),Z5857,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2940 113),(R Z6639 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4039,(R Z7560 u88 88),(R u15 Z531 15)⟩,⟨(R u28 Z1401 28),Z5183,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z6745 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,Z4760,(R Z7829 u104 104),Z716⟩,⟨Z1553,(R Z5349 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2542 49),Z6280,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),Z6900,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3540,(R Z7130 u104 104),(R Z163 u36 36)⟩,⟨(R u28 Z975 28),Z4920,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1977,Z5659,Z1977,Z1977⟩,⟨Z2781,Z6548,Z2781,Z2781⟩⟩,⟨⟨Z378,Z3763,Z7488,Z378⟩,⟨Z1198,(R Z5057 u86 86),Z1198,Z1198⟩,⟨Z2210,(R Z5955 u68 68),Z2210,Z2210⟩,⟨Z2992,Z6664,Z2992,Z2992⟩⟩,⟨⟨(R u28 Z581 28),(R Z4189 u86 86),Z7631,(R u28 Z581 28)⟩,⟨Z1467,(R Z5204 u86 86),Z1467,Z1467⟩,⟨(R u102 Z2376 102),Z6084,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3194,(R (R Z6802 u68 68) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z735 15),Z4783,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6328,Z2594,Z2594⟩,⟨(R u63 Z3271 63),(R Z6953 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3619,(R Z7157 u104 104),(R u65 Z233 65)⟩,⟨Z1046,(R Z4947 u86 86),Z1046,Z1046⟩,⟨Z2040,Z5740,Z2040,Z2040⟩,⟨(R u127 Z2841 127),(R Z6574 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3817,(R Z7518 u88 88),(R u65 Z440 65)⟩,⟨Z1280,(R Z5086 u86 86),Z1280,Z1280⟩,⟨(R u42 Z2245 42),(R Z5996 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3050 127),Z6691,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4311 u86 86),(R Z7717 u104 104),(R u15 Z630 15)⟩,⟨Z1499,Z5264,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6118,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,(R Z6838 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z755 79),Z4810,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R Z5412 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,(R Z6366 u88 88),Z2665,Z2665⟩,⟨Z3318,Z6997,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3397,Z7058,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z792 79),Z4878,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5484,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2691,Z6412,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z305 15),Z3686,(R Z7319 u88 88),(R u15 Z305 15)⟩,⟨Z1130,Z4991,Z1130,Z1130⟩,⟨(R Z2133 u106 106),Z5830,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2886,Z6615,Z2886,Z2886⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3879,(R (R Z7547 u88 88) u104 104),(R (R Z508 u90 90) u106 106)⟩,⟨Z1382,Z5142,Z1382,Z1382⟩,⟨(R Z2291 u106 106),Z6030,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3111,(R Z6726 u68 68),Z3111,Z3111⟩⟩,⟨⟨Z696,Z4740,Z7758,Z696⟩,⟨(R u26 Z1519 26),(R Z5316 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2525 113),Z6163,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z6882 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R Z7094 u88 88),(R u1 Z91 1)⟩,⟨Z948,Z4903,Z948,Z948⟩,⟨(R u102 Z1959 102),Z5606,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2745 113),Z6527,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3729,(R Z7410 u88 88),Z353⟩,⟨Z1186,Z5044,Z1186,Z1186⟩,⟨(R u42 Z2150 42),Z5864,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2952 113),(R Z6644 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4051,(R Z7565 u88 88),(R u79 Z545 79)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z5188,(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨Z2347,Z6067,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,Z4765,Z7833,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5355 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6291,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),Z6929,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3553,Z7134,(R Z167 u36 36)⟩,⟨(R u28 Z979 28),Z4929,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2003,Z5683,Z2003,Z2003⟩,⟨(R u102 Z2791 102),Z6556,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3769,(R (R Z7494 u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1202,Z5070,Z1202,Z1202⟩,⟨Z2217,(R Z5960 u68 68),Z2217,Z2217⟩,⟨(R (R Z3014 u90 90) u106 106),Z6671,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z604,(R Z4265 u86 86),Z7692,Z604⟩,⟨Z1471,Z5211,Z1471,Z1471⟩,⟨(R u102 Z2383 102),Z6091,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3198,(R Z6807 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z743 79),(R Z4788 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5393 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6336,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R Z6957 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z247,Z3635,Z7162,Z247⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4951 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5744,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),Z6583,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R (R Z7524 u88 88) u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5091,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2252,(R (R Z6003 u68 68) u104 104),Z2252,Z2252⟩,⟨(R u127 Z3061 127),Z6699,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4537,Z7725,(R u79 Z647 79)⟩,⟨Z1503,Z5288,Z1503,Z1503⟩,⟨Z2454,Z6131,Z2454,Z2454⟩,⟨Z3218,(R Z6844 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z760 15),Z4832,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R Z5416 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2671 u36 36),(R Z6380 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3325,Z7008,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R Z7019 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4846,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1852 100),Z5441,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2680,(R Z6391 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z270 u38 38),Z3645,Z7169,(R Z270 u38 38)⟩,⟨Z1078,Z4961,Z1078,Z1078⟩,⟨(R u42 Z2087 42),Z5749,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2866,Z6592,Z2866,Z2866⟩⟩,⟨⟨(R u42 Z463 42),Z3860,(R Z7529 u88 88),(R u42 Z463 42)⟩,⟨(R u26 Z1294 26),Z5100,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2267 u36 36),(R Z6015 u68 68),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u28 Z3080 28),Z6706,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u79 Z659 79),Z4547,Z7731,(R u79 Z659 79)⟩,⟨Z1508,Z5300,Z1508,Z1508⟩,⟨Z2479,(R Z6143 u104 104),Z2479,Z2479⟩,⟨Z3223,(R (R Z6865 u68 68) u104 104),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,Z7079,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4889,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1900 102),Z5497,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2705 49),Z6439,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3692,Z7356,(R u15 Z320 15)⟩,⟨Z1167,Z5008,Z1167,Z1167⟩,⟨(R u42 Z2139 42),Z5835,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6622,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3885,(R Z7552 u88 88),(R u15 Z513 15)⟩,⟨Z1393,Z5147,Z1393,Z1393⟩,⟨Z2315,Z6044,Z2315,Z2315⟩,⟨(R Z3121 u92 92),(R Z6732 u68 68),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z705,Z4748,Z7766,Z705⟩,⟨Z1542,(R Z5325 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R Z6239 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),Z6891,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R Z7121 u104 104),(R u65 Z128 65)⟩,⟨Z960,Z4909,Z960,Z960⟩,⟨(R u102 Z1970 102),Z5641,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨Z365,Z3741,Z7442,Z365⟩,⟨Z1191,Z5050,Z1191,Z1191⟩,⟨(R u42 Z2155 42),Z5870,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2961,(R Z6652 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z4077,Z7587,(R u79 Z557 79)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5193 u86 86),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u42 Z2354 42),(R Z6074 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3164 127),(R Z6792 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4771,Z7843,(R u15 Z727 15)⟩,⟨Z1606,(R Z5361 u86 86),Z1606,Z1606⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6310,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3264,Z6943,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3596,(R Z7145 u104 104),(R u1 Z211 1)⟩,⟨(R u28 Z990 28),Z4936,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2024 u104 104),Z5727,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),Z6563,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R Z7500 u88 88),(R u1 Z408 1)⟩,⟨Z1235,(R Z5076 u86 86),Z1235,Z1235⟩,⟨Z2236,(R Z5978 u68 68),Z2236,Z2236⟩,⟨(R u63 Z3024 63),Z6679,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z4295 u86 86),Z7702,(R (R Z616 u68 68) u92 92)⟩,⟨Z1482,Z5243,Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z6099,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3203,(R Z6831 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z748 79),(R Z4796 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5405 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R Z6350 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3296 127),Z6982,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z7027,(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z4853,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z5456,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨Z2684,(R Z6398 u88 88),Z2684,Z2684⟩⟩,⟨⟨(R u102 Z282 102),Z3663,Z7304,(R u102 Z282 102)⟩,⟨Z1085,Z4965,Z1085,Z1085⟩,⟨Z2109,Z5823,Z2109,Z2109⟩,⟨Z2875,Z6599,Z2875,Z2875⟩⟩,⟨⟨(R u42 Z474 42),Z3866,(R Z7536 u88 88),(R u42 Z474 42)⟩,⟨(R u28 (R u26 Z1301 26) 28),Z5127,(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,⟨(R u100 Z2276 100),(R Z6020 u68 68),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u28 Z3091 28),Z6712,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z689,Z4724,(R Z7750 u104 104),Z689⟩,⟨(R u26 Z1512 26),Z5307,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2503,Z6150,Z2503,Z2503⟩,⟨Z3227,(R Z6869 u68 68),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3454,(R Z7085 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z4894,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z1911,Z5505,Z1911,Z1911⟩,⟨(R u113 Z2727 113),Z6494,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3708,Z7387,(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),Z5030,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2143 42),Z5854,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2920 49),(R Z6631 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4000,(R Z7557 u88 88),(R u15 Z524 15)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5169,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2319,Z6052,Z2319,Z2319⟩,⟨(R u63 Z3125 63),(R (R Z6741 u68 68) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z711,(R Z4752 u86 86),(R Z7822 u104 104),Z711⟩,⟨(R Z1550 u86 86),(R Z5346 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2537 113),Z6256,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3251 127),Z6897,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z152,Z3536,Z7125,Z152⟩,⟨(R Z967 u81 81),Z4917,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5652,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2777 u38 38),(R Z6543 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z374,Z3760,Z7467,Z374⟩,⟨Z1195,Z5054,Z1195,Z1195⟩,⟨(R u42 Z2162 42),(R Z5899 u88 88),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u26 Z2978 26),Z6659,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u28 Z573 28),Z4112,(R Z7617 u104 104),(R u28 Z573 28)⟩,⟨(R u28 Z1414 28),(R Z5200 u86 86),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u42 Z2361 42),Z6080,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3182,(R (R Z6798 u68 68) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),Z4780,Z7850,(R u15 Z732 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5368 u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2575 113),Z6318,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3268 63),(R Z6949 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3616,(R Z7154 u104 104),(R u65 Z226 65)⟩,⟨Z1025,(R Z4941 u86 86),Z1025,Z1025⟩,⟨Z2029,Z5731,Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6568,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z429,Z3811,(R (R Z7515 u88 88) u104 104),Z429⟩,⟨Z1273,(R Z5083 u86 86),Z1273,Z1273⟩,⟨Z2241,(R Z5991 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6686,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4304 u86 86),(R Z7714 u104 104),(R u15 Z620 15)⟩,⟨Z1495,Z5247,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6112,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3211,(R Z6835 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z752 79),Z4801,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R Z5409 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,(R Z6362 u88 88),Z2647,Z2647⟩,⟨(R u127 Z3300 127),Z6990,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,Z7036,(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z4857,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,Z5461,Z1871,Z1871⟩,⟨Z2688,Z6407,Z2688,Z2688⟩⟩,⟨⟨(R Z294 u86 86),Z3680,(R Z7316 u88 88),(R Z294 u86 86)⟩,⟨Z1092,Z4988,Z1092,Z1092⟩,⟨Z2128,Z5827,Z2128,Z2128⟩,⟨Z2883,Z6607,Z2883,Z2883⟩⟩,⟨⟨Z496,Z3875,(R Z7543 u88 88),Z496⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨(R u100 Z2286 100),(R Z6026 u68 68),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3105,(R Z6720 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z693,Z4736,Z7754,Z693⟩,⟨Z1516,Z5312,Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6156,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3233 63),(R Z6877 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3460,(R Z7091 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z922,Z4900,Z922,Z922⟩,⟨(R u102 Z1956 102),Z5600,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2738 113),Z6520,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3718,(R Z7401 u88 88),(R u79 Z344 79)⟩,⟨Z1183,Z5035,Z1183,Z1183⟩,⟨(R u42 Z2147 42),Z5858,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u113 Z2943 113),(R Z6640 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4040,(R Z7562 u88 88),(R u79 Z539 79)⟩,⟨(R u28 Z1402 28),Z5184,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2343,Z6063,Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R Z6746 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z717,Z4762,(R Z7830 u104 104),Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6284,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R Z6918 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3542,Z7131,(R Z164 u36 36)⟩,⟨Z976,(R Z4921 u86 86),Z976,Z976⟩,⟨Z1978,Z5660,Z1978,Z1978⟩,⟨(R u102 Z2782 102),Z6551,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z379,Z3764,(R Z7490 u88 88),Z379⟩,⟨Z1199,Z5060,Z1199,Z1199⟩,⟨Z2211,(R Z5956 u68 68),Z2211,Z2211⟩,⟨Z3002,Z6667,Z3002,Z3002⟩⟩,⟨⟨(R u28 Z585 28),(R Z4191 u86 86),Z7632,(R u28 Z585 28)⟩,⟨Z1468,(R Z5205 u86 86),Z1468,Z1468⟩,⟨Z2377,Z6087,Z2377,Z2377⟩,⟨Z3195,(R (R Z6803 u68 68) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z738 15),(R Z4784 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6330,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z6954 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3620,Z7158,(R u65 Z237 65)⟩,⟨Z1048,(R Z4948 u86 86),Z1048,Z1048⟩,⟨Z2050,Z5741,Z2050,Z2050⟩,⟨(R u127 Z2846 127),(R Z6575 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R Z7519 u88 88),(R u65 Z441 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5087 u86 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u42 Z2246 42),(R Z5998 u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3051 127),Z6692,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4325,Z7719,(R u15 Z634 15)⟩,⟨Z1500,Z5265,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6120,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R (R Z6841 u68 68) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z757 79),Z4811,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),(R Z5413 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2668 u36 36),(R Z6370 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3319,Z6999,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3399,Z7062,Z35⟩,⟨(R u79 Z793 79),Z4879,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5485,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2692 100),(R Z6423 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3688,Z7331,(R u15 Z308 15)⟩,⟨Z1151,Z4994,Z1151,Z1151⟩,⟨(R Z2134 u106 106),Z5831,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2896,Z6616,Z2896,Z2896⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3880,(R (R Z7548 u88 88) u104 104),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1388 u92 92),Z5143,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨Z3114,(R Z6727 u68 68),Z3114,Z3114⟩⟩,⟨⟨Z697,Z4743,Z7759,Z697⟩,⟨Z1520,(R Z5321 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6164,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),(R Z6883 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z7106,(R u1 Z92 1)⟩,⟨Z949,Z4904,Z949,Z949⟩,⟨(R u102 Z1960 102),Z5607,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2753,Z6528,Z2753,Z2753⟩⟩,⟨⟨Z354,Z3733,Z7422,Z354⟩,⟨Z1187,Z5045,Z1187,Z1187⟩,⟨(R u42 Z2151 42),Z5865,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2953 113),(R Z6646 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4057 u86 86),(R Z7566 u88 88),(R u79 Z550 79)⟩,⟨(R u28 (R u26 Z1406 26) 28),Z5189,(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,⟨Z2348,Z6068,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R Z6768 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z721,Z4766,Z7836,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5357 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),Z6930,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z194,Z3566,Z7135,Z194⟩,⟨Z980,Z4931,Z980,Z980⟩,⟨Z2015,Z5694,Z2015,Z2015⟩,⟨(R u102 Z2793 102),Z6558,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3773,(R Z7495 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1204,Z5071,Z1204,Z1204⟩,⟨Z2218,(R Z5968 u68 68),Z2218,Z2218⟩,⟨(R (R Z3015 u90 90) u106 106),Z6672,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4267 u86 86),Z7693,(R (R Z612 u68 68) u92 92)⟩,⟨Z1478,Z5219,Z1478,Z1478⟩,⟨Z2384,Z6092,Z2384,Z2384⟩,⟨Z3199,(R Z6815 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z744 79),(R Z4791 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5394 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6338,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R Z6958 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z249,Z3639,Z7163,Z249⟩,⟨(R (R Z1071 u81 81) u86 86),Z4953,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5745,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),Z6584,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3831,(R Z7525 u88 88),(R u65 Z450 65)⟩,⟨(R Z1287 u81 81),Z5096,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2254 42),(R Z6007 u68 68),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3062 127),Z6700,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4539,Z7726,(R u79 Z648 79)⟩,⟨Z1504,Z5289,Z1504,Z1504⟩,⟨Z2475,Z6132,Z2475,Z2475⟩,⟨Z3219,(R Z6847 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z761 15),Z4834,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),(R Z5417 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2672 u36 36),(R Z6382 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3326,Z7015,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38561 ok38561)
