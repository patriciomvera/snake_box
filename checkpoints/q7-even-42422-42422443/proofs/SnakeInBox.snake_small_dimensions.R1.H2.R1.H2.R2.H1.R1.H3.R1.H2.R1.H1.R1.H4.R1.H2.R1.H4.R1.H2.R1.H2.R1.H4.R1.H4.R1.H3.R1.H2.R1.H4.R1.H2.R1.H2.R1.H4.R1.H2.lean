import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s14661 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1062970465587028060) (lf 90119) (lf 90119)) (lf 12322848423038629232654) (lf 3244331) (lf 927827293467426844)) (node (node (lf 10738671766) (lf 129749620293644) (lf 10738671766) (lf 10738671766)) (lf 8191345281055680184474) (lf 3252619) (lf 1008911876090232876)) (node (node (lf 319523) (lf 1044953867785797688) (lf 319523) (lf 319523)) (lf 131957033582792) (lf 900815592649768976) (lf 117661166927958)) (node (lf 68723839311931) (lf 1007711) (lf 900825488791437336) (lf 127558314950668))) (node (node (node (lf 15944059559947) (lf 972868784883023880) (lf 15944059559947) (lf 15944059559947)) (lf 15101141137) (lf 3547567) (lf 13422133288)) (node (node (lf 85837127537679366701088780) (lf 111055640920084) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 15101304989) (lf 3506559) (lf 123153356161068)) (node (lf 90068884478223274941366282) (lf 16108069098) (lf 981863891657768976) (lf 113258020143182)) (node (lf 1581121) (lf 8658067521) (lf 8265105198911463276568) (lf 122609103093780))) (node (node (node (lf 1224988445433233416) (lf 127550328602632) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 65426781003799) (lf 3277139) (lf 102262634922024)) (node (node (lf 1319067) (lf 972868784883171366) (lf 1319067) (lf 1319067)) (lf 15101305049) (lf 684626316250775568) (lf 109963377606710)) (node (lf 12953444497) (lf 1974511) (lf 702645112806801432) (lf 122609640030271)) (node (lf 12027736546106338197510) (lf 3178761) (lf 927827290380107804) (lf 14965833778))) (node (node (node (lf 5838921751) (lf 4026695692) (lf 5838921751) (lf 5838921751)) (lf 15101272279) (lf 3473761) (lf 119854821228584)) (node (node (lf 6509830173) (lf 972870983906459690) (lf 6509830173) (lf 6509830173)) (lf 6912794663) (lf 837748699420753936) (lf 1008916280579457088)) (node (lf 66524816023607) (lf 113643749955258445145505848) (lf 927825091356885016) (lf 122606686879756)) (node (lf 50033081278475) (lf 3424537) (lf 819740902141902876) (lf 122610042732612)))) (node (node (node (node (lf 4764803079) (lf 3758194696) (lf 4764803079) (lf 4764803079)) (lf 8781650092016033906830) (lf 3162419) (lf 8855419025868775440412)) (node (node (lf 14496825497) (lf 118753161936908) (lf 14496825497) (lf 14496825497)) (lf 68725987057755) (lf 3473785) (lf 131954818023468)) (node (node (lf 30239724216359) (lf 127550328700988) (lf 30239724216359) (lf 30239724216359)) (lf 8255266891) (lf 900825488254566416) (lf 119860190216282)) (node (lf 35738221912093) (lf 2105595) (lf 864774699392434200) (lf 122606955347988))) (node (node (node (lf 1206988891270258698) (lf 972870983906312200) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 12470404365078690807826) (lf 3260741) (lf 123151745122344)) (node (node (lf 120957017759898) (lf 129749620293652) (lf 120957017759898) (lf 120957017759898)) (lf 778331) (lf 13422788675) (lf 8322482220)) (node (lf 15704899755) (lf 16175194347) (lf 1008885489690476560) (lf 1080981566367072342)) (node (lf 140750441922720) (lf 8657969249) (lf 8855419023669752184856) (lf 122610311200788))) (node (node (node (lf 1187983) (lf 111055640952840) (lf 1187983) (lf 1187983)) (lf 119311441649815) (lf 3277145) (lf 113263120072744)) (node (node (lf 1826977) (lf 1044926379994873894) (lf 1826977) (lf 1826977)) (lf 876645) (lf 6420169578360718196752) (lf 100063880609846)) (node (lf 16107552912) (lf 2105585) (lf 864774695634141208) (lf 14965440520)) (node (lf 127008023060679) (lf 3178765) (lf 85769960357916) (lf 14965768248))) (node (node (node (lf 1253401) (lf 972868784883023884) (lf 1253401) (lf 1253401)) (lf 15101272265) (lf 3162467) (lf 123153624596520)) (node (node (lf 4362346513) (lf 8707908131370195288106) (lf 4362346513) (lf 4362346513)) (lf 15638257831) (lf 1080943082922639376) (lf 8265069192104676802624)) (node (lf 35737953443865) (lf 16846250171) (lf 83570937135128) (lf 6375833612)) (node (lf 12175328519691862294538) (lf 3473693) (lf 8265006121918684200988) (lf 1004418178912763974)))) (node (node (node (node (lf 1188963496839159814) (lf 127550328242184) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 1695889) (lf 3391803) (lf 1008892086760243228)) (node (node (lf 14698127515) (lf 1062977062656868364) (lf 14698127515) (lf 14698127515)) (lf 1567320846489067610) (lf 3391869) (lf 113257751363628)) (node (node (lf 15436464295) (lf 1044953867785797692) (lf 15436464295) (lf 15436464295)) (lf 15906726091) (lf 109960827437072) (lf 131954818089072)) (node (lf 532543) (lf 2105535) (lf 1008916277895102488) (lf 4228349972))) (node (node (node (lf 5301739535) (lf 4026941448) (lf 5301739535) (lf 5301739535)) (lf 14631485651) (lf 3162443) (lf 109962840096808)) (node (node (lf 14765260957) (lf 118753161871380) (lf 14765260957) (lf 14765260957)) (lf 1827035) (lf 6715299469142098378768) (lf 109962840735790)) (node (lf 59926403964941) (lf 1974385) (lf 702645107706527768) (lf 1008926171620704346)) (node (lf 680003) (lf 17248952513) (lf 1008889887736987672) (lf 129757338238996))) (node (node (node (lf 5570453523) (lf 129749620326408) (lf 5570453523) (lf 5570453523)) (lf 9076798002144061472918) (lf 3178845) (lf 13422755880)) (node (node (lf 1237135) (lf 93462246866986) (lf 1237135) (lf 1237135)) (lf 1925351) (lf 7895909104260166680592) (lf 109963646042170)) (node (lf 31339772796967) (lf 7986667575) (lf 981868287690604568) (lf 14965768200)) (node (lf 126457663258823) (lf 3440913) (lf 109961632120860) (lf 118753161895992))) (node (node (node (lf 31337759285257) (lf 972870983906312204) (lf 31337759285257) (lf 31337759285257)) (lf 1794139) (lf 3285391) (lf 109962840096812)) (node (node (lf 10805813393) (lf 4563894328) (lf 10805813393) (lf 10805813393)) (lf 15503777959) (lf 109960826814480) (lf 963883583377424462)) (node (lf 1531963) (lf 14020102025499227553852) (lf 900819991233216536) (lf 122608834625548)) (node (lf 128657491869899) (lf 3473695) (lf 981894680399265820) (lf 990902975072010314)))) (node (node (node (node (lf 1812045835) (lf 4026695688) (lf 1812045835) (lf 1812045835)) (lf 1646737) (lf 3440961) (lf 95660598984744)) (node (node (lf 33537050976269) (lf 93462515236884) (lf 33537050976269) (lf 33537050976269)) (lf 1810651) (lf 3506557) (lf 1008926169741606956)) (node (node (lf 57727112241161) (lf 1062977062656868412) (lf 57727112241161) (lf 57727112241161)) (lf 68727060930661) (lf 8265105194513416765456) (lf 963883578008715342)) (node (lf 1581247) (lf 9445859000902036996286) (lf 7896134288639582126104) (lf 14965833748))) (node (node (node (lf 13892968591) (lf 4563861512) (lf 13892968591) (lf 13892968591)) (lf 14765719762) (lf 3490127) (lf 100063611633704)) (node (node (lf 778267) (lf 765703199876530214) (lf 778267) (lf 778267)) (lf 12987084341976450695256) (lf 7895891089861657165840) (lf 864791192066850870)) (node (lf 11142328850567594819598) (lf 1657386792662171752) (lf 7600761203478323494936) (lf 1080987063925211232)) (node (lf 178127595151426) (lf 3187075) (lf 85764860084252) (lf 1004421475300212774))) (node (node (node (lf 151734483877909) (lf 1062968266563715080) (lf 151734483877909) (lf 151734483877909)) (lf 53332287348761) (lf 3318163) (lf 113258019799080)) (node (node (lf 8191210140627507527822) (lf 972870983906426922) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 7315693637) (lf 702640714760290320) (lf 102262903865402)) (node (lf 135252682399894) (lf 135805122822326) (lf 83571205537816) (lf 122610042732552)) (node (lf 15638012103) (lf 3178773) (lf 85769960390684) (lf 122609640030268))) (node (node (node (lf 84628054144109948558278664) (lf 4563861516) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 104575551798932480008470554) (lf 3457393) (lf 109963645501484)) (node (node (lf 12953329817) (lf 129749620326456) (lf 12953329817) (lf 12953329817)) (lf 13282160193960349040680) (lf 1008885487811002384) (lf 113263120416846)) (node (lf 137451705688234) (lf 1056891) (lf 819738703387082776) (lf 118753631862796)) (node (lf 1941725) (lf 3309863) (lf 109961632776220) (lf 1044957723190165586))))) (node (node (node (node (node (lf 155655) (lf 1342275592) (lf 155655) (lf 155655)) (lf 12322920488879339945998) (lf 3359023) (lf 8265105201110486532124)) (node (node (lf 118757994471574) (lf 118753161871372) (lf 118757994471574) (lf 118757994471574)) (lf 9224371956933029675162) (lf 3375481) (lf 1080969471201902636)) (node (node (lf 352291) (lf 1062968266563715128) (lf 352291) (lf 352291)) (lf 16108036296) (lf 900822189719633936) (lf 117661166960726)) (node (lf 33539064438813) (lf 974959) (lf 7896071238244798824472) (lf 129749620613132))) (node (node (node (lf 24740957921293) (lf 1062940778772611080) (lf 24740957921293) (lf 24740957921293)) (lf 1080987069697294480) (lf 3178821) (lf 113254932512808)) (node (node (lf 85837127663781805736280084) (lf 118753161838612) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1810589) (lf 109961363611672) (lf 123153624596524)) (node (lf 90068884532266470469812234) (lf 7584211023) (lf 981863891926204432) (lf 8265123247394833252438)) (node (lf 96718788228421268288241696) (lf 8658034801) (lf 8855401009271242670104) (lf 122609640030228))) (node (node (node (lf 1224996691971784716) (lf 129749620293640) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 103366625961301253300994070) (lf 3359063) (lf 109964048203816)) (node (node (lf 1319063) (lf 1062940778772758566) (lf 1319063) (lf 1319063)) (lf 15101272225) (lf 684626316519211024) (lf 963870383869182006)) (node (lf 16174817455) (lf 16175177961) (lf 702645113075236888) (lf 122610042732607)) (node (lf 12027736550504384708614) (lf 3211529) (lf 981870486713860124) (lf 122609640030258))) (node (node (node (lf 12282175639) (lf 118753161543692) (lf 12282175639) (lf 12282175639)) (lf 14564384969) (lf 3490145) (lf 119855089664040)) (node (node (lf 2214797329) (lf 990885382684377130) (lf 2214797329) (lf 2214797329)) (lf 16040927463) (lf 109960826781712) (lf 1080973874617516096)) (node (lf 31339772715033) (lf 8389615707) (lf 963853888912719896) (lf 14965686284)) (node (lf 12175328519692063694914) (lf 3490073) (lf 900822190524940316) (lf 120952655151172)))) (node (node (node (node (lf 4765048839) (lf 4026630152) (lf 4765048839) (lf 4765048839)) (lf 1695945) (lf 3227955) (lf 981870488727535644)) (node (node (lf 3959660571) (lf 1044953867785797644) (lf 3959660571) (lf 3959660571)) (lf 53332555816989) (lf 3506553) (lf 13422755884)) (node (node (lf 88859811084653856798556166) (lf 129749620391996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7181262891) (lf 981894679593959440) (lf 1080987069293920352)) (node (lf 68723839311917) (lf 2105591) (lf 927851484602286104) (lf 14965686292))) (node (node (node (lf 1140973579) (lf 990885382684229640) (lf 1140973579) (lf 1140973579)) (lf 12470512451469747699730) (lf 3293509) (lf 131948911886376)) (node (node (lf 120957017759898) (lf 4563894292) (lf 120957017759898) (lf 120957017759898)) (lf 778327) (lf 5756068777307456864272) (lf 1008916279371497518)) (node (lf 15704998059) (lf 16040943791) (lf 1080943083728535568) (lf 1080981566635507798)) (node (lf 565315) (lf 8657969217) (lf 981868289972715544) (lf 127550328922132))) (node (node (node (lf 3422724115) (lf 118753161871368) (lf 3422724115) (lf 3422724115)) (lf 9076798002144061571270) (lf 3359067) (lf 119860189937704)) (node (node (lf 1269911) (lf 8560262118987189125158) (lf 1269911) (lf 1269911)) (lf 942181) (lf 6862891436130552741904) (lf 1008916280176803898)) (node (lf 16107700368) (lf 7718199347) (lf 109961363652632) (lf 122606686879752)) (node (lf 127008023109831) (lf 3244301) (lf 85770228793372) (lf 14965833784))) (node (node (node (lf 13745439023113) (lf 1044926379994693644) (lf 13745439023113) (lf 13745439023113)) (lf 15101272217) (lf 3211625) (lf 131949449314344)) (node (node (lf 6509830161) (lf 4026990642) (lf 6509830161) (lf 6509830161)) (lf 16040911047) (lf 79172890591248) (lf 1008911877701107776)) (node (lf 66524816023593) (lf 16846119099) (lf 83571205570584) (lf 14965768204)) (node (lf 14698537163) (lf 3522845) (lf 8855301932278463594524) (lf 1004421477447696454)))) (node (node (node (node (lf 1188972292932182022) (lf 129749619933192) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 13893181585) (lf 3522875) (lf 1080949680529866780)) (node (node (lf 14698373275) (lf 91263223513108) (lf 14698373275) (lf 14698373275)) (lf 1567305453124927516) (lf 3416479) (lf 1008923970718318636)) (node (node (lf 15436529831) (lf 1062968266563715132) (lf 15436529831) (lf 15436529831)) (lf 15906726059) (lf 109960827469840) (lf 131954818121840)) (node (lf 516155) (lf 2056439) (lf 1080973871933161496) (lf 6375833620))) (node (node (node (lf 5301723147) (lf 115454224252936) (lf 5301723147) (lf 5301723147)) (lf 1777875) (lf 3244363) (lf 95665565057064)) (node (node (lf 270351) (lf 127550328635412) (lf 270351) (lf 270351)) (lf 1827031) (lf 6862873421732043227152) (lf 927837188803641390)) (node (lf 59927477723149) (lf 70926084186217) (lf 6862891440528599253016) (lf 1080983765390327898)) (node (lf 21743837250) (lf 17248821441) (lf 1080947481506611224) (lf 122606687027238))) (node (node (node (lf 1243008891927830546) (lf 990902974870536200) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 9076798001593970114710) (lf 3244381) (lf 13422788648)) (node (node (lf 1564823) (lf 93462515351594) (lf 1564823) (lf 1564823)) (lf 1917158) (lf 8043483056850111528976) (lf 8265069188806141919290)) (node (lf 93696104730989123407757334) (lf 16577781975) (lf 1008889885857480728) (lf 14965833736)) (node (lf 126458200129735) (lf 3457297) (lf 963856087935975452) (lf 118760074313784))) (node (node (node (lf 48929945329673) (lf 1044928579017981964) (lf 48929945329673) (lf 48929945329673)) (lf 51133398278219) (lf 3375473) (lf 864791188308672556)) (node (node (lf 12953329821) (lf 118753161871416) (lf 12953329821) (lf 12953329821)) (lf 9076870068535266164902) (lf 927820693310373904) (lf 981897981886939214)) (node (lf 33539064487979) (lf 14020102025499227422780) (lf 8264961083723387158552) (lf 111057050353676)) (node (lf 1810635) (lf 3490079) (lf 1008916278163537948) (lf 1004423676739420234)))) (node (node (node (node (lf 2885787659) (lf 120952453234696) (lf 2885787659) (lf 2885787659)) (lf 1974497) (lf 3473729) (lf 100059182366760)) (node (node (lf 51129237020685) (lf 972870983906312212) (lf 51129237020685) (lf 51129237020685)) (lf 14832853149) (lf 3539325) (lf 1080983764853276716)) (node (node (lf 57728185999369) (lf 1044953867785797700) (lf 57728185999369) (lf 57728185999369)) (lf 68727060930605) (lf 963849493148254224) (lf 8265123242996786741326)) (node (lf 1564859) (lf 8658067577) (lf 8265069170114444247064) (lf 108858027065364))) (node (node (node (lf 1187857) (lf 111055640920072) (lf 1187857) (lf 1187857)) (lf 48934106587207) (lf 3539279) (lf 100063880069160)) (node (node (lf 188431) (lf 8707628905994274553894) (lf 188431) (lf 188431)) (lf 106390194929471084095537184) (lf 8043465042451602014224) (lf 1008916279908368438)) (node (lf 11745452199) (lf 1657395039200723052) (lf 8043483061248158040088) (lf 1080987064193646688)) (node (lf 1630279) (lf 3219847) (lf 819740897712603164) (lf 1004423674323501094))) (node (node (node (lf 3691192343) (lf 1062977062656868360) (lf 3691192343) (lf 3691192343)) (lf 66526426882073) (lf 3375457) (lf 1008923970718318632)) (node (node (lf 2214830105) (lf 990885382684344362) (lf 2214830105) (lf 2214830105)) (lf 1892455) (lf 702640715028725776) (lf 927851487286640704)) (node (lf 1107989974220062870) (lf 66527500640313) (lf 819738698689380376) (lf 122610311200776)) (node (lf 15638143177) (lf 3195157) (lf 85770228826140) (lf 122610311200828))) (node (node (node (lf 84628054252200188107210772) (lf 118753161838604) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104576584825608357357961242) (lf 3482023) (lf 1008908577555300396)) (node (node (lf 15100813465) (lf 118753161936952) (lf 15100813465) (lf 15100813465)) (lf 13282196222757368004648) (lf 1080943082922672144) (lf 113263120449614)) (node (lf 137451705688218) (lf 1056879) (lf 900822190256504856) (lf 122610042732556)) (node (lf 15839494346) (lf 3326247) (lf 7896134290838605381660) (lf 1044957723592818776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 91262015340552) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12322920488879339913230) (lf 3408175) (lf 8855401011470265925660)) (node (node (lf 118757994471574) (lf 120952453562380) (lf 118757994471574) (lf 118757994471574)) (lf 9224371956933029609626) (lf 3424633) (lf 105561169854508)) (node (node (lf 417827) (lf 1062977062656868408) (lf 417827) (lf 417827)) (lf 7315742795) (lf 7600896307069098344464) (lf 1008926176720978010)) (node (lf 68723570860077) (lf 909375) (lf 8265006119719660945432) (lf 91265840758804))) (node (node (node (lf 1206980094371930122) (lf 93462246801416) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 1728595) (lf 3195205) (lf 117653515894824)) (node (node (lf 85837127663781805736280076) (lf 120952453529620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1826911) (lf 8053424163) (lf 131949449314348)) (node (lf 12483674283) (lf 7584210991) (lf 8855446040869469945872) (lf 8855446079352376918102)) (node (lf 11806492703664705601568) (lf 8658034785) (lf 963853891194765336) (lf 122610042732564))) (node (node (node (lf 1224996691971784712) (lf 4563894280) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 103367511432038939215151126) (lf 3424599) (lf 1008911876090232872)) (node (node (lf 1319055) (lf 972868784883204134) (lf 1319055) (lf 1319055)) (lf 9445746397716005191840) (lf 702640709391581200) (lf 1008906380142968886)) (node (lf 12886327440) (lf 1974509) (lf 83565836828696) (lf 14965374984)) (node (lf 98531217821735768159698950) (lf 3260681) (lf 1008892084880736284) (lf 122610311200818))) (node (node (node (lf 14429659287) (lf 765703198936973324) (lf 14429659287) (lf 14429659287)) (lf 14564384921) (lf 3514795) (lf 1080987063388209192)) (node (node (lf 4362346521) (lf 8560262121186212380714) (lf 4362346521) (lf 4362346521)) (lf 16577798375) (lf 981863889644093456) (lf 109964048662592)) (node (lf 66524279136297) (lf 8389615675) (lf 1008889885857513496) (lf 6375800844)) (node (lf 12175256455500754599946) (lf 3375389) (lf 837755300651417628) (lf 122610311200836)))) (node (node (node (node (lf 22541129293831) (lf 118753161478152) (lf 22541129293831) (lf 22541129293831)) (lf 1843407) (lf 3506487) (lf 8855446047466539712540)) (node (node (lf 6107144219) (lf 1062968266563715084) (lf 6107144219) (lf 6107144219)) (lf 68725718605853) (lf 3187075) (lf 13422788652)) (node (node (lf 88859811120682653817520134) (lf 1044943972181000252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16040960235) (lf 1008916277358231568) (lf 123158725066848)) (node (lf 68723839311901) (lf 2105583) (lf 963880281621315608) (lf 4228317204))) (node (node (node (lf 1140973575) (lf 1062942977795899400) (lf 1140973575) (lf 1140973575)) (lf 12470512453668770955282) (lf 3342661) (lf 8053424168)) (node (node (lf 120957017759898) (lf 108856349261844) (lf 120957017759898) (lf 120957017759898)) (lf 778319) (lf 684626310882066448) (lf 1080973873409556526)) (node (lf 33538124898317) (lf 16040911023) (lf 79173159682064) (lf 8855446081551400173658)) (node (lf 581699) (lf 8657838145) (lf 8855446045267516456984) (lf 127558314950676))) (node (node (node (lf 5570207763) (lf 120952453562376) (lf 5570207763) (lf 5570207763)) (lf 8191327264458147414166) (lf 3391835) (lf 123158724870184)) (node (node (lf 1269903) (lf 8707836071577133973542) (lf 1269903) (lf 1269903)) (lf 827427) (lf 900805697044971536) (lf 1080973874214862906)) (node (lf 11289920813158002606098) (lf 8121147479) (lf 927825091356852248) (lf 14965686280)) (node (lf 1035945575865450695) (lf 3326221) (lf 783712100156801052) (lf 122608834625592))) (node (node (node (lf 48929945346069) (lf 1062940778772611084) (lf 48929945346069) (lf 48929945346069)) (lf 14564270233) (lf 3342697) (lf 131949717749800)) (node (node (lf 6510092321) (lf 127550328602674) (lf 6510092321) (lf 6510092321)) (lf 16040911015) (lf 79173159026704) (lf 1008911877969543232)) (node (lf 66524816023577) (lf 68726792364093) (lf 900815593186639896) (lf 6375899148)) (node (lf 15772377291) (lf 3359007) (lf 927851484870721564) (lf 1004423676470984774)))) (node (node (node (node (lf 1188972293469052934) (lf 93461307097096) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 1843401) (lf 3350935) (lf 1080949680798302236)) (node (node (lf 1286173) (lf 91263491948564) (lf 1286173) (lf 1286173)) (lf 15101305051) (lf 3441021) (lf 1080981565829988396)) (node (node (lf 31338833174537) (lf 1044956066809086012) (lf 31338833174537) (lf 31338833174537)) (lf 15772246187) (lf 8265069165716397735952) (lf 13422788728)) (node (lf 516151) (lf 2056431) (lf 109961364307992) (lf 14965768212))) (node (node (node (lf 5301723143) (lf 120952453480456) (lf 5301723143) (lf 5301723143)) (lf 1810643) (lf 3359055) (lf 864791188308672552)) (node (node (lf 221207) (lf 129749620326420) (lf 221207) (lf 221207)) (lf 1827023) (lf 900803498021683216) (lf 8265105211006091182126)) (node (lf 1433647) (lf 13577380161132323242088) (lf 7084252369413516525592) (lf 1080983765658763354)) (node (lf 178127595151426) (lf 141303352131776) (lf 1080947481775046680) (lf 122606687125542))) (node (node (node (lf 151734215417874) (lf 990907372917112840) (lf 151734215417874) (lf 151734215417874)) (lf 1777753) (lf 3277149) (lf 1008919572671741992)) (node (node (lf 1826967) (lf 93463052222506) (lf 1826967) (lf 1826967)) (lf 7315726437) (lf 8264843985735028801552) (lf 8265105217603160948794)) (node (lf 104465886920854) (lf 16577781943) (lf 1080947480969150488) (lf 122608834625544)) (node (lf 126458200178887) (lf 3490065) (lf 1008892084880769052) (lf 122610042732600))) (node (node (node (lf 48932092846101) (lf 3758505996) (lf 48932092846101) (lf 48932092846101)) (lf 67626206978123) (lf 3408241) (lf 109963377033260)) (node (node (lf 15100813469) (lf 120952453562424) (lf 15100813469) (lf 15100813469)) (lf 1908841) (lf 963849490866208784) (lf 1008919579651211342)) (node (lf 94905178124558541550600218) (lf 114852675792889672121417788) (lf 8855256894083166552088) (lf 115455096930316)) (node (lf 1941707) (lf 3522847) (lf 1080973872201596956) (lf 1004421478253002834)))) (node (node (node (node (lf 5033271307) (lf 129749619998728) (lf 5033271307) (lf 5033271307)) (lf 1843345) (lf 3506497) (lf 102258474057768)) (node (node (lf 51131384569877) (lf 4026990612) (lf 51131384569877) (lf 51131384569877)) (lf 14832853149) (lf 3359103) (lf 119854821228588)) (node (node (lf 1333122668064743432) (lf 1062968266563715140) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 13429734148749317144620) (lf 8265123208911926280208) (lf 8855446074954330406990)) (node (lf 1564855) (lf 8658067569) (lf 927825094175735832) (lf 122608834625556))) (node (node (node (lf 9346855575561) (lf 118753161838600) (lf 9346855575561) (lf 9346855575561)) (lf 48934106488855) (lf 3162451) (lf 109963645501480)) (node (node (lf 516119) (lf 91263492096038) (lf 516119) (lf 516119)) (lf 12987084341976450695200) (lf 8264825971336519286800) (lf 1080973873946427446)) (node (lf 11745452175) (lf 1657395039200723048) (lf 8264843990133075312664) (lf 123153624793184)) (node (lf 47834057990151) (lf 3285391) (lf 837755296490520604) (lf 1004423674591936554))) (node (node (node (lf 5838675991) (lf 93461307097100) (lf 5838675991) (lf 5838675991)) (lf 66526963769369) (lf 3408225) (lf 117655797940264)) (node (node (lf 2214830097) (lf 1044928579018096682) (lf 2214830097) (lf 2214830097)) (lf 7047274567) (lf 79167790317584) (lf 963880284305670208)) (node (lf 35737953558569) (lf 13872528070710259417144) (lf 864774695634173976) (lf 6375505932)) (node (lf 127557845983430) (lf 3277077) (lf 900815593455075356) (lf 122608834625604))) (node (node (node (lf 84628054252200188107210760) (lf 120952453529612) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 120410684874907) (lf 3506545) (lf 102262634922028)) (node (node (lf 12953329809) (lf 127550328700984) (lf 12953329809) (lf 12953329809)) (lf 131957033582792) (lf 79172890624016) (lf 1008923977697722454)) (node (lf 1126004372998013082) (lf 1007735) (lf 8264979098121896673304) (lf 120952655151116)) (node (lf 1695823) (lf 3424553) (lf 8265069172313467502620) (lf 1062972122102333528))))) (node (node (node (node (node (lf 2617319431) (lf 93461307031560) (lf 2617319431) (lf 2617319431)) (lf 13893198023) (lf 3506479) (lf 8265123215508996046876)) (node (node (lf 14496768150) (lf 127550328635404) (lf 14496768150) (lf 14496768150)) (lf 1810525) (lf 3449251) (lf 123158724870188)) (node (node (lf 1368103) (lf 118753161936956) (lf 1368103) (lf 1368103)) (lf 7315742763) (lf 8855274904083629555728) (lf 1080983770759037018)) (node (lf 68723570860061) (lf 115457138689183988937637950) (lf 8855301930079440338968) (lf 122606686879764))) (node (node (node (lf 1206988890464952330) (lf 93462515236872) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 50033618214931) (lf 3227973) (lf 119852807585832)) (node (node (lf 10738704538) (lf 127550328602644) (lf 10738704538) (lf 10738704538)) (lf 794719) (lf 13422788643) (lf 131949717749804)) (node (lf 128655344124075) (lf 7449731119) (lf 1008885489422041104) (lf 1008923972597448790)) (node (lf 11806492703664705568800) (lf 8658034753) (lf 8265123213309972791320) (lf 120952655151124))) (node (node (node (lf 1224996691971768328) (lf 108856349261832) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 103367511432038939215052822) (lf 3490135) (lf 105561169854504)) (node (node (lf 1564833) (lf 990883183661121574) (lf 1564833) (lf 1564833)) (lf 843877) (lf 702640709660016656) (lf 1080963974181027894)) (node (lf 16107700398) (lf 1974505) (lf 819738698689347608) (lf 6375505928)) (node (lf 118211393167559) (lf 3326217) (lf 1080949679992406044) (lf 127558314950706))) (node (node (node (lf 14429905047) (lf 91263223513100) (lf 14429905047) (lf 14429905047)) (lf 119311441666201) (lf 3539297) (lf 123153356161064)) (node (node (lf 6509830169) (lf 8707836073776157229098) (lf 6509830169) (lf 6509830169)) (lf 15638257863) (lf 1008885487810969616) (lf 109964048695360)) (node (lf 66524279136281) (lf 16846250203) (lf 1080947480969183256) (lf 14965735436)) (node (lf 12175328513094792527882) (lf 3391773) (lf 900825489059872796) (lf 127558314950724)))) (node (node (node (node (lf 22541666230281) (lf 120952453169160) (lf 22541666230281) (lf 22541666230281)) (lf 1974479) (lf 3359035) (lf 1008892086491807772)) (node (node (lf 12550643867) (lf 1044956066809085964) (lf 12550643867) (lf 12550643867)) (lf 68725987057693) (lf 3219847) (lf 1008919572671741996)) (node (node (lf 12215238823) (lf 1062958370958917692) (lf 12215238823) (lf 12215238823)) (lf 16846266603) (lf 1080973871396290576) (lf 123158725099616)) (node (lf 68723570745373) (lf 2105567) (lf 981894680130830360) (lf 14965735444))) (node (node (node (lf 3154255887) (lf 3758505992) (lf 3154255887) (lf 3154255887)) (lf 14698602707) (lf 3162439) (lf 8321859624)) (node (node (lf 14765236378) (lf 111055640952852) (lf 14765236378) (lf 14765236378)) (lf 1843423) (lf 684626311150501904) (lf 109962840703022)) (node (lf 59927477723179) (lf 16040714415) (lf 702645107438092312) (lf 1008926171352268890)) (node (lf 614467) (lf 17248952545) (lf 1008889887468552216) (lf 129749620613140))) (node (node (node (lf 5570256915) (lf 127550328635400) (lf 5570256915) (lf 5570256915)) (lf 9076798002144061571222) (lf 3490139) (lf 131954818023464)) (node (node (lf 1826971) (lf 8707908129171172032550) (lf 1826971) (lf 1826971)) (lf 106994141370981130044981282) (lf 7600761199080276983824) (lf 109963646009402)) (node (lf 11289920815357025861650) (lf 8121147447) (lf 963853888912687128) (lf 14965735432)) (node (lf 117661570236615) (lf 3375377) (lf 864776894657429532) (lf 122609640030264))) (node (node (node (lf 18143619751945) (lf 93462246801420) (lf 18143619751945) (lf 18143619751945)) (lf 1008925627905540248) (lf 3244397) (lf 8322482216)) (node (node (lf 10805813401) (lf 127550328635442) (lf 10805813401) (lf 10805813401)) (lf 16577781927) (lf 819734300642869264) (lf 1080969472007602240)) (node (lf 66524279021593) (lf 14020102025499227553884) (lf 7084369463003828371480) (lf 14965833740)) (node (lf 129207314800843) (lf 3408159) (lf 963880281889751068) (lf 1004421477716131914)))) (node (node (node (node (lf 1006739467) (lf 3758260232) (lf 1006739467) (lf 1006739467)) (lf 1974473) (lf 3408193) (lf 85770229448732)) (node (node (lf 51129505521677) (lf 93462246801428) (lf 51129505521677) (lf 51129505521677)) (lf 123709890977949) (lf 3473789) (lf 117655797940268)) (node (node (lf 57728185999399) (lf 1062970465587003452) (lf 57728185999399) (lf 57728185999399)) (lf 1941613) (lf 927820696397660176) (lf 8265105228598277226574)) (node (lf 516143) (lf 2056415) (lf 109961364340760) (lf 6375899156))) (node (node (node (lf 5301985295) (lf 4026990600) (lf 5301985295) (lf 5301985295)) (lf 1810649) (lf 3457359) (lf 109963377033256)) (node (node (lf 221199) (lf 1062968266563715092) (lf 221199) (lf 221199)) (lf 1843297) (lf 7600743184681767469072) (lf 900825490804703286)) (node (lf 11142328850567594852366) (lf 13577380161132323242088) (lf 900805697581842456) (lf 119855089909850)) (node (lf 178127595151426) (lf 3162371) (lf 83571206193176) (lf 1004418176765280294))) (node (node (node (lf 151734483853330) (lf 1044953867785797640) (lf 151734483853330) (lf 151734483853330)) (lf 66526963769431) (lf 3342685) (lf 113257751363624)) (node (node (lf 1826959) (lf 909820588183715882) (lf 1826959) (lf 1826959)) (lf 7047258181) (lf 8855139796094808195088) (lf 1080966173472718906)) (node (lf 135252682399910) (lf 16577650871) (lf 83570937102360) (lf 122609640030216)) (node (lf 14564270279) (lf 3522833) (lf 1080949679992438812) (lf 127558314950712))) (node (node (node (lf 48932092846089) (lf 4026990604) (lf 48932092846089) (lf 48932092846089)) (lf 51133398212635) (lf 3441009) (lf 100063611633708)) (node (node (lf 10805780625) (lf 127550328635448) (lf 10805780625) (lf 10805780625)) (lf 66528037642281) (lf 981863889644126224) (lf 1080977173689270350)) (node (lf 104466155389082) (lf 14020102025498287898684) (lf 819738703118647320) (lf 122609640030220)) (node (lf 15906611403) (lf 3162407) (lf 109961632743452) (lf 990907373118521426)))) (node (node (node (node (lf 5033517067) (lf 91263491948552) (lf 5033517067) (lf 5033517067)) (lf 1974417) (lf 3522881) (lf 105557411594280)) (node (node (lf 51131384569869) (lf 4563861524) (lf 51131384569869) (lf 51131384569869)) (lf 1843421) (lf 3383707) (lf 1080987063388209196)) (node (node (lf 32438747504683) (lf 8707908156658962727000) (lf 32438747504683) (lf 32438747504683)) (lf 13429788191944845590572) (lf 8855419019271705673744) (lf 1080977168588996686)) (node (lf 1564847) (lf 8658067553) (lf 927825094444171288) (lf 111057050353684))) (node (node (node (lf 18143082815497) (lf 120952453529608) (lf 18143082815497) (lf 18143082815497)) (lf 47834326425623) (lf 3227987) (lf 1008908577555300392)) (node (node (lf 86441664369572614215221262) (lf 91264028966950) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 12987084341976450662432) (lf 8855121781696298680336) (lf 109963377573942)) (node (lf 8781505959233624260750) (lf 1657395039200706664) (lf 8855139800492854706200) (lf 131949717815408)) (node (lf 12027664488512300269574) (lf 3350935) (lf 109961632088092) (lf 14965768242))) (node (node (node (lf 5838659603) (lf 3758260236) (lf 5838659603) (lf 5838659603)) (lf 1549291054346977304) (lf 3440993) (lf 1008926169741606952)) (node (node (lf 4362346525) (lf 1062942977796014122) (lf 4362346525) (lf 4362346525)) (lf 7047274535) (lf 819734300642836496) (lf 981894682815184960)) (node (lf 35737953558553) (lf 13872528070710259286072) (lf 109961363685400) (lf 14965440524)) (node (lf 1663051) (lf 3326229) (lf 783712105391308828) (lf 122609640030276))) (node (node (node (lf 84628054252200188107194376) (lf 127550328602636) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9224371956933029675210) (lf 3539313) (lf 109964048203820)) (node (node (lf 15101075617) (lf 129749620391992) (lf 15101075617) (lf 15101075617)) (lf 16108036326) (lf 79173159059472) (lf 1080981571735781462)) (node (lf 35738222026781) (lf 1007727) (lf 8855274908481676066840) (lf 122610311200780)) (node (lf 43435743043599) (lf 3162411) (lf 927827293198991388) (lf 1044957723861254236))))))
set_option maxRecDepth 524288 in
private def p14661 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8bc1418393049d264e0c689929333061c4cc49b5805e010a4a2c28f073e070a15ec46108d20f4c22d894f005e0c944a282bd023201124d9c18d133526c604589af86ca05d24d6c3a1034a0dd422a8416932302444c849ab81da12324d4c9790675269e15f897100f9269649182be9347034404049a1806e08124cfc31b08f1267614789829337037c147848c93070384011893d1306118405b83d3008526661b2828f073e265e22e845506e525fe191897e932b06944c4804287d70fac24d449f893e070a4c9c3a103491266117827e83a70bc40e94415882a12624c8c1eb0509260e0708982931f03bc0544977930a080a1bdc36508420c9408f8473129e103c4bb8136867f07ac049836b05090ce619f837b0671263606f898b875606924c4c3d50839261e1d681a4930b077c0fd4983927a25364a680a4930300141ec8054891b0eb4246497f8062080a4bec3d3008925ee04580a488ff107c23f4079817601e24bcc96b057d25de05b817492eb0c8c19e4973838625ae231847c92a710d41e7494184d60b12492c3270271151e02283d787ae0cf213dc36304f5128615d849f86ea127622a845c892724f4248c923008912360d2841d08c6070a245c3b708b5121e0078023008d12060078023100511ee492893c870f02fc1c3447980860cec1ebc3d708fd11c6018804488cb0e7c14782ba8827104c23340a181ba02820dac1ab0369113e12d848a88430e744a941918322250215ec19712d5057e2a3815e837306ac0dc41a78322069a09bc197026d0486081812083870a9c15e4195835a070a0a9c19502a50436080810c821704040854139832e04e20f3c1af03cd053e082814e834706440d1422b836208aa0dfc1ad037d07060d681c0838b06b40e24229836208a213cc2a904f1080e156820287db10841f6441f8842107a209c42108250f5e21083d6817f119405f443988ca10e220ac465089d0f5623283d4879b10541e643c7882a0f1a234c47b08f110de23d8436888b121c222445589261242208c49308210fce24f83f2876f127c1db444b893e112a221c49f088510d624f8434881f127c207445388e21152224c471089110f624084528867120421943cb89020f2a167c48d059d0016246800487eb123421e438789420e1a1f9c49d070d0b3e23482ce817f0fcc05f43f187e202fa1f6c3f5017d0ede1f680be800b0edc0024175832605d213dc2a904f50916155824484870aac12142478556091a100c2ad04010816156820483cb06bc0f241e9835e07a20f1c1af03c508b60d8822c85770a9c15d42b9854e0ae240dc0ed103524f60758408925f0eb449e445986161162058c0f50161123e0d6848e8337066c497413f833e04fa104c2b5041109fe158827e82af06740ab415b833a056a0bcc19b02f105de0cd817684a70acc129425185660942127c2b3049d05560ce815482b306740ac424b8566092a126c2b3049906a60cc81a8858b0abc162428385620a0a140c2b105010a161588284889b0acc2264933833a24ca4b8c45f07c3121c1f042e992b2044c17481dc92b7015c4ad893687fb121c1fe444788ca111a4a3c2f103a9206e15383ad05750fae21083ea8c6b03dc04040a18046251c05042bf854e0afa2b7c19d00c605522a4c45f090b121c24245478ade18d42a481610a8d18d60b681670c6915be0b7816502d615ba2bbc5771036027404f88029037206c04c880e92df0ba417f45779032202c04d884c836f06ac02a895b036d057e0af857692db0acc1a981c904a11ae62ca800f0a2105ee0cd817a8c730304065808082bf1ae40b4815f0c711ae632381630d7117860b185e08b13032406a80808aef15dc2ab815d0b110bb617782ed07310536082814c925303bc04044039252100a4b5c02f027105f60cd817c92d3023c0564967862a04aa4b2c2d705f5048e081801b02450ee609883b8924324840ee496384b6096438649618a821304011856890c7218c03b807310bd218e43d807110c5257e412889700e6236222cc103003e048a0dcc2d903710ee616c83070356040c00d83b888571164215495d9276256e21683df882a0f7a4acc2f10225255e0cc83b301fe06a24aac325032e00bc09b4953864a0c6c19d4409854e0ea415e4089891a1022043c087018602220dac1b5002225461e18424927b064449e494f893e100a4a6c45d07cf124c1f3494b87520a9c1918205067a25264948434928f02dc0214945864a0cf24a1c325021204e24a0c2a701da24f415e893f883a118e2328462927b03b40d3432983360da4194839881630abc15082c4815f02bc06080b09277012c02b448f85c2002c0e143c3891e0f0a49cc305063924de0d581b8926b0c1c098831c88df109c1ffc48108dd0ee609183ff0772108c0dc493386ae019c0ac443188621234211444d86ae019c12743dd88e20f721f7c0bf089a124c1f7448b80ba0d3403e836107c70f8c232848a85fb076c17e4931860a0c7a497c36902f124b615a832f04110fee0318080877f0efc1fd492b870e0cf424e8929893e11ca235c48d086110be1dc842e888312341ff43bd877a11021ddc3bb08d50fde24683f68817102c200c4810801249e16f82fa924b011c491c46107a711ec1e941a583220692490c1d3041607521c8c3910712023c0bd41b3835606ca0d1c0ed0345) (ReplayFast.packedGroup 6 0x1d2c0dd82f503ba053416b8937085a0f1c1ef8423055e0acc15882b50b1a163c2c58591094608e41188011009a27b43fa4011837a06b4152805300660014070808d03c208f43a187590fea004411f802107e108f6152823d04761d041f7827884630ac4159823084730acc1588287035f08c411c414d81121d2c0dd80d5055e0acc06482f50fc21e2c3a981dd010601cc2c689ed0b21022617a83b9029a0224119874b0fbe01343a987cb00e2286c1e283dd00a90536044875302361f2a044c483035e1d1416b82f50772013449b8423085a02241ef814d0f7e284c3b14745835e120c16b82f5077201343b38937085a0f7c3a88a130e891d9e3a582d712a2286a0a6c04d069606dc0b1814c835f120c16b82f50ece06bc0268937085a0f7c50987c8890708cc3b787768887110c241476f85ea06bc16b8937085a0f7c3ec87c3013224ea3a5c74b05ae09da3a5c2770e960bd41dc87b700e21dba3dbc7b7036d09de15982b504ed1ede15982b1009a08c43ca47b3809a28223d8c0990a5d1e861e183da8f2b0acc15a87b7128e1fa23c5c2f507711d2e15982b50eaa251c3a5476f85660ad43e689470f6511ee075847a8ebf1e8430a43b9835e1d7c3b741af835e07d41dc4789825a1f5a1dcc7b1035e25543c4878b0f320ee40b987948f431cd4145873a87db24dc4e98028859f0b7c0038119021509ce16b893684070c4c09541af84e61e843cc878105ae24dc21181af040607e43d883050f160414167834b046a1e8a16ec0230d1d080e15982b505be0b743c389470f39025e1f68202804b025c01f80248f6b00c40758387934a011213bc7b5128e1f7213ac27704ea0e1a3ddc03b12c91ee615982b50f72251c3f547ad8f76251c3f643c986260c82139c7810192033c3d487a101521eb41e483f50f2a1e2c3c7809f04e61e8c11987a506b617621e4c01d07921e543ebc09f00511eb63d487a10f5a1ec43ca812d0f120c4c1cb80cf02f604aa139c27314511eb63c082d50f3224dc21383ff0f5a1e523e3c17308b11eb61b6813312611e063c087ff046e1fec3fc87ad00ea1f5a3c0c7e70f0206cc21683df0f8e1eb4025809b00ad1c6612e8718889f05bc2274431886206e23fcc7810fce1fe43ff87c70f5a012c04d805307ba27be21481b292ab0ac415a8035862a07c2019c033006a0012493c45506e116ae15782b1124e14ee29d89550b4e0a3c2d5495585160a342d849278192033c05547f98fce08d43d687f90ef701343b8c1b3145610b209bc037026d1dae1d4893d0ec325ac19e42f9885a0f1c17c8a1c8ebf1e043af82d7126e10941dd876b0ee21d823b5c77b06b61d9a3afc7810ed60b5c49b842d07be1d7c3b1804b00ae027411b877e8ee31d9c08d874485f310941dd842d078e108c21782dd1462002417c895500251d8616b82b3056a282c3b88947124e1d821bbc39f06ed14ee29d89ef0a79273e4e782f885f70b5c1ad811705f5146e50b851a804f0074013404f8362013c00c800483cf00740f34a3185ba00240e041e7860a079a091c3070262048a517c2df13c128b616e82fa94570f7c02a4a2980a20d2c1164a2780e60052512c3a7034d0efe1df842c944700141ec4a2187ee042a18ec307063911be49b846f0639287e16e82f892a3254449b4965926e254400943e3823610b421283c7077600540b3896480f70f8c03d4a1d8012005250dc009143301c400a49b98036009a185c30b03cd10364dc840c942f096c12e85188a37146c26082590a4d285603b80149427026402b4a1188e60cf2507c01b0051283616e819580120652505c2dd12c908ae1a580510455282603a805493ef096c4fb4a0783260d941f9499581d22652502c36506e9280e17a81dc938300dc4e0449d80ca020a1b7c49d06dd02b607880ac9403001c00a89ff92a206ca4fec09306d60a0a4cbc39f132d26264c481a693f70e7c14481c2938f03ac4e349f981d60afa4d8c18f023e26c24fbc05d069a09124fac1850512245a4f9c323067527c6421807311512536070808d0516253415d49e982ce27a20a9c16700b60d3c0a949638b22258c37e497585ee25d24d3c0e7134d27be14485428e0327b4380825d0b1927b612b82590b2927ae1a6835e93d3016c20b49e7845e092a20bc3a501ce09744d34411811e029a0bac1750822105a4e8c9d1126d261e076898693870fcc4e149e5806203744a2c94513c7248c02143f187e2010a036c0eb054e01141e783d3076e118403682be849f08bc127448b854e096402e848b057d2786003810c93bf03844a249dd86c60dd221bc43708c126be0338250932f265c15d495581c626ba24fc39f093d127624e81c2880b047c4aa840502e9276e15180cb131d11e605d80448877008c23c43ed87da10ea4ecc95300890fae1f580a4880b104420249d7845e11324eac02713a70f3421649d185f6273e1dd8424939b127415d429781220a5c056424384b2017415f82431397111422f49c981c6003c02249c78062010a4d7c323006211e24a1c08b135d100e192894308060cea4d7c187135d271604880ac87e30f4c1f849c388e60cea4b8c0ef010901fe15f897100fd26f6192802f08b611844a783d308d225544de804293830c9c1014137864e04da4dfc0f312d126f6098833a937710744dcc463057d0da61b4817c936f)) (q (ReplayFast.packedGroup 6 0x113e1d182f7089d29461918986933326644ef4a4f88c20f4c4e3492d807224b2055c0f30155285e30b816f0a85285614780e1093d1f363e685668a9f17142e4825d0a5d10f62a7843c93b3072416949cf84ba15523a2c2d705be1d124dec0e10516070a4bbc0eb12ed263631084f1001e157a4aac0f907f524be03b8a1c8fe7001c08a8a1487d7081c0e84315862a04a2059c3470605011e14683ea80830104059804682ff00c44ec81ac82eb05fc4c6808b02e91f96018894a8fb7045408c83608f8b28d417f47bd942e24f23d6c16b125d1d861d4876114751ea61d489bd14751dfe16882fe833f08c40888356833306640cf8145828e087c0a2475b81ca03a425e431f860e0c7a082c7e50eb61fcc4aa87bd0efe006c082475b8fca1dfc00e81058f5206ac4e787c50fb6041404c805707b200143d6875a948f01543d0c7a1002927564ea89368f5b0acc15a800700121eb24e7c04b0f89265e14780e1132d0cde1b8837f066d0cb60cf832d0731126e17381cc86d72934523828485bb0b7428a41ef949a0b4c0f782848127024c1b5817a834b126c20f81a483db07b44e74a4d86ce0b4a525c2e505a5292609d8110948f0c441694a4585560a9c36a8693030a1c9a0f2c2ad055207924f0c2ad05520c140f141e5803a0792114c2a90556013411443e385be001c21183e307ee27824e5c40d1396091a193c037064d113e071800f089d03fe14a826b01fd074617881d094870d4c1284a418b7e003c29b40a581ba063c01180a4924b03a40c581a48877037421d47d5806e24923e9c7d50fa603624ddc3ad01da26ea4c4c0e9131128fe1a6825b06c128f6074800f1313262402247fb80ba096c3fd4a3b875227e251cc16d125d28de33f816b0d1527064b3813e880f08740a54327864e27042038138946b0b441904a3381ba063c01183ea861f0c3c19044078872101a4fbc0110f0126861d4839f0ddd1fe6396873b051a18323dfc669051a171235bc32713410d5e1ab87f882230bc40884275855209d204bc2ad012d100e0cb84028d2f27dc206416182c2196e32d816502d61ada32dc6bf02ba1b922b1c6970f7e158a21ec6670cb6096c2a9428381960a0a148c937052210f42134a2f8c52151412e862c945705ac2d7433585ee0cd24b9c3a912e60cea0b0c6430ca2058431b465d8c8619440b6854a8a9f19742ab82570a9d197612e865c945319fc0c886869317204408b8804919f187c31681610c35216e30f854502da18b2411c8cf10b6045c41148cf82360454467447f906e22f408c88f68757190c31081890b7d0c2e4c5847f0755007e00f830a8ce705ac0b286729067012c026883293db230448081191079246e328864d04ba152a16ac2d505b2246a06fc0df13d927de1d4876080f7059c03d49a98752039c4d449ed93ee27b2511c2510e010ae615c8a1792d60ce24ddc9bb125d261e1d489a8927f03b41d682bf127e261a039c07311390eae1d5833a92871a1c12e855e81bf27dc07280df0a79104e4ef84131285284e5098181031a1792509c61702fe1b624c7c091131d282e005810c941309a407f446d87be11b23f6c0fb0fd9274607682be932727440bd451b80d2146a394c28f1325168e3948a090b4616b2504c25d04b61c922d1c2570b45281e371871102da164a4fbc0ed01c2039c29a49cd855627324b1c2310e010bae17581cc8e031c044b149ed8b0a036c2f449eb874e0eac38846dd84ae1b724e9c2d912c927460658158939f0a6413f407b80b60d3c03d49cd869a281a4d7c22513ed0c361868320934f0a8c05742e385c60bfa4d2c5d7031a1a9a4cec06504ca093a4c9c9cd140926461cf89a692f706342ea407b80f60d7a4bbc3a5057d0dde06d839b051e09744e6837692770184122493181ce038c273476b85ee1daa32ec2590cb9206e06082828faf1f5c38541a3851e06340d1476b81ce1daa19ac3a306691ffe070818312f5054e1d281528ff70d34123415381ce054a206c3a9057d0ae61d482b882a7054c12e840c8ed70ea43b582be8ff3019c0ad47ed853e25023dfc7bf0d2d1fae231843905720afc14380b312ed0fae04683eb13b91fa613587e7853e03fa394c7390b66096439447dd800e25923ebc25d0e211f3612e869e8f870e94073825d057d158e2b282570ac51efe12e825b0d251a5e2b486a104b21a5a3c4c0ed0f1102c613580b08f6f059c0b7861a8d2b098c34a478b8c3618b40b385448347206c49f81a28f130eb44dd81a28edf0d3c1b04335866a0d8424284768ed711843b3c46906691d8e10c868c8ea3288c02b40f181e2029a3a2c9cf126d0efe13983bf059d1d0e16b89d080ff039c03f448b81ce122a243c0dd090d1d0600d878886f706141bd40838516020a17dc2df05f5128e16c8930891b03e40404483854602a21f7c18f13390a96075848c824304c4090429d8312263214bc119145d09e606f8992847f03d414b423d853a26420d1c3ad0345048600d8307024108c61ab89ae8457032c06180a8840300c4100420585be042a029c25700a506461d68190837b0c6c1ce833a835b00c4191820481ff03fc1d982c4829b03cc0d4408986461daa041c08d01c20292029c3a513d5004617a80110771008611d822a802302240088021006701d4039874e80431d6403887d48023022406480d50106) (q (ReplayFast.packedGroup 6 0x1b222d2c6210d160bdc34440cf8b4a0bec1c58393019d1a061bf89ac8a6b14d433f40d98ca618f432680d90b7d19ce19289a88cbb16e4314862f0b121872158c4d70562061c283464587b61972304c9d9046117c63e686a486530adc19445ab83122982232c21f06190cb61d1832c86cf038423241c186ce0702237c06312510c1e183846e89bf0e8c4ba4375873e0dd21ecc4df10b505b60b683d902d205bc375416d8c8a199c0b685528b4b0954511459d8d5e042435f436f873e0dba2c4c1870e51068e2e8868d0d0e068c33f455d8aba1a022c2c687137619fa2c1c1bb0d6d15764bd86a28a6b1a340c685d08a37146c42781151191146e08d8117103d0576339868502ba19da26fc4df0d0a05a42b444df82d605bc2ae44b992861a2a1edc3db0b0205ac2ca44a1917e046441c448b891607b42fc828b0e11123e479887b025a2362236c39f09411056168812887eb00244e843dd90de04bc43b43db82de05a437243d9945616121e2c643127e19321e1c6431376193211dc0710ab1008611d802087832244409811910d90ee6099812f0736201c08c8864873704cc097887287330e64099812d11bd0e6647c813111a50e5e46c8903026221ea1c7c26509390b3607184d4859705bc0b384de81a70b3416540c7818e034c04043618c7e0d94334435987460d82196c3a507361cea0dbc31b036d0ca63af828f05121822064c0c905a50bee12a8962819f033c08942ed81c2037427342e186a60b4a082c1050e190abe157881d00ea2162166c863100601d440642cb90c6202211cc51b04710ad61d183a50e1500ce1ac8032850b01dc142408584d602120cac19511f10ace01185e68563135c28385250e5214aa066c0cd018b031405342af80ee01c445b428580e222c2039c83700e623ca0cac1951231092614282490bcd0a160c581890bf109de003801312ca0f041638a208493063c373423b8492073a116ca4d050907b614782890be1078606289a2833b06740318020839b28e43e141c1845e07b20dbc08d073a063c14689dd082a09ea0d7c13b0629065645a890f10a206541e3842d04e6242a0cac00902362862082c6bb02ce164206cc365030e265a06bc0f3082103562348a0314c90046008832c819f004417640c980220ca2019c0110731008606c8011835e041411a823700221d3c3a487530eae09dc3ac4011835e041411b823501ae035406480cf00221f3c3e587d30f1e00cc3bd4011835e041411b80c901aa021411a8397071e033c00887a30fbe1fd403889ff0fe61e5450d877703521f6405380990a6a05ec0b58a12802300443c081af020a08dc0108007022a06543d2893b009a291a0cac7f307820f1421783dd091e1ecc0e6879c804306bc082823700420acc15a81b7055e09dc1e083c70f0e10bc2168947126e1e74163823b032906de0d881af020a1e9449d87b9009a06dc0048055059a0b2c16382d907b21ff421783f5000a07dc0e0822d03c21fba157c0c901aa06bc0828237010a008415982b500ee09dc3c389470f3a24bc11d85a5071e0acc064816b0352160a13bc04d14cd00863cc82af0f660f641ed83f507861fcc13b80210f8100460d78105046a0bd400883b905620abc3e587530fbe01d43d981170b3a1e82158c011035e041411a80d701aa03240678237056216741398119085a0f8c1e38a270fa50ac63a787570eb20bec23687b2855f06bc08282370fc108e625e84b904ae13020d7c589035e08e415789f702a20ee4038874c847308e415789f7035e1e0408b8589077201c415882730ea50ac615789f705660ad421183f705c21d540eb81ce835f0a1c15982b1035e0abc1dc82330f9e013415787810f9609cc21683df0f92027402b45898192035404082870b550abe11c81db04720abc159858894d3076c18145898b1209ba533c0750ee1296603a81b68b1f163c2c882890b2d24ee06b80d50192033c49d45c38512170a4aec95d126d123e11d848e933f095c38141cd85660ad417381d90399134e26d84d3051213524c9c3430f8924ee3e9875900e21e923a5c3e304e51c660188323133d102e1a683a30815167600380090e950d461a8893a82b31ea44c98159071229622ccc7190b3a095c2cc471984b21c624a2c023128929961d4833c849b08bc1264a6387ce0292519c28d1465298601189949473119c20f8a3894bf06244d54a5d8512192a249c0eb092508b6026822c94b70a5413082c50186093a4e8c2d903691ca607087289257061449543e3822a0f8a3adc3ad13a103b6076875a93430eb44d04729873e1ca252cc0c30351271607989c4870f038c007838687af0ea419183d7138d24961d08924931300c44c44a3d82d228f2529c32301da0c2a502c39d06360dc2495c39d14090cae195813e901f046c40747a987260e2c529817a8edf0e943b741478276051a245c70f0be60a343824375851e0dd222cc20904450e1e1d48031070d0d2e07587a882f30ec40a641778062122a060c17702f203041c481a880a30d2c028440b85ee24aa0b9c36307420dca0a7c345029501460288173029e102c22c4a0b90d204cc462446f85b204c4237495192a20052170c2e11415295e10c814a93c703ac02141c381d6278c0e14547874600c419182f70a8d29560758972940b0c6c5024a53818206a23b5c3230ed5) (ReplayFast.packedGroup 6 0xfe4215893704ef2224099890684b32034099884a84730f8c49b41d5911604cc48841b78aae154c256852f0a9a25dc0118a4e82c720f448088fb077e23020afc1170186057c1cb811b03aa06da08bc9ed022e058c410419f8c9e152c32686510ca60ddc2df412b824a1f14092830304320044092877f047225bc0a4814b026a05b4008812b01ae09640cf8913055e22dc3d8888c833f004412c819f0266241c42588c5050a09dc011852e833f20340cf886884b30964171813310b2045446642e3909604544624259901a0454434423990f6240c09988f282530cbc094412580220494061834502d90756445813111c904961a28124822f045c08a885682c7046c08a88ca824b0d1c008821702da0cc40ea821f0c8a0ec40a1814d024a05640b1807780ee152a0b1c0c902ab05540b1816f0d7d075641e88c1120223ec0e4c1190e8906de48f811b10b1067e44480d3140105b60b6819f11ce04b4489419f826604c4470416d90e22234097888282bf21644068131105104a601c813e819f16fc271864d0ca6279432440778c6e059c3284011802201dc067891b0e02067c0a183db002201dc0618345073101de03b8011043e033c48d870101920d5c094815f076205340aa816f02c61204362415583822582094c011068a01dc067891b002204a40aa41578a1a008c2f94155934e092423f41298732029e0a18415014d033e10b801081930f744c5811b022a21aa053c1250692029c06440c3827615440a281590249029e09287a9028901de1a3801080e7128447e401182520044039893300ee055c0aa838b018606a40ea40778e020b940ee4073934e04a40db8077002205b41c880cf079201cc0538354838305942b840cf8e9e15d2053c129036e05b40088077014e07740e482d307220c5c1e48219038201cc260853b02ca0d6c3de84b0814f0e44380825905c61e044114077836e05b4008839102be04a40cc8959047207743808481021e033c177822f05c6050406580c3014e16bc03b44c18b6e16cc2a083ef098115d6171882284b3097412c81630d85154609d810e890309740b186be86ab15c40b2859483ab057c0a5835702ae1c041aa81d503b90b961788920847328d40894129802205b40db82f50f8a1dfc4b782ff05ca055c0af8239072204ac094809301ae050403b831b05c6285c12e8075090214b203bc7770a7601da11cc2ff036e05b4008896f05ca055c1c8807305c6269c11c42e38636154211cc2ff05ce0c0c17a81b702da00444b782e502ae0e4419c847d08721f1403982e30432052403b813f050e14ec01c81fb13ce077c11c897f0b31154639481650b6d0e461c8825d02c61b1a1c8c5b302ca15d203bc7770f7a13040b284b080e701dc03a860901a500462d1801100e606dc3a485510b5e229c1c888ec8aa31d243a9855103b91d4e16b82d91209168e0088073036e168c2d787528b47004403983c9146a0c840fc89a71242070429d88db11ea04b443e4551873224dc21683df14920f743ac813308fd05ee41b811911790046039816d05ea1f141cc83030efe0bfc095812905ca0b9c0498011071205ec52b439180961dc20bdc141029a06a429d80c30aa10046049801102f60e441da80cb0a7605042a8ca430472168c04485508eb322a447c809900b11d2643c88f1026623fa2d7c59305ee16522b9c8dd104a046445c43dd90fe202408c886687330e641ee88808aa3082c2cc44898b260c6c2cb40738aa201ca024c14b009205120b6c1b709121d643bd816d0f0e16b42d782f702ca15cc0ac857d0e9216c40c289188f0f05bc3bb873906361cf23bdc759091206dc3bd85ad0b5e0bdc3a489048ef701cc3acc489036e1d640b6877b0b5e05942b989330e021e0651a89208ef705bc03b807502c6034c3628159040618223acc489036e15442d685af05ee1d4e43f88f7079204b446e455181a60f242a8454781c6151a024c049027d12260db83030f8a0bfc4b782e502ae12243a785af02ca15ca244c2f500e616b42d7857307460d3c1ae848908d2137c105859a8e9f034c3bb807700ea04cc40c407381a61ddc09980728e9316b418d85b08c13205409688188aa31d644af424b86361c3a0dbc24b036e1dec3a483a9087a246c2ac831b0ea6077421a81c708e627cc2a6424b8ef609740db8749075210f448d866f06361d3c0ee8435038e11cc4f98656836f1dec3c087870e9210f448d85590efe0bfc525860905ce25b412589e702be032c11282350aa202ac0db852e8f0f1e043bd87490f8a156418d884311fe28044b788c28f031dec3a4825d0f0201dc03a87c50cde0c6c40e47818ef609743a487c50cde0c6c4f8477b8ef6199433383a3087a246c334831b0432077427381bb038e19544f9894903591dee2a986650f8a19a418d8777855e27c23afc31b073a28ca3acc12d00e51d5e2b2800f09f11d5627e825d095d124e14489fb0926116c05b844b04f5084e105868e83ab084c0ea43778636063c1bb475384320774256820b037606b42a6474f84320774275820b037606b432b4749939e19aa20dc41b08d21d223a6c28d0a390bbe226895904960bbc089474986360ce20cfc19f021d020e01180828e5315d418d85788dd72034425812d10511b2637282f70dc51ade0c2846c834709240d146778f6e058c33b468582c6)))) (q (q (ReplayFast.packedGroup 6 0xb841294033806603dc04040c783360b4a019c03301a218d2019c01702f618e406380f707f609ac136826504aa087c1a18303006605040d4810f071207540fc836b079205f406c806b80d601dc2fc81850bc50366245834101b105ee07b819d028206a41c5838d07f6043c31c821f04da0c0c135826504aa01a410881cf05e605ec11b81fb05a60c541b480d905fe01ae035868c82f7087c181803b067606542d280cd0a3605ea0cec0f70c720674135826d04ca0954034832b068708440e7432b814e087c181803b06760584195431d863a19321a0c915109a046446342eb83a604fc09482ea86570cac1e1433b9232242442783f512190cae18e89bb0d9100ce1868a3500650c7638582f70e190c4e317828f0c51091e12389310aa5058e06d816282b70a6c057412b8256056c30b43078c4e18a4144862e85ff0ee417f812d07810bfe47488bb023220b217ac5d50d46061c33d42f186ca1ada177c2a705560ab438b42e986b61d0a0eac38b03a90b9e1ce871883b30adc0ec42e58556102a019c30f076a00ca171c69d01d6124a093c1270c1e185c144860a836f06dc297409f85aa027c04e885e824f049c147828b0e6d0b5644e88f5013621da165c1d71259057e073815e85670bdc3de42479262057a02cc3df00b101861a7825700c2091c221876e855f0dfc4b94127824e1cf2140c0e1057d09de3378667051e172212cc3a3067508e61d2835e83e31b8c389818d0be90766196839f07521cfa0eac38d05e5055e0ab84c483830264447405190aa20d4426882b00a2214a0d1c2f7067106260488280830707d422c415789da061c27040778306063c36840118022055c03b416d91c604c448b4077868a01da067c16d0ab901de10d8077042e083c067416d82da1bb40c785e882db062c0c48610819f087c067415581d62512067c0d3019d01de03b8011042e02242b7865a80ef05b403b801704aa086c10b806e80ef05b400b801100ee07ec107815512ce00d411989fc80ef086c1438347019205b400b8255043e085c51481a300ed05b6044801081a7034c3104155828a0d040aa415781de02020aac1e1027d02064ed8080809301243c540a7849214d2008c21b002101de039878902ad01ce159850880d717440c38678802301ac10b8645043e050c1d8801104de05341ab807703aa0554402859d02de0702035c345042e0d1c08b806b02da0f0a035c0a70732029c0a18217068e087c198807300d505b60b6858483ab075400781c10d71075628882cb096906de2e481670b75067e2e0818f0cb105fe2e2818f0cd105b623f80fd026603220b1c0dd0979057e07580e1095505760c781850b79056e0c186d88257063c0c285e4824f0a343974125851e170a08bc255002d01ce03985730ea624dc21383ff063a03f642188c30232241206ac15d119d034e27180230b7d0336327831b0ca5005e00b80cd080e1f9c00b40cd8436005a065c1d10195025e44c8861026222d2044c0f9076206a2037c3ab0789005e0438011802201bc31680170c410066197892d0072270200bc2190032004431585450c52022400b84dd1476117c22d8445086a07740dd87fb035a18940e3862280df022400c80170022025c03785a51201025e0448017022e077417882e912662482044c011003228bc25c801703ba08642b184b9038e06ec2f880cd0112025c4208757001e03f42b0803d129502260dd81c701120bdc0b785650fca158204bc2f7011315a4348800f01c605fa00cc0190662005c008808907b2025c08b80c311f621ec46c8345060e240a04bc011011218a42a2862d039a187a044c019043e00440a18217131a20f4035806f8abe05bc345406b931a18a42a284dd126218b430c87c3005e124200cc011042e12e200bc0190f8a005a00cc343002f02cc105834703b20224008812701a6086400880170c5a18a4315862301aa1f0a00bc125107a1f4448188fb1146003c16c89d500d601bc27d84f3002e006400e8323012d049e2a285650ad2159c2b083a90646137c3f5847c824b04940b786a10d4a13f41c38690824b15942b384af0ac203ac20680d58646035423040fd8aca159c25783d70ac103c61058622819b1d5427c4089868e0c0c1a3801105ea1dfc2b18a2f05fe292c17389e70be2086410581f103f60a1c06680890d4213e43ab85470d1d02263aa825d01121a42066c5650ace158404484ae809319dc2b481650ab50046008812b009203f406186eb091e033408d80f10432152a07ec1250092030c0af831702560044375848f019a046c07885550aa612b42a580eb130e0c8c105854c81e3123c0b686ea819b222c488812d11c9032e1ab81ce8093033400881250256057c0b18117024e119402480fd035208641c58077033e056c06580f0824f08e41898141024e08640ac8076819b0494008812b02c6057c0928149002204ac08b83c906421bac1958039019a06dc0b6c0d3050a01c4096889a82c7045c41e8901118223ec00382d7077e04d43dd814882bf00440b6816300760044095815f055e0b8c008812b02be058c01d81d5055d08e610c864483ab0b5450581d504b208e413b42af907a240c47d88c1000e0b544b24163802204ac0928149026a058c0b6c0c302d9058e0088163055e0b8e48f8859123a1d2c46642af85aa07545058259059e) (q (ReplayFast.packedGroup 6 0x3d40548091041a1bca040c22b055a0aa415387050dea02440f782d103aa08cc04040fb855a0a9c07d8215041617f207dc2ad054e17b410685f281a31d7415682a90eda03443c181f50ee603ec3bc82330eea08a421f83bd086610a40f182c9126d03ee3b682ab054e06cc214844904be01d43b240d18eda03443be80fb06da1da207dc2a9054e0b6414840d183f207cc3c1877308622782066c22f05dd028e15682ab001206fa04bc11b05710216504814a80bf106c492404f863625ca010c199004100fe0f5892c805f093c1178282804f0c74329864f004e00bc27180eb007e013c20484610c4211a406681bd06fe0dba027c28705122714325403f805e138c3278653063a03441f78620805f0c74019854b01ce246c01386510c9e194c0ec85a5019a0afc230846902820baa013c31d0c86009c019891b0c8a26ea013c6430ca2194c18e84e313660734068854b004e18f40c082a5050e0a244c7864a804f190c32881cd0a9603bc20840158d12008c2fa401381f60212000c8ab1032004c45a82d910c224dc21383ff085a0f34211846b085e00043c88793002a22bc182801d03ce009c11e84a303d20fb40188323007e0e74146808d06c6028c1f283e9086a112c1db83f308d206b413d8241141a0cf200ac013116a0b644308937084e0ffc21683cd084610bc220800103be005444a80c31132048449a89b9063e04d40178325064e0e740888139115a253c5188a10802b013c02f88b3000e004c45a82d9126e10b41e38001002a227414281db0c41017e00988b505b224dc1f1889c8003004c45a8001018604ba000c89500020724459804f112a0004008801703b6193a000c007002622d416c8001066224dc211842d07ee0f1c44e874b022a1fcc45988b1029204d408581db026d000644e88ab103221840838013116a0b6401d800113aa025c0618895000e04544e94001843e00ec00988b50002006c4e98899022a051c44a404f822a2272009c0131031007e16e85fc802721844c988b311560b5c0d583170f221e4c1a281f5115e007449b8423085a109421783f708d60f1c1dd8145026a227400b82cf0236225409d88990206007c0fe8123115a00241128013141a287451681ff000a0d3402f80e30746108c2178a0d14620be412d89f3009e11f20a2c145020e05220bdc17b06e106c60b78334809b06c40268750813b070404e809b110d07060e08914833707ec105803482a72904266413785b60c02097c317012e04bc099885c823f1f0c22f848504ba0e940a9834f0fb627a2084c8e9025a2242083c219006f087410f8037020e1a1c125870a820f087c01b8343048a02cc10881410f86097422d846104a6253c23480cd02121bdc35687d5026e041c09880c882130c6c26f86fa806f08440a08033043e00dc38886af0e1a165438a868b05e60dec07386cf12e60a1c14789bf0bed00de10881410066087c15a8109123612e401b86f50e161aac0cd82e1080611f435d84390b060bea01bc21f056a00cc12e856d0b16164c2d780371296100c0dd82fb0ae104261088033043e042432986fb0e261c3c3b585968213050412182110066087c19d83530c9e164c37b86ad0f86116c4a787d5026e042408f86bd02b21b321a9c2eb08fa118c1b387c3134e14da19dc1410486087c15a864d0e161aac0cd837b08061b2c0ac86ba85d7068c210863084a700cc10f86870abe1a2433885a501ce0cea121c033043e1a1c2af86890ce619c20bdc37902f508f616c8938844b0b5c50f420980720baa0eac35303a90626130825282c703840b140c581220a6c11e81eb041a083c389839503121c2c1cf8211044a08bc062850f0dfe082407581bb090603bc121859285ff03ec14a894085ab0bfc20b409f801e11e420b4099813e0b5443e809911490cce19983a5074e1b82199c70d075a1b9203dc00705b209cc08c82df08461d144b289510e860fdc19980e300f60a5a1abc363051211b20e9c0af02d1073e0e98129039d0ca619487f886ab0a3c3a643498692156431d81670cdd0d261a486850b6d0d260b781650af10d1e025809d12b50d0e38a871106361a2a122c033043e12242af40f781ee22f2058c03301620ecc1d7814a83a302640b4412383ae0742009c009002502fe0eb83ea809f111c05f804f048900a600d840107960ffc0918029030e0c7a1a0c365030e2852195c0ed034d0bae175892c85e70c8c19286b285c30c9421082590e790b16019814a82d305a4298808702d20b14298416985c217542ed839f01ce16e417985cf02d2107423187c30bb10bce2ec85b90656175c17085d501ce097417b82f30b9a0cee192869685e7176c19585d70b720bdc17085d504ba05bc2e8839f05e6117c2428a3f0ba6098c00b42f38656175c17085d514760bca195c2170ba1014e1cf825d01ce0afc22f848500a50c0e12e800f02de264217fc461017625f205ec41700fe02ec05a80bd00d905a60b481a685e7050426342e1842a174208ec16f02390b4e1d4897909bd0b1613685d084d7086448d404192460102129c295045e296c1628393103509461a38a6883ab072c12841a981ba0b9a0cec6530c9e138c32480d30a9616fc06d82e683371bd401b86aa82fb2694341410d85be04320bdc37d06b903de003883681b315241ac40d18b7e17dc17b85f48103) (ReplayFast.packedGroup 6 0x3d400380850c9d001e15085c7000e03d40a54007812a03d410a800681eb086432740c78dca06342fb407b80f6144c083870f039a1b9a03dc70f00f6031c389407b8e1e0974329800f074a1ed403d40c780da194a04fc13f0289014e07b86a5018e027c34f80f5002e09bc02986a681eb1a94063856702de18aa063c01704da1a2204fc09f0ace00cc27d80c70d3e02c40b480dd005e1a9c34d828d02021a0c0be8110818f027c2b386a701ea0a1c147828902d2031c34d40f581ea0404341817d1355040604f856701f20e3a07ac09f01de159a04fc0f509f61a9407b869f01ce1f0c23083d30c5605bc04f40f581ea041c34140f581ee03d435240f7842a1a2207ac1cd0d3d014e2b380530d2a005a068c92d0289031e04880d0817304cc0e8406d85ee01b2017c261005d001e06987e9000e12b42ac852f0a8a037410d820d0aaa0b9c2a6400780d2086c1068006809f194402782150ccd02b6340830a809f18b402782b704ee19bc2e480ad0cd6087c27580b782aa277c05b8a6308b902b6337804f0b920074316408f804625fc4a989c6809f023c02783310296013c323862d056e00cc337818b04d624fa027c04f011f02e4335404f8cde023c319814109d603ac31680ad009e0c8c32b820b0ca102b61438289138a1982047c62d06360dec210864108fa023c23180c709d600cc0568557050e039c20440c7864a295414389be8173085c328401d831e0384147831b009e0dfc50a401b946a0f240634007833a1882002c02507320d1408c811503ea026407a800711a6040c00d801d01ee001402588ea800b06ac00280b8803b00944b788f705ae25744754007804a048409688d7000e04744b788dd05ae25744684007803a04b401281ab0202001c468804b0ea10486412812d106d047645c812d117904660fc8398822b0e6443c834510ee005c01281f910fa28d417e887f05ae0d1c43a4111874206940b9410b8216193452e86528217003c2c740fb850e026c0e940f591e204b446a403f807e088a017c295005d03be077838e81a3019413289b680b7076415f40298b621c9c227873c804b227c012802903f222a2014c85f102e2274099831701a200a405988a6805304cc16c8273084e1884014811901e9009642f80251152227409980fa804b0094453803d84a2005a012c1f51142205c18b885f113e22943c68273085a0f3401288930186225c3a0889c804b0074139842d079a0094211846b07ee0b5c16f8119000e07243ee8297040a1d0c4a883a3007a016c1a78325000609d418481e881f702640e940f59126030c44b40d1913a227c45481b908460fdc21382d9002e205c42f8029112e030c449801101a204d40a240d1859e076c45340cd873a0334242817b06ba125c1c18766819b0e7423b8495066d02d62e385c1098a17140758a508147064c04580a280bf0cc43e28017019a00ec17b805f03f20cc40a58811062e0ce423a845501a2157c2cb80230a6e26fc2bd8365030a281202fc2f7062e033401d80d104aa02d41d1898d0b220b04106858b00620c8c21d85370b2e017c2c089bf0af6064c1b282e504c21632068c2f701a1033617b80cd01a3003c0b78840819b09a4105831704aa02d42b283310076052c1d1859b00620c8c4f9843b08e614f40fc85b1137e03342be89cd0b41033618b8255016a098c066847707fa164417b800f0239033618b81a2816b068c4b58a3a808301044bb407f89a60d54291828b0a5101b607583a5001e09740b78697082e01fc1c280bb016a01b201bc221006d02a64918a3a8007000c4e140a380060fc2040c26f002d01ee10786fa80af083c2f6401f81f21272001c0a903e6007c001807b005e007c1068057055a0aac378407b803e083402b82ad05521bca02bc215003d000e068808105520a9c066800301ea007c12a80a901021e6c10381d707d607d43c287af0e8e01ec3d582610935000e04080a9000607d43d781b90146108a001c0d101020ab415482ab054e026c149845108ae114c21783df085224dc16381c50006015a066c7a70152020411987f704520ef421481b903ea2002051c42f01461d1a054c0d1019a02a404080d105520a9c3f8879f01eb026c149845313dd033604081e508d602e621181b281530a7c00fc2a9054e007c07a8607055a1c6c06882110a3a008c34c401f853202a410f80f501a20ab4153820f003d02a608580a9067e082c0f5821103f60c3c13f8203045e0e0405c82ab054e1b5452285190e4a082420286b48153042c07a80d1055a0a9c2fe871d0046145408a81f501f604c40668111015104560fd830f019a09fa085c10b055a0a9c108868e82230ab415380f50bfa0e044fe81750da5042e15582a70216088c0f581fb0d260c3c24c410b855a0a9c10940fb81a21ebc04d880081eb03d40fc80ae81eb0a8c07d820b05520a9c0fd81eb0e0902a608386e8805f06241c58389005d0206040820b01ea034404080a901f70ab415482a702b61c6a07ac215010102a63cb8215055a0a9c10585fd01360ab415387e305520a6438d4081855a0aac15380810dfa083437840818f2e034404080a90fc6026c07d40a9853e0aa415382990e09020615482a701020a8414d870481030ab415482a7010202a438286f50122081c0e5822c81530ab415480a881030ab415480810153))) (q (ReplayFast.packedGroup 6 0x29c29340ff814e144a07dc0a709c503be05384b481db029c27840e9814e1402072c0a70a19038e053852481b7029c27340cb814e13da063c0a709e9031605384bc817b029c27640b1814e14b2052c0a709ad028e05384ca813b029c255408d814e1362044c0a709a9021e053852a80fb029c268407b814e133a03ac0a709b501ce053852880e3029c28f4063814e139202cc0a70a39015e05384ba8097029c2904047822a198c092865e806b037c0238668805f012c08d800a80430d1418781f504fd002e422880b0016000407d884d106e00f402582d7046a08dc425883314b1002e405800b104e04c4428803d00960b5c00081f90aee2574418400b906e00f402580c3103e146c00882df00862144174884b00160084218802e8043075c0538121044607cc4b38315006a0b0c09e89fd04fa0082017c80b03fa081c017400b807a012c16b8847126e108c1fb800b1061010e0618011079100be0f3884880170544005810c8027086c021802f0112004a021c043014e005c12a80570c8614243708581001e1b9c1cf87b500c5015e0bc805900ae05a4343899902b219e202bc059014e005c12a80710be613340a9839f0f6a015a038c059014e01c428680ad02b2140a038c05900de02142c88487079e05640a1840f0d9626c4355406f814e138c2df864d010a188202cc6530b2e00bc020c16f0e2900be02180a700b2190c28486e1005e01042c0800f00de1b92020c46f008101660bc80418082029c02c80890b221934286800f0be61a1c01188088083016402085f70112029c26680eb02a614dc037c2d50f85010603780590082029c03881590a0602b42894041822e01bc038802301c2016402080730b2a25dc23083d3136a050c2b64073801e013c3e1846107a626d40a186308083021401180410e2901c605384f10972157c345898d074a02f2037c08900b3010c37085e700de0f4c230833300b101be02185e7014e1424370820f0db6271c011867e80b31b9414089bd04aa1b744eb86de8087010c0d08071074e004c02c846f0436029c326850d01da1644195800f147a106405d83e1022e01f202cc071074e010c053806f043617cc10786f500620162038c04304361c32037c21b0a19010e037846f014e0eb402182b70342004c0c889bb05120954380820f13ae1bcc285810b131101be05383ad008626cc15b81a10026031c0c889bb04ae07b412a89d70bdd010e021851280b316ac343404381d206840098715034e107423184390086083c10d86fb0e1e00dc4fc819104aa267c1438065133a08bc1268393020209fa021c1a10026086c3878191043600dc24580ef04361c3c0d080130e2a267c4dd40378e2a01ec2cb402f81d6038c08386e10162160200ac0430d12269c2fa8713031e00dc385839f005e1c1c4a680150149010e12a8043010e164a021c0370fad00ee053814a806f0874287803b0bea00dc37189eb041a1bdc01885ab00a500ee0528711006e1b8c058859301ca01bc512841d07aa00ec23880ca807702c40818592806f00dc1d9814c806f00bc38385f5011a1c4a017c037014a083437b803100761c4c01786e303e20e8400a8994805f00dc07f802f0b2500ee11f8037814a00ec11182990e261c2c062833f0bea2664366402f8bea036c1d9808d0e0e00bc37f803700ba143c00a811d00860f44222807301461b3202ac345041a060a025c8f7000201644848071122206e421683df00ea015402588ee80e3242402c82d9000208dc04e895d11dd016648c81f90002027448481b3109e10b403880588243088c16081fa818f1b94063870c811b0234052c0a70a1d0236029828d011a025406e80a5002a0fa41e98043023b00c4065c20d0ded01ce017829505fe1bfc4fe8593135e1c42037c013140d00ce32280330026052a031c20f0db5004e009821f00e604740b0864500c624a4065806f0046048a037c64502c2018c49480870c8a048412a806f0e1a1be4527875a8027058432280630025032e2df816b0bed01ce0b0864500c6004c372864502c20ccc370820f01961b6c039825504621b72039c21f0a1200c40758063057e11841e9892900e6010a091ca370c41048610782c480df05ac037411d89c605ac28840c7818e266c2fb407380e619fa083c0dd01d2179a067c2af06dd029e10c821f019e029c10e870a819f029c4d38219020e087409080ce81bf18a418d8668819f084410e80cf0066037c08e830b06461bd208ec21d0dc1029e08382190246269c09980a7003a0a3c52f821f0dc5029e10f80a7025e17aa053c033043a037c10f82190422047418d80a68247269c0838123026a08642fc4123843e048c3774135934e041c019821d01be04cc09b81350432165a09bc21f13420afc233841f053a0864373413584ba086438a41338ec6269c0b489df08ce107c13c8107043219fa056c34113be11741f3828f0ffe04c420940a7814e02b40b4818b14a617b2053c0a714a61bea056c28f031a02b2097c2190bce19fc00e86e68247087c0298219023a1c4a090c24b0d0d04760c589ab051e17d208cc0050b09045613887bf024a0a2c2e5411192fe10dc49e4103801e001a080c1df0376080207bc34f02ce08e207ac16302be0b3205bc75f0e5d001e003866501ea13a433680b7010a014a05bc9a70b8d021614780b6800f) (q (ReplayFast.packedGroup 6 0x5bc0124057831e0c6c02182f702de0332021c0db00460b9c1058654804f09a4028802704da14f2013c0510112027c13186030b8a113c307401f800a0004094896705950056005816d11090016059801f005e007c00a801704aa03ec002864d147611842348027067100160028032805f002c000882301f900161d9814d041a0012005c0570035001606980428003015c00d8017000208dc0fd4001835e07d4019803d002e02fc0f980af000a015c0ef80c1000209b403240018066030401e80af000a0004017805b0aee02bc00280330182285c095818502de14ca000c00700de082c033800b032a000418d823a80cf001c0ae815302fe067c04785ca80b700bc08d805a80cb01bc035802e80b70e6c084405792ae00ca023c26d0021010e2df80070c92194c0d480fa8083177c308834b00c500fe02986a90c5e01b4351401180a600fc02080810086021c1518021013603ac02d839f06c60a244fd845d08ce115420f892500fe0dcc4df80108087026c0218020808300cc010803f0136014c02080870087021402d40418532271201fc21500290086010821501dd0086062813300420274053801d0205008601981330042040c07989570036031415180ab12d2024409089f500ad00e649e845f090a097407b400d801a010a01bc34f02ca0bdc1ac402d8a860c6c043402182060c6c053401f803e0c6c00a401f8066007c38783b300421fb42cb402180420104329402182be009200fc2b70e2a007c01c8255133e00dc033844d045e1c2401089710bf1007e38a86c1005a1b0438a80ff002a03ac329811f05ee165c0238255133e007c019403981fe005438a897708ce107c1d480eb0ca60af403687ad0d62165c373868d0072019423785f8807303e414380af01fe03ac15b80150bf2122c011838f0e0600e40dd803e80cb03fc0108709002a260c0498076805b05943294021812a00541d480ff0952129c14589bd08be1174230844507ce0f4c34680231306028423d81c300ee0924015802d02b21b040af8597091a1c54032899f0e060d44113898080230044010401580220052003c011000d014e0088052807f004401f40b5802202d2013c011004d02a600881d8814f004409e40a58022049204fc0110c19026e00885ac81330044071409780220292043c0110a7d020e0088086810300442d4407f8022161a038c0110c09018e008861480bf0044309405b802216d202cc0110e550116008871e8077004436b4033802200ea009c1450023085c0198011002601140a1810e808b005c12a80130022154410d80d5023100ce0098011021e050c0618032808700b4022403380660012012c839007a210416b80591086009441f81f71076202449b84230882010c412800b105e04b43e34025807a210416b8809126e10b41e680591086009404d8043104a00145074059804a202400580170172014611b80ae8097261408840478ec210341c180d88073095c1a689cb0176015201ac28f127a117422a839f06ca0dca014c06901e9006e1a28029027e00e401a83450036010c014813f000a24cc4ac81290036005c1328255134e0d1418b8015020a016407440298052005a01ac0170036098c4d38169006a0d14029801704aa006c18b8265008e016c23084690b4a0ce2023c34500a61a8409a805f0c5100d607080dd026900a6131801a804316d40c2857e8037006c1a283c9028a005c0eb81ce80370d141908311146a0c341e4814f00420c5c01e801b134e01c403181dd04aa08cc11b820b0096011c01a802f005202d201ac345062e01fc040803500a6014404b82f4806b00d40954081901e223a03fc345062e0554003865d02fe29440cf406380c6052a038c1e112aa044c04f4063868a0c8418880d080b30c940a88986808f00841a2804680ab02a44f1404b813200140b44035868a05bc01a853f00be027201ac1570046015408382d30189008614c801704660082014c157068a0c5c05b802900fe076415d845d07ce00d40258357016100d64c180830e6500a605b8157068a0cb40318059004601c439d8731005200d2038c345065a0c5c51987230b4e1cb4227865e80b30d14196831700b201cc4ee849708d20392031c157068a0cb415d845d08aa0f9c05b83170196018c0438a51014e0202031c37506ae0df41bf805700e206c403140cb9306020c0428734816f055c1a2831700a602dc08580cb00be29541bf849f0c5d032e0658357026d042e3498565026a113c31440b782161a8203fc73d0e7202dc080403980720512023c329024e01fc02f804682970d1409f40e98d621aac33880e907de1772085c69d06ae1aa2037c06f0ca501561a283170296021a01cc32f00720152072c317068a038c12c80e50646082c085415f8ca6003c07f40a78416045202ac0a700a903d605380f4807f029c01f407f814e01fa05ac0a70169053e053814e82af029c0b14155814e091a0a9c0a702ad034e05380d282a3029c0af414b814e0ac20a4c0a705d9051e053898c8283029c498413f814e088a09ec0a7097d04ee05384dc8273029c2624137814e13fa09ac0a709f104ce05384ae8263029c27e412f814e13ba092c0a70a0d048e05384e08243029c259411d814e132208bc0a70a0904560538516821b029c279410b814e1452083c0a7096d040e05384c28203) (ReplayFast.packedGroup 5 0x3312ae009c00b8251002e000c12a80530036000409d8137026203b417b800500d2004c133812f018e05940308025120a23f40048319036900160298131003e0b4c105810c800309540298a3b08be1214002825501d600040058007001a082c00a400d806603ac0298255147611841e98001001a117c1f0800f0022272403680250056129402481590cfa00840b4804d02b60b8a003c001028e1a2c02d855e800b0014136803300a61a2c01b89550ce9001613680048007001c001401392aa00ca003c1350c52003c012816f0d41000e2b2826d0d0d00060148023005a00cc00e85c501e60004208863e800300b40118629002600140018001000e037c017839d003605c40c2892b1226125c21e846913e619540e38018805300b40118629000a001c06f801d0b8a00bc1ce8033050e26fc31f8361030a082c32a89f3124e11d2011c007005e00740168005004605a418d820b0a9e02d2011c029005a00140198023050e27141834029805e0074014802d028200cc0038031027204ec18d804f04ba0bc406b8122806300bc00e8029005a050400d8005000e00c40b482a3009603c2018c0070636033a017c01d134e172a00ec01d004e18ba00ec02d003a00b40198029000e009c31483130042187402780070072056430d401d800e036c00e813a805b0854002c0050c4100a62a28027800a008e00180168043061c01a401f81d6039c010401580a615942b482d30ac1004600780791391002e2b5803f026d000e019826d0006009c028801f046e08cc4fe8011001605641a4400b8016063c147819b0029004615b80230042004429d85410a5e00b4159402382b206dc0b785e0803f000c11b823313fa002c0cd83988007009c131805104da008c0018011003e021405680a4803f017c04b807100ba0c0c00340038046009c028826d02a20adc13182550636294400183ef041614e42fd85ff089e02d2001c02700a209b40a8825500460c6c52880a904c600a400f801d0146023403e811d06ca000a014c1170b1201ea011c02701520144136815104c6095401780230162082c08a82d30179008e013825500a2098c13680a9005e00a401180550062082c390859f00da1962017c06301060164008803b0326022c1058177008900a615b805104aa01d430b802901d6007c2e582d30c0100a6020807480070d3419281970005009e0178029004e09a40008101004600f4064402f809e00a6013826900ae00a40038149008500a602b8029008e0c6c01e802e80af00a4134826d0b6100a6013826900a200a402b866900ca01ca02bc0570132001c032c00f00b7)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14661 : (runProg 6 (evenMask 217) (s14661,get4 s14661 0) p14661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u121 := (R u122 (R u106 (R u90 Z3001 90) 106) 122)
  have u124 := (R u122 (R u106 (R u90 Z3007 90) 106) 122)
  have u126 := (R u122 (R u106 (R u90 Z3010 90) 106) 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u98 := (R u106 (R u102 (R u66 Z1756 66) 102) 106)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have good : Claims4 f s14661 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6695,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1999 u40 40),Z3521,(R Z5171 u126 126)⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u92 92),(R (R Z6980 u70 70) u92 92),(R (R (R Z612 u68 68) u74 74) u92 92),(R (R (R Z612 u68 68) u74 74) u92 92)⟩,Z2343,Z3854,(R Z5369 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7679 u92 92),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2696 u84 84) u114 114),(R Z4803 u36 36),(R (R Z5777 u36 36) u124 124)⟩,⟨Z1504,(R u63 Z3239 63),(R Z5002 u36 36),(R Z6092 u70 70)⟩⟩,⟨⟨⟨Z249,(R Z6774 u68 68),Z249,Z249⟩,(R u104 Z2074 104),Z3620,(R (R (R Z5198 u36 36) u84 84) u86 86)⟩,⟨⟨Z693,(R (R Z7110 u74 74) u92 92),Z693,Z693⟩,(R u106 Z2387 106),Z3885,(R (R Z5413 u86 86) u124 124)⟩,⟨Z1046,(R (R (R Z2801 u86 86) u114 114) u126 126),(R Z4896 u124 124),(R (R Z5837 u124 124) u126 126)⟩,⟨Z1606,(R u63 Z3268 63),Z5043,(R Z6140 u74 74)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z6826 u68 68) u92 92),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2205,Z3703,(R (R Z5256 u84 84) u124 124)⟩,⟨⟨(R u79 Z742 79),(R Z7338 u92 92),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u104 Z2491 104),(R Z4749 u124 124),(R (R Z5616 u36 36) u126 126)⟩,⟨(R u88 Z1216 88),(R u104 (R u88 Z2895 88) 104),(R Z4919 u124 124),Z5930⟩,⟨(R Z1788 u36 36),Z3351,(R Z5065 u84 84),(R (R Z6412 u89 89) u98 98)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R (R Z6890 u70 70) u74 74) u94 94),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u106 Z2269 106),Z3761,(R (R Z5305 u84 84) u124 124)⟩,⟨⟨(R u15 Z762 15),(R Z7439 u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u49 Z2610 49),(R Z4772 u84 84),(R Z5713 u36 36)⟩,⟨Z1401,Z3096,(R Z4944 u86 86),(R Z6040 u70 70)⟩,⟨Z1886,Z3434,(R Z5125 u124 124),(R Z6552 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R (R Z6719 u68 68) u70 70) u92 92),(R u1 Z92 1),(R u1 Z92 1)⟩,Z2029,Z3553,Z5184⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u92 92),(R (R Z6996 u70 70) u98 98),(R (R (R Z617 u68 68) u74 74) u92 92),(R (R (R Z617 u68 68) u74 74) u92 92)⟩,Z2351,Z3862,(R (R Z5379 u36 36) u86 86)⟩,⟨⟨Z922,(R (R Z7694 u94 94) u98 98),Z922,Z922⟩,(R u49 Z2717 49),(R Z4849 u36 36),(R (R Z5782 u36 36) u126 126)⟩,⟨Z1514,(R u127 Z3248 127),(R Z5010 u124 124),(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z6788 u68 68),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R Z2105 u42 42),Z3637,(R (R Z5204 u84 84) u86 86)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z7116 u74 74) u92 92),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R u63 (R u15 Z2417 15) 63),(R (R Z4587 u36 36) u126 126),(R (R (R Z5417 u86 86) u124 124) u126 126)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u127 Z2834 127),(R Z4900 u126 126),(R Z5860 u124 124)⟩,⟨(R (R Z1655 u92 92) u94 94),(R u63 Z3272 63),Z5048,(R Z6156 u74 74)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z6831 u68 68) u94 94),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,Z2224,Z3729,(R (R Z5269 u36 36) u84 84)⟩,⟨⟨(R u79 Z746 79),(R Z7350 u94 94),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u49 Z2510 49),Z4753,(R (R Z5652 u124 124) u126 126)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u104 (R u88 Z2905 88) 104),(R Z4926 u84 84),(R (R Z5960 u68 68) u74 74)⟩,⟨Z1799,Z3372,(R (R Z5071 u84 84) u124 124),(R (R Z6452 u92 92) u94 94)⟩⟩,⟨⟨⟨Z565,(R Z6927 u70 70),Z565,Z565⟩,(R u106 Z2279 106),Z3765,(R (R Z5309 u84 84) u126 126)⟩,⟨⟨(R u15 Z766 15),Z7486,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u113 Z2624 113),(R Z4781 u84 84),Z5728⟩,⟨Z1411,(R u127 Z3165 127),(R (R Z4950 u86 86) u124 124),(R (R Z6059 u70 70) u94 94)⟩,⟨(R Z1896 u38 38),Z3455,Z5144,Z6580⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u36 36),(R (R Z6728 u68 68) u70 70),(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,(R u104 (R u102 Z2060 102) 104),Z3591,(R Z5189 u126 126)⟩,⟨⟨(R u79 Z648 79),(R Z7034 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z2369 u38 38) u42 42),Z3874,(R (R Z5395 u86 86) u124 124)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z7724 u94 94),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,(R u113 Z2732 113),(R (R Z4866 u36 36) u124 124),(R (R Z5786 u36 36) u124 124)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3252 127),(R Z5017 u36 36),(R (R Z6125 u74 74) u94 94)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z6807 u68 68) u89 89) u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3661,(R (R Z5212 u36 36) u84 84)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R (R Z7123 u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,(R u127 (R u79 Z2443 79) 127),Z4738,(R (R Z5472 u36 36) u126 126)⟩,⟨Z1086,Z2859,(R Z4905 u86 86),(R Z5865 u126 126)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u127 Z3299 127),(R Z5053 u126 126),(R Z6164 u74 74)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z6837 u68 68) u94 94),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2240,Z3742,(R (R (R Z5275 u36 36) u84 84) u124 124)⟩,⟨⟨(R u79 Z751 79),(R (R Z7411 u89 89) u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u113 Z2530 113),Z4762,(R (R Z5671 u36 36) u126 126)⟩,⟨Z1343,(R u63 Z3037 63),(R Z4932 u84 84),(R (R Z5988 u68 68) u94 94)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3394,(R (R Z5078 u36 36) u86 86),(R Z6473 u92 92)⟩⟩,⟨⟨⟨Z579,(R Z6941 u70 70),Z579,Z579⟩,Z2295,Z3823,(R (R Z5317 u36 36) u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z7633 u92 92) u94 94) u98 98),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u113 Z2636 113),(R (R Z4789 u36 36) u86 86),(R Z5762 u36 36)⟩,⟨Z1447,(R Z3199 u58 58),(R Z4981 u36 36),(R Z6068 u70 70)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3464,(R Z5152 u36 36),Z6615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R (R (R Z6737 u68 68) u74 74) u94 94),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u104 (R u102 Z2069 102) 104),Z3616,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨Z688,(R (R Z7071 u74 74) u94 94),Z688,Z688⟩,(R u106 (R u102 Z2379 102) 106),Z3878,(R Z5408 u86 86)⟩,⟨⟨Z980,(R Z7730 u94 94),Z980,Z980⟩,Z2764,Z4890,(R Z5826 u124 124)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R u127 Z3263 127),Z5030,(R (R Z6132 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R (R Z6819 u68 68) u92 92) u98 98),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u106 (R (R Z2184 u74 74) u98 98) 106),Z3686,(R (R Z5245 u84 84) u124 124)⟩,⟨⟨(R u15 Z734 15),(R Z7295 u92 92),(R u15 Z734 15),(R u15 Z734 15)⟩,(R Z2475 u40 40),Z4745,(R Z5606 u124 124)⟩,⟨(R Z1154 u24 24),(R (R Z2882 u24 24) u40 40),Z4913,(R Z5869 u124 124)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u42 42),Z3318,(R (R Z5057 u84 84) u86 86),Z6276⟩⟩,⟨⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R Z6876 u68 68),(R (R (R Z485 u2 2) u26 26) u42 42),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,Z2249,Z3756,(R (R Z5291 u84 84) u126 126)⟩,⟨⟨(R u79 Z757 79),(R Z7429 u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u49 Z2547 49),(R Z4766 u124 124),(R (R Z5707 u124 124) u126 126)⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z3068 u121 121) u124 124),(R (R Z4936 u84 84) u126 126),(R Z6012 u68 68)⟩,⟨(R u104 Z1850 104),Z3412,(R (R Z5086 u86 86) u124 124),(R Z6512 u94 94)⟩⟩,⟨⟨⟨Z587,(R (R (R Z6972 u70 70) u92 92) u98 98),Z587,Z587⟩,Z2317,Z3829,(R (R Z5353 u36 36) u86 86)⟩,⟨⟨(R u79 Z790 79),(R (R Z7641 u92 92) u94 94),(R u79 Z790 79),(R u79 Z790 79)⟩,(R Z2670 u36 36),(R Z4795 u86 86),(R (R Z5766 u36 36) u124 124)⟩,⟨(R (R Z1495 u89 89) u94 94),(R u63 Z3232 63),(R Z4990 u126 126),(R Z6083 u70 70)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z3505,(R (R Z5156 u36 36) u126 126),Z6664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z6713 u68 68) u70 70) u74 74),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z2001 u40 40),Z3536,Z5179⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R (R Z6987 u70 70) u94 94),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,Z2344,Z3858,(R Z5370 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7680 u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R (R (R Z2699 u84 84) u114 114) u124 124),(R Z4839 u36 36),(R (R Z5778 u36 36) u126 126)⟩,⟨Z1508,(R u63 Z3241 63),Z5006,(R Z6095 u70 70)⟩⟩,⟨⟨⟨Z261,(R Z6777 u68 68),Z261,Z261⟩,(R u104 Z2081 104),Z3632,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨Z694,(R (R Z7113 u74 74) u92 92),Z694,Z694⟩,(R u106 (R u102 Z2392 102) 106),(R Z4081 u36 36),(R (R Z5414 u86 86) u126 126)⟩,⟨Z1048,(R u63 Z2814 63),(R Z4897 u126 126),Z5853⟩,⟨Z1629,(R u63 Z3269 63),Z5044,(R Z6148 u74 74)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z6827 u68 68) u92 92),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2211,Z3716,(R (R Z5258 u36 36) u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z7341 u92 92),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u104 Z2498 104),(R Z4750 u126 126),(R Z5641 u124 124)⟩,⟨(R u88 Z1217 88),(R u88 Z2898 88),(R Z4920 u126 126),Z5934⟩,⟨(R Z1789 u36 36),Z3352,(R Z5068 u84 84),(R Z6428 u89 89)⟩⟩,⟨⟨⟨(R u79 Z544 79),(R (R Z6896 u70 70) u74 74),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u106 Z2270 106),Z3762,(R (R Z5306 u84 84) u126 126)⟩,⟨⟨(R u15 Z763 15),(R Z7440 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u113 Z2621 113),(R (R Z4774 u36 36) u84 84),(R Z5714 u36 36)⟩,⟨Z1402,(R u63 Z3127 63),(R Z4946 u86 86),(R (R Z6052 u70 70) u89 89)⟩,⟨(R Z1892 u38 38),Z3437,(R Z5128 u36 36),(R Z6555 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R (R Z6720 u68 68) u70 70) u94 94),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u104 (R u102 Z2057 102) 104),Z3557,(R Z5185 u124 124)⟩,⟨⟨(R u15 Z621 15),(R Z7028 u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2352,Z3863,(R (R (R Z5380 u36 36) u86 86) u124 124)⟩,⟨⟨Z940,(R (R Z7695 u94 94) u98 98),Z940,Z940⟩,(R u49 Z2719 49),(R Z4863 u36 36),(R Z5783 u36 36)⟩,⟨Z1515,(R u127 Z3249 127),(R Z5013 u36 36),(R (R Z6120 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z6789 u68 68),(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z2107 u42 42),Z3639,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R (R Z7118 u74 74) u94 94) u98 98),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,(R u63 (R u15 Z2420 15) 63),Z4733,(R Z5469 u36 36)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u127 Z2847 127),(R Z4902 u126 126),(R Z5861 u126 126)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u63 Z3273 63),(R Z5050 u126 126),(R Z6159 u74 74)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z6834 u68 68) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2236,Z3733,(R (R Z5272 u36 36) u84 84)⟩,⟨⟨(R u79 Z747 79),Z7389,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2511 49),Z4756,(R Z5668 u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u49 Z2932 49),(R (R Z4927 u36 36) u84 84),(R Z5968 u68 68)⟩,⟨Z1808,Z3375,(R (R Z5072 u84 84) u126 126),(R (R Z6456 u92 92) u98 98)⟩⟩,⟨⟨⟨Z567,(R Z6929 u70 70),Z567,Z567⟩,(R u106 Z2281 106),Z3794,(R (R Z5310 u84 84) u124 124)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z7567 u89 89) u92 92) u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u113 Z2632 113),(R (R Z4782 u84 84) u124 124),(R Z5748 u124 124)⟩,⟨Z1412,(R u127 Z3166 127),(R (R Z4951 u86 86) u126 126),(R (R Z6060 u70 70) u94 94)⟩,⟨(R u102 Z1899 102),Z3458,Z5145,Z6584⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u36 36),(R (R Z6729 u68 68) u70 70),(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,(R u104 Z2063 104),Z3596,(R Z5190 u124 124)⟩,⟨⟨(R u79 Z660 79),(R (R Z7056 u74 74) u92 92),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z2370 u38 38) u42 42),Z3875,(R Z5404 u86 86)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z7725 u94 94),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R u113 Z2733 113),(R (R Z4867 u36 36) u126 126),(R (R Z5787 u36 36) u126 126)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3253 127),(R Z5018 u36 36),(R (R Z6127 u74 74) u94 94)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z6812 u68 68) u89 89),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u122 (R u106 Z2165 106) 122),Z3665,(R (R Z5220 u84 84) u124 124)⟩,⟨⟨(R u15 Z728 15),(R (R Z7125 u74 74) u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u127 (R u79 Z2446 79) 127),Z4739,(R Z5486 u124 124)⟩,⟨Z1096,Z2870,Z4909,(R Z5866 u124 124)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),(R u127 Z3300 127),(R Z5054 u124 124),(R Z6248 u92 92)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u42 42),(R Z6859 u68 68),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,Z2241,Z3745,(R (R (R Z5276 u36 36) u84 84) u126 126)⟩,⟨⟨(R u79 Z752 79),(R (R Z7423 u92 92) u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u121 121),Z4763,Z5683⟩,⟨Z1366,(R u127 Z3061 127),(R Z4933 u84 84),(R (R Z5992 u68 68) u98 98)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3395,(R Z5082 u86 86),(R Z6474 u92 92)⟩⟩,⟨⟨⟨Z580,(R Z6943 u70 70),Z580,Z580⟩,Z2300,Z3826,(R Z5341 u86 86)⟩,⟨⟨(R u79 Z787 79),(R (R Z7638 u92 92) u94 94),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2645,(R Z4791 u86 86),(R Z5763 u36 36)⟩,⟨Z1452,(R Z3200 u58 58),Z4987,(R Z6071 u70 70)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z3465,(R Z5153 u36 36),Z6616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z6744 u68 68) u74 74),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u104 (R u102 Z2070 102) 104),Z3617,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨Z689,(R Z7077 u74 74),Z689,Z689⟩,(R u106 Z2381 106),Z3879,(R Z5409 u86 86)⟩,⟨⟨Z990,(R Z7760 u98 98),Z990,Z990⟩,Z2768,(R Z4892 u124 124),Z5828⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u63 Z3265 63),Z5032,(R Z6135 u74 74)⟩⟩,⟨⟨⟨Z353,(R (R Z6821 u68 68) u92 92),Z353,Z353⟩,Z2191,Z3688,(R (R Z5246 u84 84) u126 126)⟩,⟨⟨(R u15 Z735 15),Z7305,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2477,Z4746,(R Z5613 u36 36)⟩,⟨(R u88 Z1156 88),(R (R Z2883 u24 24) u40 40),Z4916,(R Z5870 u126 126)⟩,⟨Z1765,Z3320,(R Z5060 u84 84),Z6280⟩⟩,⟨⟨⟨(R u15 Z518 15),(R Z6881 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2252,Z3758,(R Z5299 u84 84)⟩,⟨⟨(R u15 Z759 15),(R Z7430 u92 92),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2594,(R Z4767 u126 126),(R Z5709 u36 36)⟩,⟨(R Z1392 u92 92),Z3091,(R Z4939 u86 86),(R Z6016 u68 68)⟩,⟨(R u104 Z1861 104),Z3413,(R (R Z5087 u86 86) u126 126),(R Z6520 u94 94)⟩⟩,⟨⟨⟨Z588,(R (R Z6977 u70 70) u92 92),Z588,Z588⟩,Z2318,Z3830,(R Z5359 u86 86)⟩,⟨⟨(R u79 Z791 79),(R (R Z7647 u92 92) u98 98),(R u79 Z791 79),(R u79 Z791 79)⟩,(R Z2671 u36 36),(R Z4796 u86 86),(R (R Z5767 u36 36) u126 126)⟩,⟨(R (R Z1496 u89 89) u94 94),(R u63 Z3234 63),(R Z4992 u36 36),(R Z6084 u70 70)⟩,⟨(R u102 (R (R Z1975 u70 70) u98 98) 102),Z3506,Z5166,Z6680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6715 u68 68) u70 70),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z2002 u40 40),Z3538,Z5180⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R (R Z6988 u70 70) u94 94),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,Z2345,Z3860,(R (R Z5371 u86 86) u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7685 u92 92),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2706 49),Z4841,(R Z5779 u36 36)⟩,⟨Z1509,(R u63 Z3245 63),Z5008,(R Z6107 u74 74)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u38 38),(R (R Z6781 u68 68) u92 92),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,Z2083,Z3633,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z695,(R (R Z7114 u74 74) u92 92),Z695,Z695⟩,Z2401,(R (R Z4305 u86 86) u124 124),(R (R Z5415 u86 86) u124 124)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R u63 Z2815 63),Z4898,Z5857⟩,⟨(R Z1630 u24 24),(R u63 Z3270 63),(R Z5045 u124 124),(R Z6152 u74 74)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z6829 u68 68) u94 94) u98 98),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2212,Z3719,(R Z5264 u84 84)⟩,⟨⟨(R u79 Z744 79),(R Z7348 u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2503,(R Z4751 u84 84),(R Z5648 u124 124)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u104 (R u88 Z2901 88) 104),(R (R Z4921 u84 84) u86 86),(R (R Z5956 u68 68) u70 70)⟩,⟨Z1791,Z3355,(R Z5069 u84 84),(R Z6436 u89 89)⟩⟩,⟨⟨⟨(R u79 Z545 79),(R Z6917 u70 70),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u106 Z2272 106),Z3763,(R Z5307 u84 84)⟩,⟨⟨(R u15 Z764 15),Z7480,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u113 Z2622 113),(R Z4779 u84 84),(R (R Z5715 u36 36) u124 124)⟩,⟨Z1403,(R u63 Z3128 63),(R Z4948 u86 86),(R (R Z6055 u70 70) u92 92)⟩,⟨(R Z1893 u38 38),Z3451,(R Z5136 u124 124),(R Z6556 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z147,(R (R Z6726 u68 68) u70 70),Z147,Z147⟩,(R u104 (R u102 Z2058 102) 104),Z3578,Z5187⟩,⟨⟨(R u15 Z622 15),(R Z7029 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2358,Z3866,(R (R (R Z5381 u36 36) u86 86) u126 126)⟩,⟨⟨Z941,(R Z7702 u94 94),Z941,Z941⟩,(R u113 Z2727 113),(R Z4864 u36 36),(R (R Z5784 u36 36) u124 124)⟩,⟨Z1516,(R u127 Z3250 127),(R Z5015 u36 36),(R (R Z6121 u74 74) u92 92)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z6791 u68 68),(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z2108 u42 42),Z3641,(R (R (R Z5206 u84 84) u86 86) u124 124)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z7119 u74 74) u94 94),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,(R u63 (R u15 Z2421 15) 63),(R Z4734 u84 84),(R Z5470 u36 36)⟩,⟨Z1084,(R u127 Z2850 127),(R (R Z4903 u124 124) u126 126),Z5863⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 Z3274 63),Z5051,(R Z6160 u74 74)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z6835 u68 68) u94 94),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2237,Z3735,(R (R Z5273 u36 36) u84 84)⟩,⟨⟨(R u79 Z748 79),Z7390,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u49 Z2513 49),(R Z4758 u36 36),(R Z5669 u36 36)⟩,⟨(R Z1259 u26 26),(R u63 Z3024 63),(R Z4929 u84 84),(R (R Z5980 u68 68) u89 89)⟩,⟨(R Z1812 u97 97),Z3380,(R Z5073 u86 86),(R Z6460 u92 92)⟩⟩,⟨⟨⟨Z569,(R Z6930 u70 70),Z569,Z569⟩,(R u106 Z2283 106),Z3800,(R (R Z5311 u84 84) u126 126)⟩,⟨⟨(R u15 Z768 15),(R (R Z7575 u89 89) u92 92),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u113 Z2633 113),(R (R Z4783 u84 84) u126 126),(R Z5749 u126 126)⟩,⟨Z1413,Z3197,(R Z4956 u36 36),(R (R Z6063 u70 70) u98 98)⟩,⟨(R u102 Z1905 102),Z3460,(R Z5149 u36 36),Z6588⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u36 36),(R (R Z6733 u68 68) u74 74),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,(R u104 (R u102 Z2067 102) 104),Z3613,(R Z5191 u126 126)⟩,⟨⟨Z671,(R (R Z7057 u74 74) u94 94),Z671,Z671⟩,(R u106 Z2375 106),Z3876,(R Z5405 u86 86)⟩,⟨⟨Z978,(R Z7727 u94 94),Z978,Z978⟩,(R u113 Z2745 113),Z4879,(R (R (R Z5788 u36 36) u124 124) u126 126)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3254 127),(R (R Z5019 u36 36) u124 124),(R (R Z6128 u74 74) u94 94)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z6814 u68 68) u89 89),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u122 (R u106 Z2168 106) 122),Z3680,(R Z5236 u84 84)⟩,⟨⟨(R u15 Z731 15),(R (R Z7126 u74 74) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u127 (R u79 Z2447 79) 127),(R Z4741 u36 36),Z5495⟩,⟨Z1129,(R Z2880 u40 40),Z4910,(R Z5867 u126 126)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z3316 u124 124) u126 126),(R Z5055 u126 126),(R Z6256 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R Z6870 u68 68),(R (R (R Z483 u2 2) u26 26) u42 42),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,Z2242,Z3746,(R Z5288 u84 84)⟩,⟨⟨(R u79 Z753 79),(R (R Z7424 u92 92) u98 98),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u49 Z2542 49),Z4764,Z5694⟩,⟨(R (R Z1388 u89 89) u92 92),(R u127 Z3062 127),(R Z4934 u84 84),(R Z5996 u68 68)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3397,(R Z5084 u86 86),(R Z6476 u92 92)⟩⟩,⟨⟨⟨Z581,(R (R (R Z6959 u70 70) u89 89) u92 92),Z581,Z581⟩,Z2303,Z3827,(R (R Z5342 u36 36) u86 86)⟩,⟨⟨(R u79 Z788 79),(R (R Z7639 u92 92) u94 94),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2647,(R Z4793 u86 86),(R Z5764 u36 36)⟩,⟨Z1471,Z3201,Z4988,(R Z6079 u70 70)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z3467,(R Z5154 u36 36),Z6656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R Z6746 u68 68) u74 74),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u104 (R u102 Z2071 102) 104),Z3618,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨Z690,(R (R (R Z7107 u74 74) u92 92) u94 94),Z690,Z690⟩,(R u102 Z2383 102),Z3880,(R (R Z5410 u86 86) u124 124)⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z7761 u98 98),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,(R Z2776 u38 38),Z4894,Z5832⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u63 Z3266 63),(R Z5034 u124 124),(R Z6136 u74 74)⟩⟩,⟨⟨⟨Z354,(R (R Z6824 u68 68) u92 92),Z354,Z354⟩,Z2198,Z3697,(R (R Z5248 u36 36) u84 84)⟩,⟨⟨(R u15 Z736 15),(R (R Z7332 u92 92) u94 94),(R u15 Z736 15),(R u15 Z736 15)⟩,(R Z2478 u40 40),Z4747,(R Z5614 u36 36)⟩,⟨(R u88 Z1158 88),(R (R Z2884 u24 24) u40 40),Z4917,(R (R Z5871 u124 124) u126 126)⟩,⟨Z1783,Z3324,(R Z5061 u84 84),Z6336⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R Z6886 u70 70) u74 74),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2261,Z3759,(R (R Z5301 u84 84) u124 124)⟩,⟨⟨(R u15 Z760 15),(R Z7431 u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u49 Z2597 49),(R (R Z4768 u84 84) u86 86),(R Z5711 u36 36)⟩,⟨Z1399,(R Z3093 u58 58),(R Z4941 u86 86),(R (R Z6031 u70 70) u74 74)⟩,⟨(R (R Z1868 u68 68) u98 98),Z3417,(R Z5092 u36 36),(R Z6536 u98 98)⟩⟩,⟨⟨⟨Z590,(R (R Z6978 u70 70) u92 92),Z590,Z590⟩,Z2339,Z3831,(R (R Z5361 u86 86) u124 124)⟩,⟨⟨(R u79 Z792 79),(R (R Z7649 u92 92) u98 98),(R u79 Z792 79),(R u79 Z792 79)⟩,(R (R Z2694 u114 114) u124 124),(R (R Z4797 u86 86) u124 124),(R Z5775 u36 36)⟩,⟨(R Z1497 u94 94),(R u63 Z3237 63),Z4998,(R Z6087 u70 70)⟩,⟨Z1977,Z3510,Z5168,Z6684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R (R Z6716 u68 68) u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u104 Z2004 104),Z3542,Z5183⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u92 92),(R (R Z6989 u70 70) u94 94),(R (R (R Z615 u68 68) u74 74) u92 92),(R (R (R Z615 u68 68) u74 74) u92 92)⟩,Z2348,Z3861,(R (R Z5378 u36 36) u86 86)⟩,⟨⟨Z917,(R (R Z7692 u94 94) u98 98),Z917,Z917⟩,(R u49 Z2707 49),Z4846,(R Z5780 u36 36)⟩,⟨Z1510,(R u63 Z3247 63),Z5009,(R Z6108 u74 74)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R (R Z6782 u68 68) u94 94),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,Z2096,Z3635,(R (R Z5203 u84 84) u86 86)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R (R Z7115 u74 74) u92 92),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,(R u63 (R u15 Z2411 15) 63),(R (R Z4585 u36 36) u126 126),(R (R Z5416 u86 86) u126 126)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u63 Z2826 63),(R Z4899 u124 124),(R Z5859 u126 126)⟩,⟨(R Z1631 u24 24),(R u63 Z3271 63),Z5047,(R Z6155 u74 74)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z6830 u68 68) u94 94),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2214,Z3722,(R (R Z5266 u84 84) u124 124)⟩,⟨⟨(R u79 Z745 79),(R Z7349 u94 94),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u49 Z2509 49),(R Z4752 u86 86),(R Z5650 u124 124)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u104 (R u88 Z2904 88) 104),(R Z4924 u84 84),(R (R Z5959 u68 68) u74 74)⟩,⟨Z1796,Z3359,(R Z5070 u84 84),(R Z6440 u89 89)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R (R Z6920 u70 70) u92 92),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2277,Z3764,(R (R Z5308 u84 84) u124 124)⟩,⟨⟨(R u15 Z765 15),Z7481,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u113 Z2623 113),(R Z4780 u84 84),(R (R Z5716 u36 36) u126 126)⟩,⟨Z1404,(R u127 Z3164 127),(R Z4949 u86 86),(R (R Z6056 u70 70) u92 92)⟩,⟨(R Z1894 u38 38),Z3452,(R Z5138 u36 36),(R Z6560 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6727 u68 68) u70 70),Z158,Z158⟩,(R u104 (R u102 Z2059 102) 104),Z3589,(R Z5188 u124 124)⟩,⟨⟨(R u79 Z647 79),(R Z7031 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2364,Z3868,(R Z5393 u86 86)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z7703 u94 94),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,(R u113 Z2731 113),(R Z4865 u36 36),(R (R Z5785 u36 36) u126 126)⟩,⟨Z1520,(R u127 Z3251 127),(R Z5016 u36 36),(R (R Z6124 u74 74) u92 92)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z6806 u68 68) u89 89) u92 92),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u106 Z2110 106),Z3642,(R (R (R Z5207 u84 84) u86 86) u126 126)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R (R Z7120 u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,(R u127 (R u79 Z2437 79) 127),(R Z4735 u86 86),(R (R Z5471 u36 36) u124 124)⟩,⟨Z1085,(R u127 Z2852 127),(R Z4904 u84 84),(R Z5864 u124 124)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u127 Z3298 127),(R Z5052 u124 124),(R Z6163 u74 74)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z6836 u68 68) u94 94),(R u1 Z424 1),(R u1 Z424 1)⟩,Z2238,Z3739,(R (R Z5274 u36 36) u84 84)⟩,⟨⟨(R u79 Z750 79),Z7395,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u49 Z2524 49),Z4760,(R (R Z5670 u36 36) u124 124)⟩,⟨(R Z1260 u26 26),(R u63 Z3025 63),(R Z4931 u84 84),(R (R Z5984 u68 68) u92 92)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3392,(R Z5077 u86 86),(R Z6472 u92 92)⟩⟩,⟨⟨⟨Z576,(R (R Z6934 u70 70) u92 92),Z576,Z576⟩,(R Z2293 u124 124),Z3813,(R (R (R Z5312 u84 84) u124 124) u126 126)⟩,⟨⟨(R u79 Z785 79),(R (R Z7585 u89 89) u94 94),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u113 Z2635 113),(R Z4786 u86 86),(R Z5751 u126 126)⟩,⟨Z1414,(R Z3198 u58 58),Z4980,(R (R Z6064 u70 70) u98 98)⟩,⟨Z1911,Z3462,(R Z5151 u36 36),Z6612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R (R (R Z6736 u68 68) u74 74) u92 92),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u104 (R u102 Z2068 102) 104),Z3615,(R (R Z5192 u124 124) u126 126)⟩,⟨⟨Z686,(R (R Z7070 u74 74) u92 92),Z686,Z686⟩,Z2378,Z3877,(R (R Z5406 u86 86) u124 124)⟩,⟨⟨Z979,(R Z7728 u94 94),Z979,Z979⟩,Z2753,(R Z4882 u126 126),Z5824⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u127 Z3255 127),(R (R Z5020 u36 36) u126 126),(R (R Z6131 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z6818 u68 68) u92 92) u94 94),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u122 (R u106 Z2174 106) 122),Z3684,(R (R Z5237 u36 36) u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z7165 u74 74),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2454,Z4743,(R Z5598 u36 36)⟩,⟨(R Z1153 u24 24),(R Z2881 u24 24),(R Z4911 u36 36),(R (R Z5868 u124 124) u126 126)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u42 42),Z3317,(R (R Z5056 u124 124) u126 126),Z6272⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R Z6875 u68 68),(R (R (R Z484 u2 2) u26 26) u42 42),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,Z2248,Z3749,(R (R Z5290 u84 84) u124 124)⟩,⟨⟨(R u79 Z755 79),(R Z7426 u92 92),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u49 Z2544 49),Z4765,(R Z5706 u126 126)⟩,⟨(R (R Z1389 u89 89) u92 92),(R u127 Z3063 127),(R (R Z4935 u84 84) u124 124),(R Z6008 u68 68)⟩,⟨(R u104 Z1849 104),Z3399,(R Z5085 u86 86),(R Z6484 u92 92)⟩⟩,⟨⟨⟨Z585,(R (R (R Z6971 u70 70) u92 92) u94 94),Z585,Z585⟩,Z2304,Z3828,(R (R Z5350 u86 86) u124 124)⟩,⟨⟨(R u79 Z789 79),(R (R Z7640 u92 92) u94 94),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2665,(R Z4794 u86 86),(R Z5765 u36 36)⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z3203 u58 58),(R Z4989 u124 124),(R Z6080 u70 70)⟩,⟨(R u102 Z1958 102),Z3498,(R (R Z5155 u36 36) u124 124),Z6659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R (R Z6768 u68 68) u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u104 (R u102 Z2072 102) 104),Z3619,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z691,(R (R (R Z7108 u74 74) u92 92) u98 98),Z691,Z691⟩,(R u106 (R u102 Z2385 102) 106),Z3881,(R Z5412 u86 86)⟩,⟨⟨Z1025,Z7846,Z1025,Z1025⟩,(R Z2778 u38 38),Z4895,(R Z5836 u126 126)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R u63 Z3267 63),(R Z5035 u126 126),(R Z6139 u74 74)⟩⟩,⟨⟨⟨Z364,(R (R Z6825 u68 68) u92 92),Z364,Z364⟩,Z2204,Z3701,(R Z5254 u84 84)⟩,⟨⟨(R u15 Z741 15),(R (R Z7333 u92 92) u98 98),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2479 u40 40),Z4748,(R (R Z5615 u36 36) u124 124)⟩,⟨Z1181,(R (R Z2885 u24 24) u40 40),Z4918,(R (R Z5872 u124 124) u126 126)⟩,⟨(R Z1787 u36 36),Z3328,(R (R Z5063 u36 36) u84 84),(R (R Z6408 u89 89) u94 94)⟩⟩,⟨⟨⟨(R u15 Z525 15),(R (R (R Z6889 u70 70) u74 74) u92 92),(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z2264 u36 36) u42 42),Z3760,(R Z5303 u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z7432 u92 92),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u49 Z2598 49),(R Z4771 u84 84),(R Z5712 u36 36)⟩,⟨Z1400,(R Z3094 u58 58),(R (R Z4942 u36 36) u86 86),(R (R Z6032 u70 70) u74 74)⟩,⟨Z1871,Z3420,(R Z5101 u126 126),(R Z6548 u98 98)⟩⟩,⟨⟨⟨Z591,(R (R Z6979 u70 70) u92 92),Z591,Z591⟩,Z2342,Z3832,(R (R Z5363 u36 36) u86 86)⟩,⟨⟨(R u79 Z794 79),(R (R Z7650 u92 92) u98 98),(R u79 Z794 79),(R u79 Z794 79)⟩,(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R Z4798 u86 86) u126 126),(R Z5776 u36 36)⟩,⟨Z1503,(R u63 Z3238 63),Z4999,(R Z6088 u70 70)⟩,⟨Z1990,Z3517,(R Z5170 u124 124),Z6692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14661 ok14661)
