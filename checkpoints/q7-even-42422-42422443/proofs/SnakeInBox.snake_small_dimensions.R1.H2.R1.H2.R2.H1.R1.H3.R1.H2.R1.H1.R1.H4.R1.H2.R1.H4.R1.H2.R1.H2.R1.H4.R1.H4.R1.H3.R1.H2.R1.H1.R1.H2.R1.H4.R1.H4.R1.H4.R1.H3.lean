import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s36384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 765703199339659302) (lf 57349)) (node (lf 57727649128457) (lf 864776894657396764) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1044957723861254236) (lf 16175194345) (lf 16175194345))) (node (node (lf 1946296333) (lf 3457393) (lf 1044932977064558640) (lf 1946296333)) (node (lf 12685041813) (lf 1008901980485435432) (lf 12685041813) (lf 12685041813)) (node (lf 118211661586583) (lf 860280997248581652) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131065) (lf 8560090965708674318344) (lf 8121131065) (lf 8121131065))) (node (node (lf 14295474325) (lf 138546787147816) (lf 8117459203021131530290) (lf 14295474325)) (node (lf 1548475) (lf 9298023799943902789678) (lf 1548475) (lf 1548475)) (node (lf 139103322218653) (lf 1062972119015325738) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 7305712370893166362636) (lf 909407) (lf 909407))) (node (node (lf 8117414157133615939732) (lf 9150287701274697891856) (lf 9003002003250161090620) (lf 8117414157133615939732)) (node (lf 15637995717) (lf 9150548936441364922432) (lf 15637995717) (lf 15637995717)) (node (lf 13282196226605860044840) (lf 882808887433527356) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178773) (lf 801722100888240148) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 8560118003799113007142) (lf 1409359877)) (node (lf 1400973) (lf 9297942725255005323292) (lf 1400973) (lf 1400973)) (node (lf 133605361344659) (lf 1044957718224109576) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 6567671468958578475016) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 3375485) (lf 990895278289027120) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 1116994970222805032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1004411578487455764) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 9002857859474782650376) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416376969) (lf 963877535123947578) (lf 7231970454783723536440) (lf 12416376969)) (node (lf 532543) (lf 9298239972726016966702) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 111063492804656) (lf 1843297) (lf 1843297)) (node (lf 1827007) (lf 7748479264659274694668) (lf 1827007) (lf 1827007))) (node (node (lf 1564827) (lf 7822203192758487072784) (lf 8560280149878373056580) (lf 1564827)) (node (lf 58829979639883) (lf 9298113889528636407886) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 1004411581708681284) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 8117369114535909539860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 1044928579018031146) (lf 13355901063)) (node (lf 131403384971431) (lf 9150449837458353291292) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 801717705861644300) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250566740) (lf 7748299118475156291592) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10805715081) (lf 878307490117713936) (lf 1062960569982206000) (lf 10805715081)) (node (lf 66524816023593) (lf 1080980466318344232) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 860285396503117862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 8707854069482969071624) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 8117477220718175928376) (lf 10537361547)) (node (lf 1153027620231151800) (lf 7822284280641524072506) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 860290894866645042) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 9002902897670079692812) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813393) (lf 7822284257551779889168) (lf 8560280153176907939914) (lf 10805813393)) (node (lf 7315480589) (lf 8265123246295321624660) (lf 7315480589) (lf 7315480589)) (node (lf 16980484331) (lf 909835982755938374) (lf 16980484331) (lf 16980484331)) (node (lf 3227955) (lf 7748479269057321205780) (lf 3227955) (lf 3227955)))) (node (node (node (lf 5033271307) (lf 3260771) (lf 9002893906963499352106) (lf 5033271307)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 945860934504169484) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 8560054936911655288840) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 1008892084880695324) (lf 7305757427780161077298) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1135039055815114792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 1098983323579875366) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 8707529812508821061644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 1117012567442522202) (lf 8707746011679214305340) (lf 85837127537679366701088780)) (node (lf 14228693186) (lf 7822347334334842257472) (lf 14228693186) (lf 14228693186)) (node (lf 16577798375) (lf 882810542673657912) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 6789149498030877360148) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 9298113855443775946768) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 9298239994716249522262) (lf 16040714443) (lf 16040714443)) (node (lf 16040943791) (lf 1044946171204460618) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 882796790993518630) (lf 90119)) (node (lf 10994736881380318601250) (lf 981870486713860124) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102157552558725185994768402) (lf 882810539452432392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 1099000919389798492) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537279629) (lf 3178869) (lf 882806686598234160) (lf 10537279629)) (node (lf 1548473) (lf 837769590141796392) (lf 1548473) (lf 1548473)) (node (lf 1108007568553853078) (lf 860285395295158292) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 7231952413996934955016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691175955) (lf 963877534318641198) (lf 8707773027779420438578) (lf 3691175955)) (node (lf 16980091067) (lf 7896161322331974303790) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 105015708942384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 8707664920497642422284) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 837748699420753936) (lf 7453376426261984362564) (lf 270363)) (node (lf 15637995657) (lf 9298140903429819285568) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 990895278490615868) (lf 16712016103) (lf 16712016103)) (node (lf 3293461) (lf 909808493555744788) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 8560136018197622521894) (lf 4630683653)) (node (lf 1941693) (lf 7084387479601361141788) (lf 1941693) (lf 1941693)) (node (lf 8929206032956583854226) (lf 1099000913752653832) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 7305541231908302716936) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 891820483057057840) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 963875879145439272) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 1004418175557320724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 8707745983091911983112) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458889) (lf 954870336271843392) (lf 8560136028093227171896) (lf 12416458889)) (node (lf 1581247) (lf 7822284278442500816950) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 120959097602096) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 9002857861673805905932) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 8855220860888101011472) (lf 9003056050843736145988) (lf 1826967)) (node (lf 129206509461643) (lf 9150548944137946316878) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224444023324234301610) (lf 945863680263340100) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 6936804515414115024916) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541129293831) (lf 3293533) (lf 7231925411090868355114) (lf 22541129293831)) (node (lf 1071961176664227982) (lf 8043708243428550230044) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 1004403881369075724) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576213) (lf 9002677715489687502856) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 981891930814890000) (lf 1062964968028782640) (lf 1812111379)) (node (lf 1515703) (lf 1008923970718318632) (lf 1515703) (lf 1515703)) (node (lf 53332555817045) (lf 860290894061338662) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 9003074032256896827400) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 981901280086278228) (lf 8560235107285029503032) (lf 14698111123)) (node (lf 1597507) (lf 9150449853951027707962) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 1004410480989077554) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 8707773006888699510796) (lf 17248952545) (lf 17248952545))) (node (node (lf 1581217) (lf 8855301925681393827856) (lf 9003074068540780544074) (lf 1581217)) (node (lf 7315628045) (lf 8855446078252865290324) (lf 7315628045) (lf 7315628045)) (node (lf 7584211051) (lf 990900776048754758) (lf 7584211051) (lf 7584211051)) (node (lf 3424567) (lf 9002857866071852417044) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476770955) (lf 3211625) (lf 8560235099588448108586) (lf 11476770955)) (node (lf 12550856883) (lf 9298140883638609985564) (lf 12550856883) (lf 12550856883)) (node (lf 134704470204565) (lf 1004423672578670604) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 828737101985349640) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509573) (lf 1135014318951071772) (lf 8560136024794692288562) (lf 46731190509573)) (node (lf 9224227824150620029082) (lf 9150404811357684154414) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 93464864096298) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 8560036924712169029644) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736230924) (lf 1135030264486920288) (lf 8707755018878469062716) (lf 85837127663781805736230924)) (node (lf 12027736546106338197510) (lf 8855365002464456196160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 1004411580903374904) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 9002758786880050085908) (lf 3178761) (lf 3178761))) (node (node (lf 126456052433063) (lf 9150548910053085855760) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714383) (lf 9298239996915272777818) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 1062972121162809418) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 8707773011286746021908) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 1062940778772693030) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1134992876326158364) (lf 11745452171) (lf 11745452171)) (node (lf 120410953392339) (lf 1004411577682149384) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255348851) (lf 1099005860212703327) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973575) (lf 3309941) (lf 990893079265738800) (lf 1140973575)) (node (lf 16443187349) (lf 1080963973643681832) (lf 16443187349) (lf 16443187349)) (node (lf 8120967255) (lf 828743701672427540) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284712) (lf 8707691939896383438856) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1499287) (lf 1116999921649516590) (lf 8707809056576439468082) (lf 1499287)) (node (lf 16980123837) (lf 9150539919346505515054) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 107756703440944) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 7453313345080875483148) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 981863889644093456) (lf 8117477227315245695044) (lf 86441664369572614215221262)) (node (lf 1908873) (lf 9150666030031676768320) (lf 1908873) (lf 1908873)) (node (lf 7315742795) (lf 1044957721713770556) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 1062930883168043028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 9002893904764476096550) (lf 4765048839)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 860278797688422412) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867109) (lf 8559919828922833928200) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 3473791) (lf 1044942872669356080) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 1116998268757737512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 1044957719029415956) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 9002902895471056437256) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165137297544) (lf 1080971125838446656) (lf 7453367412465659838520) (lf 101165137297544)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 127558314950704) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 8117450174931155845132) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 8264961079325340647440) (lf 8117513257211776352326) (lf 1318945)) (node (lf 1053955576127045770) (lf 9298140911126400680014) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389501035) (lf 1044942872669577284) (lf 8389501035) (lf 8389501035)) (node (lf 3309867) (lf 7748461254658811691028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972292462395396) (lf 3440993) (lf 7231970447087142141994) (lf 1188972292462395396)) (node (lf 35737416622097) (lf 9298086840443081441308) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995510293) (lf 882810539720867852) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 7231871349203642138632) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 1062977062656868400) (lf 10134659219)) (node (lf 1581241) (lf 1008926169741606952) (lf 1581241) (lf 1581241)) (node (lf 6241869909) (lf 909818390569893926) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 6789068428839538032652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 1135023667417153620) (lf 9003002001051137835064) (lf 8043618171440365453450)) (node (lf 680003) (lf 8855392020763685584954) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1004423675128807474) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 8707809035685718540300) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 8265069165716397735952) (lf 9003056058540317540434) (lf 319523)) (node (lf 1495254456089477132) (lf 9298239993616737894484) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7449960527) (lf 1062958370959122502) (lf 7449960527) (lf 7449960527)) (node (lf 3391803) (lf 8117450179329202356244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476885643) (lf 3342697) (lf 9003056036550084984874) (lf 11476885643)) (node (lf 16308986035) (lf 9150666010240467468316) (lf 16308986035) (lf 16308986035)) (node (lf 1098995421161226388) (lf 1062954524816015372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 1062924286098276360) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243039678052057092) (lf 105557613084712) (lf 7453367409167124955186) (lf 1243039678052057092)) (node (lf 68723839311931) (lf 8855274920576303972398) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890978005) (lf 882810541734133802) (lf 123709890978005) (lf 123709890978005)) (node (lf 9335178535360133824700) (lf 909804095509233676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 702640709391581200) (lf 8560199080687033729084) (lf 121508719730843)) (node (lf 15503843527) (lf 8043735284817523802176) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 945857083193573432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 7231889370199221420052) (lf 3293449) (lf 3293449))) (node (node (lf 31339370061863) (lf 9150593946049359642640) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695889) (lf 9298276029010826690656) (lf 1695889) (lf 1695889)) (node (lf 13577380161132323242088) (lf 1004423677276291154) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 8707809040083765051412) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 6936804525309719674918) (lf 1204363)) (node (lf 15771984011) (lf 7822203199355556839452) (lf 15771984011) (lf 15771984011)) (node (lf 133604958691475) (lf 1004418174752014344) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 1099008066416705644) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 3506553) (lf 882808885621522480) (lf 9731956875)) (node (lf 2007189) (lf 954865381221548072) (lf 2007189) (lf 2007189)) (node (lf 1549304248956272724) (lf 882810540257738772) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410315186360) (lf 7748479262460251439112) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159239) (lf 1008913531129298998) (lf 9003001997752602951730) (lf 12282159239)) (node (lf 1548445) (lf 8855446057362144362542) (lf 1548445) (lf 1548445)) (node (lf 1843423) (lf 108864469516336) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 9002839847275296391180) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 1134986279256391696) (lf 8117513256112264724548) (lf 1564833)) (node (lf 7181295691) (lf 8043735292514105196622) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 1098981670956818492) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 7231925398996240449556) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 846770192460939306) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 7896071240443822080028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045651) (lf 105012756086796) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681444) (lf 6789068426640514777096) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035244966473436856328) (lf 878287698908119056) (lf 1098987168514752560) (lf 10035244966473436856328)) (node (lf 1515577) (lf 1117005965339246632) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 1098983322371915796) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 8560235080896750436360) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 1135014321366990912) (lf 8707746009480191049784) (lf 3959660571)) (node (lf 96718788228421268288176160) (lf 9150548930943806783542) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 134148203995184) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 7453376395475658784780) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 8855274904083629555728) (lf 9003074066341757288518) (lf 4362346513)) (node (lf 7315480645) (lf 9298276019115222040654) (lf 7315480645) (lf 7315480645)) (node (lf 8389501029) (lf 1062972120760156228) (lf 8389501029) (lf 8389501029)) (node (lf 3522863) (lf 9002839851673342902292) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122439) (lf 3539297) (lf 8560136020396645777450) (lf 1122439)) (node (lf 62126769446953) (lf 8855392004271011168284) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206611) (lf 1004411577950584844) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 6567806576947399835656) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 927848736091652124) (lf 7231952437086679138354) (lf 12013723795)) (node (lf 1531963) (lf 1080987063388209192) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1004423674323501094) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 7453151215494289850380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 7453367414664683094076) (lf 33537050976269)) (node (lf 1728707) (lf 9298140900131284402234) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1062972119552196658) (lf 7449927751) (lf 7449927751)) (node (lf 3260675) (lf 8707908114877520871436) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 8043735258429244735504) (lf 9003074085033454960744) (lf 30239724216359)) (node (lf 12322848423038629232654) (lf 9150566962934502342742) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194343) (lf 945866978798223434) (lf 16175194343) (lf 16175194343)) (node (lf 3244349) (lf 7453376399873705295892) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1155085) (lf 3285391) (lf 882803388063301680) (lf 1155085)) (node (lf 1515699) (lf 837765192095219752) (lf 1515699) (lf 1515699)) (node (lf 5839151175) (lf 1098955282677751820) (lf 5839151175) (lf 5839151175)) (node (lf 66528440393785) (lf 7305712368694143107080) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1220755) (lf 123158389325864) (lf 8707746006181656166450) (lf 1220755)) (node (lf 1423205656064114716) (lf 7896071250339426730030) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 121510733455517) (lf 1004413778987139114) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056863) (lf 1062926485121531916) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 7822122127965194256400) (lf 8560235109484052758588) (lf 121508719730837)) (node (lf 15503777927) (lf 9298113881832055013440) (lf 15503777927) (lf 15503777927)) (node (lf 13282196226605860044900) (lf 1062950674377728056) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408145) (lf 8117333085738890510356) (lf 3408145) (lf 3408145))) (node (node (lf 57728185999399) (lf 9298275985030361579536) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974497) (lf 630578720997998600) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323209264) (lf 1062972121699680338) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3293509) (lf 9003001981259928535060) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 801731996492890150) (lf 90117)) (node (lf 57728185999369) (lf 927827290380107804) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 1004400582565707784) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 1062970465587028060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 1062947375842476080) (lf 9887580933094851559428)) (node (lf 1466517) (lf 1080959575597105192) (lf 1466517) (lf 1466517)) (node (lf 1108007568553951430) (lf 1004396185324437524) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121032761) (lf 8707664918298619166728) (lf 8121032761) (lf 8121032761))) (node (node (lf 1745045) (lf 878307492130979886) (lf 8560181060790966075442) (lf 1745045)) (node (lf 12685107357) (lf 7822347324439237607470) (lf 12685107357) (lf 12685107357)) (node (lf 139103053717661) (lf 1098983323848310826) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138689183988937637950) (lf 7748434228663000907788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939724) (lf 9297861653864642740240) (lf 8707908141265799938108) (lf 8117414157133615939724)) (node (lf 13356277897) (lf 9298122889031309770816) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860028456) (lf 1004411581171810364) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195157) (lf 828743699055116308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 8707691956389057855526) (lf 4630585349)) (node (lf 1941675) (lf 7084369465202851627036) (lf 1941675) (lf 1941675)) (node (lf 8929206034056162730178) (lf 1062924286098661384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 3391869) (lf 1044938474622779440) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 1135009369000722472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 909808494965243924) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 7453367386077380771848) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805747849) (lf 1008913531397734458) (lf 7305757431078695960632) (lf 10805747849)) (node (lf 516155) (lf 9298276001523035996206) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 111057050353712) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 8117414146134136815628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 7895990169053459496976) (lf 8707854102468317904964) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 8043744299713359953998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 909834889686761540) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 8560090972305744085012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 1062942977795948586) (lf 13356032135)) (node (lf 855780147877691534) (lf 9298023790048298139676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820741) (lf 1004400582834143244) (lf 6241820741) (lf 6241820741)) (node (lf 139104933028083) (lf 8117233999950018412552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720655664502898824) (lf 927848735286345744) (lf 1098989367538040880) (lf 720655664502898824)) (node (lf 1405158271937331240) (lf 1117009263874179112) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9224371956933029609626) (lf 1004400584578973734) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 9003001974662858768392) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 1117005970372755534) (lf 8560199078488010473528) (lf 12550643867)) (node (lf 9445602264933595545760) (lf 8043645209526441345082) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990851) (lf 846774592856358962) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 7748542315054057996300) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329821) (lf 7896071233846752313360) (lf 8707854105766852788298) (lf 12953329821)) (node (lf 7315628101) (lf 8855419056655101018196) (lf 7315628101) (lf 7315628101)) (node (lf 16980517101) (lf 1004413780866187334) (lf 16980517101) (lf 16980517101)) (node (lf 3277107) (lf 8117414150532183326740) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5033517067) (lf 3309923) (lf 8707755008982864412714) (lf 5033517067)) (node (lf 11289668611578869858322) (lf 8855401011470265925660) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134705007206597) (lf 945832893937762316) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 8707628889501600137224) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7453331380370105925682) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1135043453861691432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 1098969576328912934) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527037) (lf 9002677717688710758412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 9002893916859104002108) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 7896134310629814681664) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 882806688410271800) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 6936723450620822208532) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 8043744265628499492880) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 8855446081551400173658) (lf 13893197967) (lf 13893197967)) (node (lf 16040911055) (lf 1044957722653294666) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 7748542319452104507412) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 909818389160394790) (lf 155655)) (node (lf 10994736874783047434250) (lf 1008892084880736284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 1062977068226936936) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85771571798154) (lf 3195253) (lf 891813885987192880) (lf 85771571798154)) (node (lf 16443220153) (lf 864791188308672552) (lf 16443220153) (lf 16443220153)) (node (lf 9076798001593970114710) (lf 801722103908155412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 7453313342881852227592) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 981891932828155950) (lf 9002920932959310135346) (lf 5838921751)) (node (lf 139100906021021) (lf 8043735274921919152174) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763703452) (lf 103358321360944) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105567) (lf 9002812825677532119052) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 864770297587630096) (lf 8707755023276515573828) (lf 270351)) (node (lf 1908933) (lf 8855446067257749012544) (lf 1908933) (lf 1908933)) (node (lf 16712081641) (lf 1004423675799896124) (lf 16712081641) (lf 16712081641)) (node (lf 3326229) (lf 945837291111579668) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3293523) (lf 8707709970787567370278) (lf 1105927)) (node (lf 1941645) (lf 7822257242551085383708) (lf 1941645) (lf 1941645)) (node (lf 8929206034056095482002) (lf 860268902083624972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 7453115184498247565320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 3359103) (lf 909834881834975280) (lf 1187857)) (node (lf 135801968418983) (lf 981890277923356712) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 990873288258060308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 9002893888271801679880) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302433935496) (lf 963877535526600768) (lf 8707709980683172020280) (lf 828750302433935496)) (node (lf 1564859) (lf 7896071254737473241142) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 122610311200816) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 7305793435686459179020) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 9150368766067990708240) (lf 9003074065242245660740) (lf 1564815)) (node (lf 129207314768011) (lf 8265123242996786741326) (lf 129207314768011) (lf 129207314768011)) (node (lf 1941613) (lf 1004418178778546244) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 7231952420594004721684) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541129293829) (lf 3318163) (lf 8707664936990316838954) (lf 22541129293829)) (node (lf 35737416622121) (lf 8265069172313467502620) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704818709) (lf 860290892316508172) (lf 5704818709) (lf 5704818709)) (node (lf 16980549875) (lf 747672308155727880) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 1008913528579162128) (lf 1098993765584617520) (lf 3422724115)) (node (lf 16711622839) (lf 1080981565829988392) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 882796792805621798) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 6272559594774731063308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 1008922877850550356) (lf 9002956965054864048184) (lf 12550627467)) (node (lf 565315) (lf 9298023806540972556346) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1004411580500721714) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 9002920912068589207564) (lf 17248952513) (lf 17248952513))) (node (node (lf 1843361) (lf 9150449830861283524624) (lf 8560280157574954451026) (lf 1843361)) (node (lf 1495254456089526340) (lf 9150593983432754987092) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7584211047) (lf 1004423676470984774) (lf 7584211047) (lf 7584211047)) (node (lf 3277113) (lf 7305793440084505690132) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13624254603) (lf 3228009) (lf 8707809052178392956970) (lf 13624254603)) (node (lf 12282388627) (lf 8855446047466539712540) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1044940126306500620) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 846751500763267080) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243008891726479364) (lf 107214061027368) (lf 8707709977384637136946) (lf 1243008891726479364)) (node (lf 9224227824150619963546) (lf 7084387489496965791790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 860285396771553322) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 828739301008605196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86322065875085) (lf 1117024662070427760) (lf 9002902924058358759484) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 9150512907644345892928) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 909828286174543928) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 765693303735009300) (lf 3211529) (lf 3211529))) (node (node (lf 126455515504774) (lf 9298122862643030704144) (lf 126455515504774) (lf 126455515504774)) (node (lf 8781650092016033906830) (lf 9298276025712291807322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1098989367538212938) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 9002920916466635718676) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 1098969576328527910) (lf 1138823)) (node (lf 15772016811) (lf 6862972507520915324956) (lf 15772016811) (lf 15772016811)) (node (lf 133605092925651) (lf 909801897895477256) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 1099005867393450088) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 3252619) (lf 1044936275599491120) (lf 3154255887)) (node (lf 1548437) (lf 1116992771199516712) (lf 1548437) (lf 1548437)) (node (lf 8120967253) (lf 1004403881905946644) (lf 8120967253) (lf 8120967253)) (node (lf 9445854497302812360888) (lf 7231970428395444469768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1761431) (lf 878307492667850806) (lf 9002956961756329164850) (lf 1761431)) (node (lf 12953559197) (lf 9298113871936450363438) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 107764957872176) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 8117396131735627300876) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 1008885487810969616) (lf 8560199085085080240196) (lf 1319067)) (node (lf 127556637982856) (lf 9298239982621621616704) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742763) (lf 1062954528037240892) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 1098959680723877908) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 8560199068592405823526) (lf 9597689991)) (node (lf 26941189349415) (lf 9297996768450533867548) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433491) (lf 1004393985764278284) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 8707493781512778776584) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035244958226898321416) (lf 3506559) (lf 1062957271447273520) (lf 10035244958226898321416)) (node (lf 9076653869361651925142) (lf 1135012667535654952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 1062954525352886292) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 8560199052099731406856) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808402568) (lf 1116998268757737507) (lf 7748515317645549535288) (lf 101165808402568)) (node (lf 35738222010417) (lf 9298023804341949300790) (lf 35738222010417) (lf 35738222010417)) (node (lf 942187) (lf 129755190755376) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 8560172032700990390284) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 9150404794865009737744) (lf 8560235114981610897478) (lf 2214830097)) (node (lf 1053962173196812426) (lf 8855446074954330406990) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930661) (lf 1044957722250641476) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326251) (lf 8117396136133673811988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188972292932182022) (lf 3473761) (lf 7305757423382114566186) (lf 1188972292932182022)) (node (lf 62126769446959) (lf 7896161312436369653788) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045589) (lf 882782499154460684) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114389) (lf 8560036922513145774088) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403094675) (lf 107212853018652) (lf 1099005860212703280) (lf 10403094675)) (node (lf 16711688377) (lf 1080983764853276712) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 945847187588923430) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 6936642381429482881036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 981902379597906006) (lf 8707908139066776682552) (lf 1286173)) (node (lf 1614019) (lf 9150539925943575281722) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1044940128856637490) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 9002956940865608237068) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 8855364976076177129488) (lf 9003074072938827055186) (lf 352291)) (node (lf 1695823) (lf 9298276022413756923988) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1062972120894373958) (lf 7449927759) (lf 7449927759)) (node (lf 3506491) (lf 8560172037099036901396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624369291) (lf 3178861) (lf 9003074050948594499626) (lf 13624369291)) (node (lf 16308920467) (lf 9298239962830412316700) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 1062926485121916940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 1098953083654111240) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 107215269134376) (lf 7748515314347014651954) (lf 10182981046450943836164)) (node (lf 68723570860061) (lf 9150422825756193669166) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 882798991828877354) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872510601273245884) (lf 945832893065068556) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88521223348365) (lf 6420169578360718196752) (lf 8707773033276978577468) (lf 88521223348365)) (node (lf 13893165191) (lf 8265096213702441074752) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 990893079467360312) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 7305676346494193844244) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663433) (lf 9298167898639304491024) (lf 26940786663433) (lf 26940786663433)) (node (lf 16175079631) (lf 9298276037806919712880) (lf 16175079631) (lf 16175079631)) (node (lf 111225898279995991999184944) (lf 1044950569250971730) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3195205) (lf 9002956945263654748180) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 7231952430489609371686) (lf 1597579)) (node (lf 129205167055019) (lf 8264925057125391384604) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 990866691188293640) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 5460866824533992112136) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 3539321) (lf 891816085010481200) (lf 9731956871)) (node (lf 1098981675520901268) (lf 963872580610506792) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 189124053745748) (lf 882786897200971796) (lf 189124053745748) (lf 189124053745748)) (node (lf 1153058410180968632) (lf 8117414143935113560072) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 8707908135768241799218) (lf 14429642887)) (node (lf 2072765) (lf 9150593962542034059310) (lf 2072765) (lf 2072765)) (node (lf 1827035) (lf 108858027065392) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 7231970430594467725324) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 6862972500923845558288) (lf 8560235113882099269700) (lf 1826977)) (node (lf 5302214667) (lf 8265096221399022469198) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 1099000917242314812) (lf 15906726091) (lf 15906726091)) (node (lf 3473695) (lf 7305712375291212873748) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 882798990016774186) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 8043645193033766928412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995624981) (lf 76972189679628) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681428) (lf 6936642379230459625480) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731956877) (lf 107212047712272) (lf 945866977925742640) (lf 9731956877)) (node (lf 35737953558569) (lf 1135020364117164072) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 8707809033486695284744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 954876383787122766) (lf 9002893914660080746552) (lf 6107144219)) (node (lf 96718788228421268019740704) (lf 9150566945342316298294) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990887) (lf 860288695843356722) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 8117459182130410602508) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830161) (lf 9150422809263519252496) (lf 8560235117180634153034) (lf 6509830161)) (node (lf 5033730061) (lf 8043744303011894837332) (lf 5033730061) (lf 5033730061)) (node (lf 13429788193594314408036) (lf 1098986074036666436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211569) (lf 7231970434992514236436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187977) (lf 3162467) (lf 7453367404769078444074) (lf 1187977)) (node (lf 62125695639569) (lf 9150539909450900865052) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785941) (lf 909832137485139980) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 6936741458422261956616) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 8117396152626348228658) (lf 14161207443)) (node (lf 33539064487979) (lf 1117015860944044072) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 1044957720237375526) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719069) (lf 7748299120674179547148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237020685) (lf 1135024766928781398) (lf 7748515319844572790844) (lf 51129237020685)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1098983324385181746) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 9003056020057410568204) (lf 3285391) (lf 3285391))) (node (node (lf 30239321546759) (lf 8265096187314162008080) (lf 30239321546759) (lf 30239321546759)) (node (lf 12322920488879339945998) (lf 8855446079352376918102) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 1004418179181199434) (lf 16175194319) (lf 16175194319)) (node (lf 3277117) (lf 7748524305053594992660) (lf 3277117) (lf 3277117)))) (node (node (node (lf 15944059559947) (lf 3375473) (lf 909824986230177840) (lf 15944059559947)) (node (lf 12416606357) (lf 864786790262095912) (lf 12416606357) (lf 12416606357)) (node (lf 7986667591) (lf 1099000914021089292) (lf 7986667591) (lf 7986667591)) (node (lf 70926621122617) (lf 7453286321284087955464) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14295408787) (lf 131954482479144) (lf 9002893911361545863218) (lf 14295408787)) (node (lf 1423205656265465884) (lf 8265006131814288850990) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103053766813) (lf 945860936517435434) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 1098955282677366796) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730829) (lf 7895909104260166680592) (lf 8707809062073997606972) (lf 121508719730829)) (node (lf 127008023109831) (lf 8043744292016778559552) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 1098983324787834936) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457297) (lf 8560054943508725055508) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241161) (lf 783712100156768284) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843345) (lf 666607518017028104) (lf 1843345) (lf 1843345)) (node (lf 13577380161132188991536) (lf 1098993765584724050) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3342661) (lf 8707908119275567382548) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 828753594659766310) (lf 155653)) (node (lf 10920940896786848227336) (lf 954848888546983964) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 47834460741651) (lf 860288693024784392) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175177961) (lf 1062972122370768988) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940491) (lf 3506545) (lf 1098976173398310960) (lf 9731940491)) (node (lf 2007219) (lf 1116988373152940072) (lf 2007219) (lf 2007219)) (node (lf 999917328870719638) (lf 105013292957716) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943288) (lf 9002812823478508863496) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295474325) (lf 927848737299611694) (lf 9002902918560800620594) (lf 14295474325)) (node (lf 16980091067) (lf 8265069182209072152622) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520916) (lf 1098971775352168490) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105595) (lf 8117369110137863028748) (lf 2105595) (lf 2105595))) (node (node (lf 8117414155484147122316) (lf 783705503087001616) (lf 9003056046445689634876) (lf 8117414155484147122316)) (node (lf 1908935) (lf 8855419045659984740416) (lf 1908935) (lf 1908935)) (node (lf 136905372803303) (lf 1004413780195098684) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 846758097833033748) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 7231970444888118886438) (lf 1409392645)) (node (lf 15906201741) (lf 7822239228152575868956) (lf 15906201741) (lf 15906201741)) (node (lf 8043744303020015894674) (lf 1062972116733624328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 6936606350433440595976) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 3416479) (lf 1062952873400696880) (lf 13892706439)) (node (lf 101717107957927) (lf 927847081589604392) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1004413777510744084) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599027) (lf 7748515291257270468616) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458901) (lf 1135014320964337722) (lf 7748479288848530505784) (lf 12416458901)) (node (lf 516151) (lf 7084387493895012302902) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 122609103093808) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 8560136003903971360780) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 8043564121643404345360) (lf 9003002007648207601732) (lf 1237135)) (node (lf 129207314800843) (lf 8265105228598277226574) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 909834883244310596) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 8707664924895688933396) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 1098971775351783466) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 7822347314543632957468) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499029) (lf 860288693293219852) (lf 7852499029) (lf 7852499029)) (node (lf 136905641320661) (lf 8559955857719852957704) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 954870333050617872) (lf 990907372917112880) (lf 1204243)) (node (lf 11511308769138242404392) (lf 1135023662652096552) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9224371956382669815962) (lf 860288695038050342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 8707908112678497615880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 1135020368882270286) (lf 8707773031077955321912) (lf 14698127515)) (node (lf 1153027620231151776) (lf 8265006138411358617658) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 133056612319426) (lf 882810542271004722) (lf 133056612319426) (lf 133056612319426)) (node (lf 17249018081) (lf 8117477196528920117260) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813469) (lf 8043645186436697161744) (lf 8707908148962381332554) (lf 15100813469)) (node (lf 6241689613) (lf 9150566961834990714964) (lf 6241689613) (lf 6241689613)) (node (lf 138554573168874) (lf 945864779774967878) (lf 138554573168874) (lf 138554573168874)) (node (lf 3309875) (lf 8560136008302017871892) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597722763) (lf 3342691) (lf 9002902914162754109482) (lf 9597722763)) (node (lf 11289920813158002606098) (lf 9298122869240100470812) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330671253) (lf 1004418175020449804) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 9002776794681489833992) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 7748479285549995622450) (lf 1220629)) (node (lf 7010609527555859234970) (lf 6863008546213539004462) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 1099000915765919782) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 747674507178983436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280076) (lf 1080987068958376032) (lf 7453376421863937851452) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 8043708263219759530048) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 1004410481391730744) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 8560036929110215540756) (lf 3482023) (lf 3482023))) (node (node (lf 127005338427527) (lf 8265105194513416765456) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040714439) (lf 9150593986731289870426) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 1062960575552520266) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 8117477200926966628372) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 945847186716229670) (lf 155659)) (node (lf 10994736881380117200906) (lf 1080949679992406044) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 1004410478170505224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 1062977062656868447) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 3228021) (lf 909828284765110320) (lf 1171471)) (node (lf 1515669) (lf 954863182198259752) (lf 1515669) (lf 1515669)) (node (lf 6510272597) (lf 1004400583371014164) (lf 6510272597) (lf 6510272597)) (node (lf 136905641238713) (lf 8117396129536604045320) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237139) (lf 1008913530592428078) (lf 8117513246216660074546) (lf 1237139)) (node (lf 1581245) (lf 8265096203806836424750) (lf 1581245) (lf 1581245)) (node (lf 1135030266232471708) (lf 105015977410608) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105535) (lf 6936804511016068513804) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 954842291477217296) (lf 9002902928456405270596) (lf 221199)) (node (lf 1613961) (lf 9150593972437638709312) (lf 1613961) (lf 1613961)) (node (lf 136355549880550) (lf 1044940129527726140) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375389) (lf 990873288056373268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 8560172046994641551398) (lf 2617319431)) (node (lf 15906349197) (lf 8264979100320919928860) (lf 15906349197) (lf 15906349197)) (node (lf 1744981) (lf 666609717040283660) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 7748263089678137262088) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 3383707) (lf 945863679390810160) (lf 26939175837705)) (node (lf 135801968320663) (lf 1008911876090232872) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 1004423673115541524) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 8560181037701221892104) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970997764232) (lf 981891934036115520) (lf 9002857885863061717048) (lf 87970997764232)) (node (lf 1564855) (lf 8265006136212335362102) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 127556167467056) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 7453367388276404027404) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 9297942718657935556624) (lf 8560199086184591867974) (lf 1826959)) (node (lf 1053962173398212802) (lf 8855419053356566134862) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930667) (lf 990899676537126980) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244331) (lf 7305739396888977145876) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188959098322862084) (lf 3375457) (lf 9002812842170206535722) (lf 1188959098322862084)) (node (lf 26941189333009) (lf 8855364982673246896156) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852433429) (lf 846753702135431180) (lf 7852433429) (lf 7852433429)) (node (lf 16443662549) (lf 6789149491433807593480) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 1062970465587003440) (lf 5570207763)) (node (lf 12953526455) (lf 1117010363385823272) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 1004410480183771174) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 666609713886167052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 1080980471888609364) (lf 8560280143281303289912) (lf 14698111115)) (node (lf 581699) (lf 8265069188806141919290) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 945853783786119218) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 8117513225325939146764) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 9298023783451228373008) (lf 9003002015344788996178) (lf 12953329809)) (node (lf 1495245658788495372) (lf 9298167936022699835476) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7584211023) (lf 1044943972181205062) (lf 7584211023) (lf 7584211023)) (node (lf 3326265) (lf 7453367392674450538516) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11476787339) (lf 3260777) (lf 8707854088174666743850) (lf 11476787339)) (node (lf 16308953267) (lf 9150593952646429409308) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 1044912086343999500) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 882780298319101960) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 107214866432040) (lf 9002857882564526833714) (lf 10182981046450943836164)) (node (lf 1548349) (lf 7600896323561772761134) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 860288695306485802) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 846753699786522636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186381) (lf 1135039060579942512) (lf 7748542341442337062972) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 9298086860234290741312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1004413779926663224) (lf 16577781927) (lf 16577781927)) (node (lf 3227913) (lf 6567806583544469602324) (lf 3227913) (lf 3227913))) (node (node (lf 126456052375686) (lf 8265123208911926280208) (lf 126456052375686) (lf 126456052375686)) (node (lf 1843407) (lf 9150666047623862812768) (lf 1843407) (lf 1843407)) (node (lf 62129856946281) (lf 1099000918181838922) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 8117513229723985657876) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 7231925408891845099558) (lf 1204359)) (node (lf 12550758539) (lf 7084333436405832597532) (lf 12550758539) (lf 12550758539)) (node (lf 133605361361107) (lf 1004413776705437704) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 1099008064269221996) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 3424633) (lf 1062950674377408560) (lf 5301739535)) (node (lf 2007229) (lf 1135007169977434152) (lf 2007229) (lf 2007229)) (node (lf 1549304248956272724) (lf 860290892853379092) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410315284664) (lf 7305757404690416893960) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159251) (lf 954870335600754742) (lf 8560280139982768406578) (lf 12282159251)) (node (lf 16980123837) (lf 8855401021365870575662) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 107758515421232) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 8560117989505461846028) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 1080943082922639376) (lf 8707773037675025088580) (lf 1319063)) (node (lf 1663051) (lf 9298276011418640646208) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1062972120223285308) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 6789203541226405904404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3293529) (lf 8707908129171172032550) (lf 10134560903)) (node (lf 61026184060971) (lf 7600923335263932383260) (lf 61026184060971) (lf 61026184060971)) (node (lf 5704933397) (lf 860280996711710732) (lf 5704933397) (lf 5704933397)) (node (lf 68727329300565) (lf 9002641686692668473352) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10035244966473436872716) (lf 3539327) (lf 1098986069003108400) (lf 10035244966473436872716)) (node (lf 9076653869361651826838) (lf 963883575726948392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1062930883168428052) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 8707773004689676255240) (lf 16846119099) (lf 16846119099))) (node (node (lf 101165808386184) (lf 1116998268757762112) (lf 8117450199120411656248) (lf 101165808386184)) (node (lf 96718788228421268288241712) (lf 8855392018564662329398) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942115) (lf 129757338239024) (lf 942115) (lf 942115)) (node (lf 8657969249) (lf 8707745985290935238668) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 7084387473004291375120) (lf 8560280150977884684358) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 9150593980134220103758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194661) (lf 1062957277017636932) (lf 7584194661) (lf 7584194661)) (node (lf 3359023) (lf 8560117993903508357140) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188972292932182020) (lf 3490145) (lf 7748479281151949111338) (lf 1188972292932182020)) (node (lf 62125695688721) (lf 8043735265026314502172) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 1004410478438940684) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 8707610875103090622472) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013707411) (lf 878304192388087836) (lf 1099008059235991600) (lf 12013707411)) (node (lf 2039993) (lf 1117012562409111592) (lf 2039993) (lf 2039993)) (node (lf 8389369947) (lf 1004418176765280294) (lf 8389369947) (lf 8389369947)) (node (lf 139105067180253) (lf 7231790286609372577804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537051025429) (lf 1008923977362178134) (lf 9003074058645175894072) (lf 33537051025429)) (node (lf 1630403) (lf 9298113878533520130106) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1044957721042681906) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 8560280119092047478796) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 9298086833846011674640) (lf 8707908158857985982556) (lf 417827)) (node (lf 61028197556295) (lf 8265123247394833252438) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1098987168514957382) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 8707745989688981749780) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624500363) (lf 3244397) (lf 828760191729549360) (lf 13624500363)) (node (lf 133602945163411) (lf 9298275991627431346204) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269653250196) (lf 1062972117002059788) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150697582724241866934) (lf 6936777487219280986120) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243039678521843716) (lf 116561319460904) (lf 8117450195821876772914) (lf 1243039678521843716)) (node (lf 68723839311901) (lf 9297996778346138517550) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 1004410480452206634) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 990868890009862156) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682637) (lf 6862891436130552741904) (lf 9002920938456868274236) (lf 121506840682637)) (node (lf 15503909063) (lf 8855392024062220468288) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 1044936275599810616) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 7453250299084138692628) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128487) (lf 9150666003643397701648) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101190289) (lf 122609640030271) (lf 15101190289) (lf 15101190289)) (node (lf 13577312605488510992432) (lf 1044957723190165586) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3227973) (lf 8560280123490093989908) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 106662426919046) (lf 3359055) (lf 7453313359374526644262) (lf 106662426919046)) (node (lf 1053944579064422538) (lf 8855220867485170778140) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 1004423672310235144) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 6124949611188743929864) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 3187075) (lf 909830483788398640) (lf 11745239183)) (node (lf 1499191) (lf 1008908577555300392) (lf 1499191) (lf 1499191)) (node (lf 189124053827670) (lf 1004410478975811604) (lf 189124053827670) (lf 189124053827670)) (node (lf 2056315) (lf 8560136001704948105224) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 878307492936286266) (lf 9003056040948131495986) (lf 14429905047)) (node (lf 16980091037) (lf 9298167915131978907694) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 122608834625584) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 7305757406889440149516) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 7084333429808762830864) (lf 8707809066472044118084) (lf 1269911)) (node (lf 7181393995) (lf 8855392031758801862734) (lf 7181393995) (lf 7181393995)) (node (lf 15906726059) (lf 891820491177246788) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 7453286327881157722132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 909820588183650346) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 8265006121918684200988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158341) (lf 122604942131212) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 7231790284410349322248) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731940489) (lf 878297594512916496) (lf 990902974870536240) (lf 9731940489)) (node (lf 66524816023607) (lf 963886874261880872) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 860280998456541222) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 9002956938666584981512) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 963883583041880142) (lf 8117459206319666413624) (lf 6107389979)) (node (lf 106115557171361) (lf 9150593966940080570422) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892547) (lf 1004403883919212594) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 8560181039900245147660) (lf 17249050865) (lf 17249050865))) (node (node (lf 6510092321) (lf 9297996761853464100880) (lf 8707809069770579001418) (lf 6510092321)) (node (lf 7315628107) (lf 8855401042256591503444) (lf 7315628107) (lf 7315628107)) (node (lf 139104396091627) (lf 1098986069003329604) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162419) (lf 7305757411287486660628) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3195235) (lf 8560172049193664806954) (lf 1138699)) (node (lf 62126769446929) (lf 9298113862040845713436) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470319301) (lf 909804096918732812) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 7231889363602151653384) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 9002839868166017318962) (lf 12013756563)) (node (lf 67624059232307) (lf 1135030259721961512) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725987057749) (lf 1062954526560845862) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653533) (lf 8117234002149041668108) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 1008926176385433690) (lf 8117450201319434911804) (lf 51131384569877)) (node (lf 6778691653) (lf 9298239979323086733370) (lf 6778691653) (lf 6778691653)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 9003074034455920082956) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 8855391997673941401616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339913230) (lf 9150593984532266614870) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 990902975072010314) (lf 16175194287) (lf 16175194287)) (node (lf 3309885) (lf 8560181044298291658772) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1140957195) (lf 3408241) (lf 945853783786012720) (lf 1140957195)) (node (lf 16443187379) (lf 927837185984806952) (lf 16443187379) (lf 16443187379)) (node (lf 5839052823) (lf 860278798225293332) (lf 5839052823) (lf 5839052823)) (node (lf 8121131113) (lf 7748434226463977652232) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537312403) (lf 136352529055784) (lf 7453376416366379712562) (lf 10537312403)) (node (lf 12953559227) (lf 8855301942174068244526) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218709) (lf 1004423674591936554) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007711) (lf 6936777489418304241676) (lf 1007711) (lf 1007711))) (node (node (lf 6936696433977169445004) (lf 8264843985735028801552) (lf 8560280145480326545468) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 8265105220901695832128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 1098979471933562936) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490065) (lf 8707628896098669903892) (lf 3490065) (lf 3490065))) (node (node (lf 31339370061833) (lf 819740897712603164) (lf 31339370061833) (lf 31339370061833)) (node (lf 1974417) (lf 860278797419986952) (lf 1974417) (lf 1974417)) (node (lf 132507192107241) (lf 1099000918718709842) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162439) (lf 9003056024455457079316) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 846767993437683750) (lf 286725)) (node (lf 1400875) (lf 963856087935942684) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 860290892048072712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952557) (lf 1098999263142862940) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246859) (lf 3539313) (lf 846777889042399280) (lf 10537246859)) (node (lf 16443138197) (lf 1135002771930857512) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553951382) (lf 81370236190740) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 6936804508817045258248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 954870335063883822) (lf 8560199075189475590194) (lf 1237015)) (node (lf 12685107357) (lf 9298086850338686091310) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197329564) (lf 105015306240048) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 8560090967907697573900) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615890572) (lf 819734300642836496) (lf 9003074060844199149628) (lf 8117414157133615890572)) (node (lf 1630345) (lf 9150566950839874437184) (lf 1630345) (lf 1630345)) (node (lf 16175145191) (lf 945860937725395004) (lf 16175145191) (lf 16175145191)) (node (lf 3277077) (lf 882786895388868628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 7305757421183091310630) (lf 4630618117)) (node (lf 1548429) (lf 9150404801462079504412) (lf 1548429) (lf 1548429)) (node (lf 8929188018558074372242) (lf 1098953083654496264) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 7231754255613330292744) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 3506557) (lf 1098981670956531760) (lf 13892968591)) (node (lf 101717107859607) (lf 954868679756480552) (lf 101717107859607) (lf 101717107859607)) (node (lf 104575551798932480008470554) (lf 945837291984273428) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 8117450172732132589576) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416360585) (lf 927848738507571264) (lf 8117414170323392626744) (lf 12416360585)) (node (lf 516143) (lf 9150422830154240180278) (lf 516143) (lf 516143)) (node (lf 15101304993) (lf 115461539381296) (lf 15101304993) (lf 15101304993)) (node (lf 8658067577) (lf 8707709956493916209164) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 8264925050528321617936) (lf 8707908145663846449220) (lf 1564823)) (node (lf 120410416439435) (lf 8855401038958056620110) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 1004413780731969604) (lf 15772246187) (lf 15772246187)) (node (lf 3424553) (lf 9002812830075578630164) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3244381) (lf 6936777505910978658346) (lf 1122313)) (node (lf 1071961176664260750) (lf 7896134290838605381660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820693) (lf 828739303625916428) (lf 6241820693) (lf 6241820693)) (node (lf 16712114419) (lf 8707529810309797806088) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675923) (lf 963877532305375248) (lf 1044950569250865200) (lf 1543675923)) (node (lf 12953526455) (lf 981902372551442472) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1004403883113906214) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 9003056017858387312648) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 963886881576763476) (lf 8117513249515194957880) (lf 12550627475)) (node (lf 1153027620231119008) (lf 8855301948771138011194) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726437) (lf 882803389875388466) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 8560199054298754662412) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319057) (lf 8265006115321614434320) (lf 9003056054142271029322) (lf 1319057)) (node (lf 7315431437) (lf 9298140914424935563348) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 1004418178912763974) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 8707709960891962720276) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10403029131) (lf 3178857) (lf 8560199070791429079082) (lf 10403029131)) (node (lf 11289920815357025861650) (lf 8265123215508996046876) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206549) (lf 990868890211549196) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130775) (lf 801715503818473480) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190509587) (lf 1116999920441557020) (lf 8117414167024857743410) (lf 46731190509587)) (node (lf 9224227824150620029098) (lf 7822239238048180518958) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 105014769352746) (lf 8389369941) (lf 8389369941)) (node (lf 139104127525053) (lf 6789149493632830849036) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663780156267462668) (lf 1117015865977405536) (lf 8560181066288524214332) (lf 85837127663780156267462668)) (node (lf 12027664488512300269574) (lf 8265069192104676802624) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 891813887665029176) (lf 16040911047) (lf 16040911047)) (node (lf 3383707) (lf 8707610881700160389140) (lf 3383707) (lf 3383707))) (node (node (lf 100067236438150) (lf 8855401004873196158992) (lf 100067236438150) (lf 100067236438150)) (node (lf 13893165199) (lf 9298167939321234718810) (lf 13893165199) (lf 13893165199)) (node (lf 16040714415) (lf 1062960569982378058) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 8560199058696801173524) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 1044926379994775590) (lf 286739)) (node (lf 12550791339) (lf 1116978477548240924) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222074355730) (lf 891787499385962504) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986913395) (lf 1062977070374420584) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973579) (lf 3277173) (lf 945857082320945200) (lf 1140973579)) (node (lf 2007225) (lf 1008906378532012072) (lf 2007225) (lf 2007225)) (node (lf 8120885333) (lf 860288693830090772) (lf 8120885333) (lf 8120885333)) (node (lf 141303956185273) (lf 8560117987306438590472) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237127) (lf 1080971124630487086) (lf 8560235103986494619698) (lf 1237127)) (node (lf 12953559197) (lf 8855392014166615818286) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 103360468844592) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 7231952416195958210572) (lf 2056439) (lf 2056439))) (node (node (lf 778255) (lf 963849490866176016) (lf 7748542345840383574084) (lf 778255)) (node (lf 15637979273) (lf 9298167925027583557696) (lf 15637979273) (lf 15637979273)) (node (lf 1925227) (lf 1044938474623066172) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 1044916484390125588) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 8707745999584586399782) (lf 4764803079)) (node (lf 129754989936780) (lf 8855274910680699322396) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241820755) (lf 1004384090159480844) (lf 6241820755) (lf 6241820755)) (node (lf 68727329415253) (lf 8117197971152999383048) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 82208726765350394861289480) (lf 3408255) (lf 990899676335603760) (lf 82208726765350394861289480)) (node (lf 7010591510958326464662) (lf 1080969471201902632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 1044916484390510612) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 8707754990291166740488) (lf 16846315707) (lf 16846315707))) (node (node (lf 101165808402580) (lf 1008913531800387648) (lf 7305793459875714990136) (lf 101165808402580)) (node (lf 1564847) (lf 8855301946572114755638) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 127550328922160) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 7748515293456293724172) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 7084369458605781860368) (lf 8707773038774536716358) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 9150566958536455831630) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 1004423676336767044) (lf 7584194667) (lf 7584194667)) (node (lf 3260715) (lf 7453313349478921994260) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 7231952432688632627242) (lf 9740061023700435124228)) (node (lf 62125695688745) (lf 9150512887853136592924) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045637) (lf 1004406080392364044) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 6936723444023752441864) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570453523) (lf 1116999919636250640) (lf 1098999263142838320) (lf 5570453523)) (node (lf 16711622839) (lf 1135024762163740712) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1004411579695415334) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 6567707499954620760076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 1117009268907638868) (lf 8707854095871248138296) (lf 14698373275)) (node (lf 614467) (lf 8265096210403906191418) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 945853784658690098) (lf 7315693637) (lf 7315693637)) (node (lf 9482761497348356702400) (lf 8560235083095773691916) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15101075617) (lf 7896134284241535614992) (lf 8707908153360427843666) (lf 15101075617)) (node (lf 1495254456089526284) (lf 9150666041026793046100) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7584210991) (lf 1044957722384859206) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 7748515297854340235284) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3309929) (lf 8707908131370195288106) (lf 13624270987)) (node (lf 12550824083) (lf 9298167905236374257692) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 1044957718492545036) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 1044909887320358920) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243039678521843730) (lf 105557411561507) (lf 7305793456577180106802) (lf 1243039678521843730)) (node (lf 35738222026781) (lf 7822257252446690033710) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983196) (lf 860290894329774122) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445872513899808129212) (lf 882782497342357516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230797) (lf 1135043458626453624) (lf 8117477222917199183932) (lf 121506572230797)) (node (lf 14430101703) (lf 7896161332227578953792) (lf 14430101703) (lf 14430101703)) (node (lf 15503777959) (lf 945860937456959544) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 6936741465019331723284) (lf 3260681) (lf 3260681))) (node (node (lf 1035927981531652230) (lf 8855446040869469945872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1974479) (lf 9298240000213807661152) (lf 1974479) (lf 1974479)) (node (lf 62129722695729) (lf 990907373118521426) (lf 62129722695729) (lf 62129722695729)) (node (lf 3547567) (lf 8560235087493820203028) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 9002812839971183280166) (lf 1597575)) (node (lf 15772115115) (lf 7600842270470639566876) (lf 15772115115) (lf 15772115115)) (node (lf 120410819158163) (lf 945830694914506760) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 1099008059235991647) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 3449251) (lf 1098979471933243440) (lf 5301985295)) (node (lf 16443220117) (lf 864793387331960872) (lf 16443220117) (lf 16443220117)) (node (lf 189122443133012) (lf 1004406080929234964) (lf 189122443133012) (lf 189122443133012)) (node (lf 1121531563521933496) (lf 7453331357280361742344) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 8707854092572713254962) (lf 14429642899)) (node (lf 139101174472861) (lf 9298140893534214635566) (lf 139101174472861) (lf 139101174472861)) (node (lf 778319) (lf 122608700391472) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 8707691942095406694412) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 1116971880478474256) (lf 9002920942854914785348) (lf 1319055)) (node (lf 6107553867) (lf 7896161339924160348238) (lf 6107553867) (lf 6107553867)) (node (lf 16040960235) (lf 1098983325056270396) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 6936777493816350752788) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3342681) (lf 828755793683021866) (lf 11208302727)) (node (lf 25841409253391) (lf 7822284264148849655836) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 765688908842614796) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 666607514862911496) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035244966473436872712) (lf 107215269134371) (lf 1062958370958917680) (lf 10035244966473436872712)) (node (lf 9076653868811560468630) (lf 1080977167783411752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 1062972117538930708) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 9002920909869565952008) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 1116999922857476160) (lf 8560172056890246201400) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 9150539923744552026166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 134153237332016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 9002893890470824935436) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 7822257235954015617040) (lf 9003056051943247773766) (lf 6509830173)) (node (lf 6241738821) (lf 9298167932724164952142) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 1062957271447494724) (lf 8389533805) (lf 8389533805)) (node (lf 3506479) (lf 8707691946493453205524) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9731907719) (lf 3514795) (lf 8117414162626811232298) (lf 9731907719)) (node (lf 35737416572945) (lf 8265096193911231774748) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330785989) (lf 891789698409218060) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863572) (lf 765686706665242632) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161191059) (lf 878307490923020316) (lf 6936804531906789441586) (lf 14161191059)) (node (lf 16711688377) (lf 1135026961187029032) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 990883183862710310) (lf 6241869853) (lf 6241869853)) (node (lf 139105067049149) (lf 7305577262904345001996) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537319477269) (lf 1080981571400237142) (lf 7305793462074738245692) (lf 33537319477269)) (node (lf 1663171) (lf 8265123232001670463546) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1062954527366152242) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 8707854071681992327180) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 7896161305839299887120) (lf 9003056064037875679324) (lf 1368103)) (node (lf 12322920488879339946054) (lf 8855419057754612645974) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194347) (lf 1099000917913403462) (lf 16175194347) (lf 16175194347)) (node (lf 3178813) (lf 9002893894868871446548) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7453250302387237781643) (lf 3260781) (lf 846774590507466800) (lf 7453250302387237781643)) (node (lf 1089973376620322962) (lf 819750793317302312) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 1098983321835044876) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7231925392399170682888) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 117660831105064) (lf 8560172053591711318066) (lf 10537312403)) (node (lf 1423205656265465914) (lf 7822284274044454305838) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103053766869) (lf 1004411579963850794) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056879) (lf 1044912086343614476) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 7084252365015470014480) (lf 8117513251714218213436) (lf 121506572181645)) (node (lf 14430036103) (lf 9150539929242110165056) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642281) (lf 1062954527768805432) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 7748398204264028389396) (lf 3375377) (lf 3375377))) (node (node (lf 31338833174537) (lf 9298239956233342550032) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174932113) (lf 860264503768612872) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242032) (lf 1062964968028889170) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3260741) (lf 8707854076080038838292) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 872488965) (lf 3408207) (lf 8117396146029278461990) (lf 872488965)) (node (lf 1548459) (lf 9150368772665060474908) (lf 1548459) (lf 1548459)) (node (lf 133605092909203) (lf 1044909887320743944) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 6272523563778688778248) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 3219847) (lf 945859281344233520) (lf 11745222795)) (node (lf 31339772796967) (lf 1080966172666970152) (lf 31339772796967) (lf 31339772796967)) (node (lf 189124053827668) (lf 891794096455729172) (lf 189124053827668) (lf 189124053827668)) (node (lf 8389615707) (lf 8707709954294892953608) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659209) (lf 954870335869190202) (lf 9003074055346641010738) (lf 10134659209)) (node (lf 16980091037) (lf 9150666020136072118318) (lf 16980091037) (lf 16980091037)) (node (lf 1827023) (lf 111055640977456) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 7453331359479384997900) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 7600842263873569800208) (lf 9002956971651933814852) (lf 1269903)) (node (lf 6107521035) (lf 9150539936938691559502) (lf 6107521035) (lf 6107521035)) (node (lf 16040943819) (lf 891820484734795844) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 7748434233061047418900) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 945849385739485226) (lf 11208417415)) (node (lf 96218744414351) (lf 8855301932278463594524) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 860285394758287372) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 7305577260705321746440) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10805715085) (lf 878301992559493136) (lf 1044946171204288560) (lf 10805715085)) (node (lf 66524279136297) (lf 1008922871206674472) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 105014500917286) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558077) (lf 8560280116893024223240) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537361555) (lf 1008919579315667022) (lf 8560181064089500958776) (lf 10537361555)) (node (lf 869299194305118368) (lf 7600923351756606799930) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990891) (lf 846774590708875314) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 8707754992490189996044) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319069) (lf 7600923328666862616592) (lf 9002956974950468698186) (lf 1319069)) (node (lf 6241738765) (lf 9298122900026426048596) (lf 6241738765) (lf 6241738765)) (node (lf 16175177963) (lf 1099000917779185732) (lf 16175177963) (lf 16175177963)) (node (lf 3195187) (lf 7453331363877431509012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2885787659) (lf 3228003) (lf 8707746001783609655338) (lf 2885787659)) (node (lf 11216124835161333678120) (lf 8043744272225569259548) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 117112149942421) (lf 1004413776973873164) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 8117333079141820743688) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 7231970451485188653106) (lf 14161240211)) (node (lf 67624059232299) (lf 1117024657037197352) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555767837) (lf 1062972118746890278) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224522429) (lf 8559955859918876213260) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569869) (lf 1080983770423492698) (lf 8560172059089269456956) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 9298276008120105762874) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 860290895269298232) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 747678905225494548) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 9150539902853831098384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 9298167937122211463254) (lf 13893198023) (lf 13893198023)) (node (lf 16040943823) (lf 1004423676739420234) (lf 16040943823) (lf 16040943823)) (node (lf 3326269) (lf 8707754996888236507156) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1140957189) (lf 3441009) (lf 990889780730806320) (lf 1140957189)) (node (lf 1548467) (lf 954858784151683112) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 1004393986301149204) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 8117369107938839773192) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286293) (lf 138546786926627) (lf 7748524321546269409330) (lf 1286293)) (node (lf 12953559227) (lf 9150449847353957941294) (lf 12953559227) (lf 12953559227)) (node (lf 123709890928797) (lf 1062954526829281322) (lf 123709890928797) (lf 123709890928797)) (node (lf 974959) (lf 7231925394598193938444) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 8855139796094808195088) (lf 8707854098070271393852) (lf 8117288054694580748428)) (node (lf 1630405) (lf 8855401031261475225664) (lf 1630405) (lf 1630405)) (node (lf 13282196222757368004648) (lf 882810542942093372) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522833) (lf 9002776801278559600660) (lf 3522833) (lf 3522833))) (node (node (lf 57728186064937) (lf 837755296490520604) (lf 57728186064937) (lf 57728186064937)) (node (lf 131956429406352) (lf 105012487651336) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 1044956066809110620) (lf 16175194349) (lf 16175194349)) (node (lf 3211591) (lf 9003074038853966594068) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec98d81eaa64b072c09945bd8b7a1512991c14d24594c8601b804307254c7e021856f06f94c7635586a504ed4c6e051809f00390d7e1a5835ea6330cb4334811105654c5e27e8528a62b3e3485081591de947960a591e4a62710cc22684491f9d109e1ac8426a623044c977530f8272058a986c44123314c2e0db885902c61e563f78794a61304f4351840309514c1e35582e6a60b124c2478b7c9593124c2478ac8a60317642eb8544855f0cb408882ae90a3214444ac8971129390e9808e4302ba057c70d4e439c86056471753038aca1632980ce3b1c4a056c74d4f4b87720f1c7a552ff9fae10d48cf52fd9ff2469421f91cca5f71c1c38786e8a5f30d2c01480f10f5a0d7a97bcab1141e0bbc55044278c52109a97ac35906a611c2979c141010e05f2978c73d0b861baa977c51d0cde0dd424452ed8a3a1dec96b866f09114bae85a8f93087e432a974c1cb025d109e0708426a5cf0d5c2d38544a5cb14f400b81eca5c714640e5873f0a510ba619582e8a5c3064c0ce812aa5bf072c29452dd8b26017c29b820b10ca1ece3f087b2a5b7035c21452d9a5a64b5e01b81eca5ab146c28e8422a5a715b42b48722a5a3083c173426583aa0992967c1bf02554b3612a8afea597296c5a982ef16ed4b261ac80d7084d4b1e35582e8a58b0d6421352c38b821512960c555005e4afe2bf8051257b21bc3b8c84b0ee14aee2b281e890130ca40e4831106851ed640487b4a573024c11d42eb86560baa95bc32b0d560baa124c32f04914ad619481c3067d4ace2a5857ea5630914957c5e50bc21512956c47909354aa60e9805f04190d1e3a683469e933d249548f3107723d5a954cf4925520edc79a52ab8a960d7a954c3bd1e933d247a283c31e594a9e38787050d314a9639486caa547044c24351a3877e0eec8d152a18326067409651f583a6018c10647f990961fe242fc193033a04ca3c4c84b0f111eb63fd878b8fc21e2a3d0c5390a761ada3bdc56f23e9197e194874d039e0d0a084c1bb0e6a14442e7832701260b644268853115a220c3cb87b511561dec440929b047602d405b85f70bf2081c2ab802d00be007c2c98547041a1ec43d6884b11261d7442f87a1002214dc0ef81090cbe064438181370d3a0baa94fc74d253b073c1a2529b8b9e0c9c12a809304714a6645188a510f90c5e18b92978e820d1294ac72d066d4a4e28887350a454a460e683448de7022404386f300760072947ceef044e4262946c615089a032c078826525171ef43c05289a4ce1cec391528786aa147c28e837c8d1f1a243478722a50b1134078528380c6082a3dec89d0f794a061278259133904d62a286430b8904c60988195026949fe0818474a4fb038421542a1864a0a8293dc76b0fe5492e190924aa4f30d5401e80a706f909d600e91fb04ea0aca93bc06b075d49d60a28141075d49ce45687b4a4e31444291816124df213c3c7c8a50f1d49b60898132a4d717e4934c8091039499e35386a50a89499603583b0a4c7168c1d686ad0a8949861948346a4bf1a342c6525d831a02d292dc6a909f61bba92cc13b0955495e2e7824f0bf149562e781d90475494e03583b2a4a314440de924b0a46493e3f5885590ae2152926c3250576492e0de833a830f193c3764185830a064c0c3524988aa032c07952478aba00c41b55245838e04ca3b5c89f0ed5490e05e808a8d37100423546978d361c1c34b52418ea61fc291fc6c108a618fa91ec1bf025d48ee3fa8875912621d291cc6c30c7d1d6e3ad888f0c7d48de339811d056548d6091811f035d48ce22080cd01e548c6339811d090d1e1e43c87868d0f1a1c3458722a45f1774124522d8d521302914c35724510a9e2b282a7245700fc0f652298b4e01d41d85227852a09fc7d35223a4463bba069c6b305cd034606980d1035d48963de889d1111488e11590b2a4430cbc12351e18a3e179c1f546f382d605cc04381af01a24782378c6f10e0a1bca8f0c08b003a05ac0b991e08f4b219c2bf47638ec61e92402c84b1009485638185f911562026456887a8ffb227440447538ea61ff2003c007000a485290fc7fd113a219a40cc883103148361a9920c8f5322743d4475f900a15fc3af886ea43b0ef4857521b822606ba3e6c7630f99416e2c9859120b520a63ad8828a43315541b448698afe1d5e3ab8868a42f15fc2988636a42b0b6c30a82668f871d6c3e15213871648461bf8f3c8fff1d5c3ff479f913e1e7a907ceed04523be2906c46906c1090e197824290231d7c408520b8f3e227c3d5479d913a1e72904c7c1240f224c3d652058aae15fa901c0b92403214c8ffc8830ef547f608b811b003947ee08c8115003947e6087810d00390d161948344a3ef1aa40a284c0a3eb010c0f647678f9e22b4450433986420ce23b2c5cf0e6a144c04981bb0a46213442987670eca20e43bd8881095602d41e085f693af277c4ed849113ad47ce0ca819d030547c60df8111026547be0a08145076547b68f69145078e44c28f6c3c1077644e28f5c3c722b147a60cb819f0305479e8f38f27078a45fa8f3c3c707863c8a8f2c70d0e0a085417551e3a3c624c446082551205478e8f1890f04a223328f1c25304ba22f28f0c03f035d477e129825d13552f965f28493091e2f525f2cbe5091a2f628eec43108863fb28edc1bd066d) (ReplayFast.packedGroup 6 0x4fb41e283bf21554fb685783bb21794fae35982eaa7d306fc09953e78d5213cc37753e58126173c95553e3841e4e8c0cf92b6a7c304e41778164a7bf0bd43968338a7bb06cc9ec93af85e64eba9edc09304a202d29ecc4e50e56148a9ebc20f0e0a1c24175819f27454f56429888123fe2134939825b0126173c92b88af03f602da084c25502114f4e10793d1a7461c4417553cf82724f3635082e2a437147490d53cb8e5a4f2619c86cd278f223c3f253c581ee00729e1c41125454f060c693a6a77f49cc3bb53bd89e614a29ddc6a3072e12aa9dcc2130b514ede8fd82b4a76b1ad426253b3810a00729d8c4c50986104428653af827213940db884f0f1e02040b253ad838e030a9d5c25d26ed4ea608882b2a6e717349b953a786724df405a53818b9e094c9c053a5813a4e8e1079220a7034e049b585f6a74316dc39484ed02761a7c1cb86cd114e12aa9cfc6cd11531e54454539d827a12aa9cdc197034a04b29ccc11105694e5e01b81eaa69b4d34291525da4ba05929cac56503d54e4e9be8338a7230514261538f831a4e362e683daa71704ec26c93898d3e12aa453c7e1114d4e1e0df810102fd4e160a786b5098517ee38b84888beb17ec37b85f4a70706dc2915381836a4dfe39b8338a6fb1df43f5537b813a48829bcc50126d14dde39c8339249f493c2915375822204ba9b9c09507b54dc644085f8a6df05949378522a6db1aa4261536b8fda221a9b4c1c50a514d9e09d869f080612a29b2c5cd0bf14d8e291936190aa22129afc81d0eed4d762ee9220a6b7179c91053598baa08ea975d31325d54d5e73684491ce54d568ff8790a6a720a43fb53518d3e12a29a7c1a502654d36366888f109d4cde9a49201016d0d1e1948346a62f1fe43cb53098f661e6a97fd09521120f1c77552dd83864982968c033006a06ba95cc1c924c14ac6072812aa407480c9a452ab816a17dc3bfc77f110d4a562a89332a51b0dbc24452858d3e2272941c095016d4a060149332a4e3177412247d58faa2162084c32b0211498e0e992dc84eb0cb413a52178a92485a3b2c4cb0ec9496619792b0a4ab07549465251836e49c2926d31325fd49260109284a47f153491f5227849e495290cc32124a1476e1959336a347146498b48b58a264c22459c3c1234522c601192aa915f0c9c95c48ad865e4b42452c25b2501228e1909294913f1654941489d8a264962449c34d2431220e39c924c90af0d5c931484b805249220c3c73b030d2106149922684c70754131433b86420cea11cc327047108260e98208841b074c106420b83a6082a1d1c34f0745148e288852286cb0d341b2436b869a0daa151c3250545077e0e881de83bb07440ee423b864e08ea11ec3270479099e0ea82668fdf0c848ed433786420cda19ac3210669102e1a8840a86cf0d341b34369869a0da21b6c34d06d9101e1a88406881f0d44207440986a21022253c513094d12ae28984aa87b7145c1ed44a58a2612923f6c7ef0fd91f563f787d48f731fbc3dc477f8fde1dfa3c9c8570f25206e42b881a9047215c41147e190ae21023bec8570ef900463f080108fbf1f843ef47738fc21dca3e3c7e10f8d1d76425875c9093212c4244835909620d2415c84b1055220644188809043220c410488f914a228a41dc8a51075205e45288168fa322943e84861915a21823b0c8ad0ec120e64568838903b22b440e47cf915a1f3a43cc879111d20ce43c88328fb721e43ed47cb90f21f2a423c893108d2036449880c8fb3224c3ec477591261dd2418c89f10611eee44f87ba90b7227442d4751913a1d42412c89d10491c0e4588702915722d43814865915e1c0a431c8b30e05218645587028a6f218429b485d90ba14da42dc85b0a6d1e6e43285368f2f218c29b41918f3606423b0c797032100463b080108ebb1d7400847598eb200423aac75500211d463a88010a69711949a342e186460b82171c32305c512a628984a887b3145c1ec43d78a2e0f5a1eec51707b910361a8840ca3bb112c8ee53238a364c8a983c32b260d48b628d922c868f073c1a352df8a324b7a951c51d25454b1e19592c6a5b70d6496d480985a220229a4c1bb2525492e39c924aa3eb16548fa527586ae49d293bc35724ed49f6314927ca4a70d5c929526586ae4992923c34d248d48be197922e81a70cac06951f789f647da122c32f04890fae28f83ea86c30d5c1b044bd8a3612f29a3c35306c10ed61ab83b4875f0d5c1d743ad86ae0eb2158c32d05610ad619682b4856f0cb415b442386b2108a173c32b05cd0b9619582e488570d64215442586b21092245c51d0915122628e8488890f147424342b3865a0aca1bec35506f90ec61ab83b087670d5c1d9442986b210a2241c51d0905121628e848486830ca41a0434386520d0a19fc329067d14a628c8528898b146c26244c18a36130225fc51b097d130e28d84c2a3df0d5c8f7531f86aa4c7a98cc2cf26314b561ac92d4862f070c18b52318a3a48c291bc32d246d4d160658265251603ca9a1c8890c79091e0f381ed0ad2091a9a0c77b03da15941c947998f32064299fc02906bd4cf607988978f5a0d7a3d3c8970f4d1f2644b87c8a677489413253398bba182a99bc20f05c94cd60a1817ca66718f4998c35f265f1fe4448532d81964be2995c1c906894ca63c48890a64f)) (q (ReplayFast.packedGroup 6 0x88467f8d332a130ccc0f781f1065e0ca4a844c35845630d413c8c44986b09fc1118c3503de0cbc1948c4b187207c4119833314f5385670a85510a9a31441158db49c2b545c2a7828518ee08ac70a5517850a36eaa8ac0190115544e1798b24aa23031497c550f888248e63099238a55716dc955550d8cfe18f2a85c44b06bd54261198a7aaa0f1a0c2bf48ab85b622aa5fbcbf70046007c6284bf79812009c5fb55058aaa15f2514c61d258907be514832d065e4aec0f7527ba4f60d7aa81c17701155336011835f24f6013a0f7d4cd03de28a2a80c8050f2d53fe3ad8802a9fb165498491f483df52540f78392a9f714e42e254f98cae53de29f85c4a9eb0954a2387b5115d53ce12e825515ed53c615d8b36a9df166c93254ed8dc2195aa75c4ad084553a622a932ca9cf00bc02854e5815a013a98bd31706bd538e29c855324ca0f4c1b454e187a6224aa6fc32b065e53762d380750439536e2f7857ca85b50b42bf54d98b26216aa66ca29268e5254a6654d781965314a6ad329249153162a494c4a9a70dac298840aa9a30dac20594cf9052200a3b2c13d0d461d92a66c1a70332040c096475f805e155423c85490cfa1d7c1b554cb865a0cbc95d54c98a9219f496054c78f0e03c2a62c61519c107be196832f0ade010c0f754c38b161a42a60c3ad075e14e400981eea97f10b49a354bd8026022aa5dc3df245152e62aa8364a96f12b492954a98bde2aba670c67d089a18f266ec61d0cad33262319346998b0cac1968cc181c218a413b4cbf8b36171265ec6810c792ff643a85ba9157000c002820d2412099a3dcc7b9115528a638a832b0e1a0cbc1948a29044208ac1138cbf197a33746648bfd198a0a3c13c8ce10dd6330436182db15462bd41258b4a97fb28a41138cc9044232f465f822b06560cbc194833329520a1466082db15d62a5c12681fd17fa26d2a54ccc9197e0ccc66e87150e1a0cbc1948ce10dd61b0c5808ab3049a07f44e68bfd817a2ff2514d4a9145230c2a58c615019652c4a5ac2bd295552ce99480f0a95b185406594ad296309943e294af8f1203c2a56c2bf295703c4994863c98fb1e1c0754c31834e06640974a29997e52a463e8c310e2a0cac0cc81a1065e0ca4144828f04f233240be8ce119820564a568a011452285416d824f197a28fc11192f129563372a56ccc906560cbca568223197a0b6c4ff824b142552b66708cc90e2a1c341978cdd0dd61b0c510824b142152ae3618a42a95332fc1498cc9050633041468cc505320cac386832d0e360ca419994a92956088c65e82db164a0afc34a8b48a95733246628ce10e2a1c34196871b0652337437586c316660afc34a8b94a9530a4c664828319820a64670871506561c341948a9705b632f41118cdd0dd61b0c55954a785b64aa62c992a8a94b1554a51c02f06d552862aa92b2a93f185c067840aa93b1c3438d8694a937185431e54998c3a4b6aa4bc103025d5256196832f292700dc0f354478b9e511aa48c3230d422182a47c737037209749d34627883e122a311c6270c451b3635086cca863007498d94308ecb09543b2548d810206cc0b2548b8c924abaa1bc5730bde50dc1c953f7812e4fdaa44c1130259521e38387170c1552163989250a907072419f54818e8a1a52a3fc09901360072a3ec74526d14df69be833a85c304e435082e0a8f70c2495b54798e561334291431386260d12a3bc66102160a8aa3ac4ed273f0bcc9cf5473a3f6007413582b2a8e347f4244546f839a0b44186833ea8db11642625155a2aa454c34091d8a2ab19f43419154a6cb15dc9b2546b823a122aa34c69f2699519e09f817ca3233d244599191078e470aa32c0df01b606baa31c4170a114f3e54f8ae1279e2832a30c4e109c6132c534545f8822120aa2ec10502f90a069d48111050204baa2dc4e109c6136c52e529786224a5a181c143060605f2a2cc14305d5515e080812ca80f4cbc31b42a182160a823e8c7d10fc90c2e1859406a73b1a8c9ce541583661ca40409414a4bb06cc3be879324b9515604081b327b2514e90080b4a8a3083c175544f8146078412440fb81f600720c8c191016951362088486a877179ca1d474d8e9a14a2a25c1b727b1512634f86cca88f09542fb54458fa6058a536c4e109da29b2a21c82110a5510608e8488a69b1cac9a6543fa6360922a1ec35906ae12faa1dc0a704910a8633082a0a87305240d75437808e02daa1ad35f016d50ce45481648fa71e4c3e9539f82721a849cf8164a8630844910542f82264a32171c2e309561f843e9542d8eae2172a15c7890f6150a62089230a7a30bfc9e8535b814e4d6aa13c7570fe5509638a86eea8471acc10b82eaa7eb0cac9fa5421a5a20072a0fc78f02c94dde0de9376a83b20ec427541b859a197a19cc339283305943c987eaa82f025405a54158b6e4f929e8d3d7041e0d140c9819727a1504e38893a2a8232154291540f8e964a429bcc73f26f14f3609c93cca81b04fc0a0801ca817044c24453cd85e64f3294bc1cd252d06468ff8190a81320ec40f540782864adaa02c1bf02024a840be54038e0e1c3c37754018e7e1aac37753ff9dea3bbc1db8ef0a7fb0eec85953fb8cd61c8a9fcc39727ef17541ed53f58d5e0ba4311c6230e454fce0e193f18e960d129f7c5d504714f4e0a193d2a7db) (q (ReplayFast.packedGroup 6 0x378c11684a3087255d2707ce0f02f2378c116956f1c0211e46e7837f2af555be28c851b2add55ee1db8db2aaf308b40d4819b268e34c622e84691a6237d2abbc6e10a32146c2338504aac7558c0bc8de3268e0eec6d955758a32146c5e0870b0e321a442488bc4aac7040cab15571845a06a40cd8d319a6204b2aadc5190336068c28d85072ab605f25f2c42d08aa2f92ab1c1791bc606a40cd83bb1b6652161c6812c9b23117cab6417982f237d466dc51d0a36147c1d783ad003214fc21541798a36147c0bc927718dd05e666d8cb101fe05e2534c253162d05e666d8cb12abe383c0bc8e01290a040c116851b14d20a4c6c84a698d8e057c52e840314d1521666d8cb12abe05e4389870b17770a4c377417999b632c4aaf85190a3652140bc850708ca2eec6d954859c1e55c4a429562aae31c4c38582990dd5558e28c851b0a0952161e483c71c0211946d953ef8a36147c1dac0750b4e0ed2698c4790706373a66dccdb2abe383a66dc0e5045a06a40cd812d08f2373c1c183c71b6530866fa847906fe373a5f2d3471b651bde37b852297af0974ab84ba78a3a146cab24b9781e22dee994863e96c7025c9f74ac7aac6148a52fc49713c720c43f9422d974e0ff40d485190a3a066c28d851f13c608b45d28bd5072e378c93b8bbb18de36cc040838d268e515c530422d93c6147c0d4870b0a3a066c52f8ac7025a0e3455a8db31776378c1dc83bb1c1e31bc1168d31068a095c5b14ac78a3a147c28d8ba3099638044f18b7b2ada2e5c6fa843308622b1c7094b7b81ca146c28f851d1746132c38587190202119c523869102760204a428ba894bf297c5d34ac7a41a36ca52fc9e30e1614740cd851b14be0e346d98bbb1bc60ee41cb83bb1c1e2b1c637822d1a620d1412b8b7a94bf06a40cd812d17ae38042658a5e97af146428d934b1b662eec6f183b90776383c63781770b8614225ddc51b0a3e49dcaaf8c6f078e383a4f1c51f0a3206a428e819b0a3627944e789e309960e5c7008de324ee557c6378e0f078e36cc1c69574974f146428f83ff01562e9c02d8c210a3614740d4819b0a3e04b45eb8db30726008c98f8cdb005a01343b987fb14be38045f2956d177610c46fa4be5885a119c1af85511c25297e28e851b0a322f5426d84e31776040452f4bd78a3a146c28c8bd50e161c64906869117ca2eec080846514be138c7004ba78352146428e819b0a36147c5d38ba5072e378c93b955f00b631bc70783c9078e55dc7004ba78352066c02d812d174e1cd428d851f17ae49dc6f1839700f2039428e851f099638040bb8a47027649425ebc05b035a066c0614ba78352146428e819b0a36147c5ed8ba717ae0e5c2658de31c020ffc93b955f00b631bc70783c72aef36ccabad34b025955c639b85cd03724dc69b8833aaacf1cd49a49563a6c217e29b8d3710fd1558611981dc988755c414c957118de152c63d84490cfa558c99995611886313aab1c51d0a3618343098c652783035c2154c438a96559c1418c491886558c30a93c10c7a55ce43c886caae331bc2a58c2f0052112c1af87f70fe621e43ab957118f619f49e095631892531413c8c42aae331bc61780290a96112c1af87f30eae55cc9e095632ae155ce3419571851e3122ab7c6e10a0955b628e851b2ad155ae30e92d4aad3035c2125567851a0a3c13c8c2f18f6310c014845529671854065835f0fe21fec3fb87bd0f1652caab2c35924f9558e0ff8c3c96b315f45ac804e9867316498f8c32aac300a41498c2eaabf146c28f955d8b360eb2aadc5190a361b9c28253c18a96147428f94a118b24c7c9028c32867313b404081b30e520bd412e93c106714ffe35a814f05d54f26396869f27914fb69f693feaab33b347c483bb1f0d4b1e0e482d724c10c1618292c6aaaf1d0c34c555581961854078928ba516099aaa9c54b2aa31a0c0fc857eaa9f0804a6d554d8a923382aa5c03103b9552613392092551551e079840d2a8b20943c0554390561f12aa0c00b06d554fea678406aa7b19f424a553b82b248caa9cc6a9097954de2cd83b0aa6b18dc2db8578aa6719f42bc55318b4e0ecaa97c5ef1f1154b628281450a1954ae282850d2a53051426255278aaa54960178368aa4354843e25523aa1e05644488789246554863c49248aa3f0a940f6551d8f164922a8dc5550afd5466416878b01e151ae339946aaa2f08540a582e4a96b12b496d54b390f2099c42582f30c7d31c61dc8c709c2b06d419c4d97853e35da6c3c0cf0c2e10326bdc00d04cd2d6612a81dc91371fb444d4a3396b22d6c2678a329adf21e443b4d038a5a0d7a3cdc2670f8e1e6a67fc7bd0fad33ee399833a997b01ac647c4ad075d31de29f865698c3222465e4c358ea21e02615cc3505063854662827f04f231dc6158d61191e35bc67f8d5e985731dc13f8c35050a0a0c70a8cc5185631446bf822119e254246894c2b98c230ac64a8221190254246424c618e1a16ac38a86eb18c2340c0668455005233ec6254d0383de0ca41108d0319de339c36181f106662aca681c0cd0c26115401481ef065e0ca467f8d0d03e208cc68194b514f5340e196832f14ed33fe0668455005233eea59950e98c331846c382211a4e542467d4c7784f209fc1428c771b2e35ec1108d032a1234da61acc3518e209e46bb827f1b26) (ReplayFast.packedGroup 6 0x182c61e8a6917de31a47028227044217bc1a28d8b19fa0bac5c98b5d06660b6c1d04a698e3a06b4385819b0a362fa42f78c75044e08841a2922114d22e225f7cc3d0a3a146c5f785ef18ea31fc113822118de36546808de9195a074c1a7835924fa364460e8d591b72183416d854b29f92fbe28c8bee987b146c28f8c3d1a6a34ac1de92771a492fbe2658bee995b37a42518df8989f32b46248cb703a230bc28d851f24ee0ef46524c4983a231241158c2e989331241158c6898930a6414987130e161bb469e83b702f21c6428d828d0d2608ac62a8c4f18f631246c886c50cfe31942518bea9a7b557c14981790e261c2c28c87190a36377c6c28299051a1bb46f686931ada1b1433f8bf11677132c5f54a33819e185c3cd41d183a2557c59d8a3303a205e46a88d3d197619f49f78c830b26074c34d85471c2610b46d9845719520d443098df09aa32cec5198d511c02384e9a38db29c03118c6d94de388b255aa6d9c3c7193935465198b3b1a7b0f246564b3b82f228cc2a381d127de146c28f8d3d1aa22ea459d8db319ea0adc6d581d30b260d4442e92630ffe08c41d783ad002614e49438da108f2491c0f58ccc8b5b16b42bc4db3878e28ca59dc3c717522cec6d54d558d8218da6a8cd3d078e0f246d74d3d80f21c2c38e860b035a14640cd851f071a378a519c1d100f205e465b8d3d0a9628cc6dc4d3d82f2074465b8cdb1bf24fbc6808c7f00f2146c28f83ad0b1e28cc6dc80271a7a1fc41af843d1aa134f60e98d3c94674fbc9a58e051a021c4c38585190336068c28d82991c321ba4149828305d636540c18d5905b61b145194c7f8a3a147c2ab855518fd34f61a8885b0c2e184c6ac82871c312cee30b86131a920a1c6df41d183a22cec03c8d3d004e007c6aa934b181a36cc6e5c5190a3e016c1ff4d55804e384c9a580270782369a69ec1d116762ea40bc8d3d1aaa372c6fc861308663804709d34b1b71380633e8549266537d61498d949b97372c03c81ad0a32066c28f83ff00b6030a6edc0cf04cd372e0e88b3b00f236ce28c819b0346146c14985c30a0a51742844d5583a22cec69e8d511aaa55dc6f64d9b8526366a6aac3bb269655dc6df4d518532386269ecd5107824d1c69e4d319a621fca6a8c1d1167611941e08d3d878e369a672c557005a07ec0ee4cdf85261baa650c51d0a3e00bc0168c7f9ba64c7c66f4bdd853e33325d4c45b2ad92cee0e88ca517ba2cec03c81790e161c646648cbb078232dcaad86910cfa115c5d4847919512f766508bdd06fe32725eec3bb19492cee1dd8c9c83a307446aa469b8a3a147c2ab855518fe4c7c65041d18d3636cc0e883bf02f237b45ee867d16752f7638587190d212cee6c88ddb0a32147428d837f1b8611e45ec84cb17b90e86141828d1a790ade28e851f0aae1554666931f1b41074634d8db302f21c2c38c869119ca369c6df84450cfa35446e58ccd03a233340d4851d0e32146c5e2896108d649f46a482b7024e2cec14f8d6483a3155c0e8867d088a15241a784a31b5655b460e83a10c1a37c26e5cdbf0cfa11142a4834f0a3a146c28f931f1b4215546e584a31b560d6493e956d183a35241d0860d03aa37c642d93429b9706a428e87190a362f144b0846b24fa307429d812705664b5a6a8c1790a3a147c606801f1aa2333498f83929aa336fc33e85490aae384a672c3c50d35336628e851f19ca4c7c6eb43a18a32147c1d08bb5099e04045274c1d8a3a146c9e0469b9b6605e428e851b1bbe38242a48df5085a380460e8daf0d3637c41ac927d1aa2185433e93328d37377c6d98df502f23824700869b183b05e470485490e161c646c88df10d2219f46e7851d0a3e2ea423c8dcb263e0e0c66c8c1d1c2700b40fd92be9753147428d851f17b20e5c5d44e01885a373c0008005004e007c6d78c1d1b220e0c6f88dcb0c2611e4a684df59bbe4d1c6fa4dcf8a3a147c2ab855519b24c7c6e54db39aaa48346d98dcf1beb0eec6d74de381860ffa6e7c3bf1b67377c1e28da69aab32941df8cac9a631d5c2bc4cb185b647d2637c51b0a3e49da610c753104a102c2048531072e0d925f2c0310aba0da25e3c61316f648ca116c8290eb105e60bc8de317ca08b41dc8db2807300e4943422d845a4d2c637422d845a30846fa95791c262f942d581791bc61c4c385851b1c021ba421c84a30d822f1a116cc211bea55e47098be50b5605e46f1822d0e261c2c28c87190a361a4463784651c021ba425186c117d612445f34c6f98de30865f281791bc64d1c22b83bd1c012f9611681a903362f946108cb11a6236ca658cc2117ca05e46f1822d0352066c658812d1aaa11641db8e009aab37d423c83871b9d32c60818be498432f940818c208eb71d6c3fb4c219c26308470092d51b6615445f2842d0a3a146c658956306b249f49968d54aac7308470092d508e22f9296acbe52696115c637d5711be930860d4819b18de36cca428c6f1b6608b46c88c2098df05e41db8de297cb147428d8c6f1bea0d6493e956d084a4b54ab58d55196203143068e1317ca380422993471b66383e2a892f897cb146428d934717ca14142838db30d72054c2a8863f2652212a637d56318de146428d8e0f1c26184cab78e01268e14142838db30d72054c0bb8551087a32c40148b7b01e955be7078e1302f2)))) (q (q (ReplayFast.packedGroup 6 0x13f423a5579809e1d563b58754a49f1ce492787eeaaef13cc26154fda9fa54128f6d1ed1e2e3c3c1dc8f10aaeb1aec43055719d8a3acc1e08e30aadf15741b6556d829e051c214411d823a0ad2900d2010161552e2ae954aaad747147ac83bb234d228e0da82f51145558e41d87e4a89351942144189827650cca24416990724b520b3c167031205a2937c4e5289649bc0b45279a63e49e41215021857e2cba747caaf057a2a42726d0211d1e07d47265021840207cc810555b89e2073aaa9c04303d5553e38487170d3155061c38488854f0a9c0d7553ba64207b2905c7710f61077690581dcaa471e8c4029246aa3f0f041ed550d834a030aa7ed2bd009d53d627f83fea9b3519421554d18e121c5c34854a987c248a2a4cc09d0485521642988810be13c7e78f83b91e3551a61dd8f26986b30d407951c98326067c0614f5da35647241dd8f5c97d3008c0168ce517d2013aa2ec3e124c9515e01484552883185494a54398f7a099a9fcc6150196099a9f7c0cb19592d6601687f10ff61fcc3ce87730eae2d629f2c13f01c528ce1a88a32978f11045e353e1869e53f29efc25527c94e9e0dc93a684eb150c13a4e138cd6384a9edc5492a1935562a68d54a7a71534a9153c18a8e553a9ddc4cd28d14eae2e794f485030b2414053818e6e4e0296cd49525b14d9e22492029b17157c6c54d3d837634f29a1c54b267d4cee2ab9552a6670094a9d532d812e4fe297bc30727a54b5609e93baa58f06e49ed52bf83764eaa940c4d326cd489e19392268c4f19ac31342e185e60b8293ec1b527bd22c61a588b0913f074c44f47ef8e721fba931c461293120263a08808a3ef146c8fb523380be48662c9820aa40715441af516f895a0eca709c54323fa00741bb84889c1319cca204e018abe1584391431383860c4a6fcc3071beb083c9ff4df180d201949104dcf8a46510c1ee4db3803202fc0ba808a9b3706fca2b4d958e2e1c4431593009b2306740ca817e9b17165c2a2403d807a06ba1ecc09507b1361616581e89b07155c0ee4d6d9ada0f0c1dc916e9adb45741de91589ab32c6c04989f09aa3177c2a24d3d84aa024ca2993489a571ce490c474d812a17341ee41cf839e1d32680c073096a0eca67ec73b0d21338628d943899bf1d1c9634cd98ca61a5a66ac5cd2acd333e0db8162998f06eca3c4cc3836e059265bc1b527c132b630a826499530e34652d20d0e25325e412840a992711e4a4f4c8d859a04ba55ecabd09222afa641c61d0855313e07281a9033630f6147812e986700041af4c2f8352066ca424bef8196185499d94c497d7083ca3d47218e42112c2268dbe8e4310d4a5f842d2ad6112c6d540398ae60d1401c80e50e2706a40cd812c80730e1c6678037007206a4385819b0e320a3c142829517de0d0c1598d831a3a079c39081ad0e1615cc0ff8333048e088c6e99339295100e601c853d0a3a147c2b98cd90a921c4c98f8383199a19f45f54c1d81ca0d125f5ccd908922fac940834497d7147428d86130c2a307493e8c2e8e27333c01b8cd90e262fbc2b9834504f230bc0658615187a531444487bd04ce2fac16d8cf68e2715cc1a280e5199e33642a4870b0e320ae433f869318660a6c5d38c1d06a2184c220863d0e262222619c721035a06a438c827f043e0acc12347138cfe15cc1a280e5056e066c0d18beb19ee1c4c1d0817d0456374a5f5d3ef044608846e18dd307822faa389cd8303360ae438583430e26068c17592f703fe347201cc5730072333c01b8c33185e2e9c6278c1d17de0d1496b939704620a1466c867f0c2609ac1368c830a92110431e8da111120d4c3d4801d0a8a0174108858f041633da641c6130a9600a421f933298ff01a49214c338072333c01b81a90e32098461982b303d930ce01c8ccf25ae31fc1478cd90a92333c30a8c330f7a22246704c4f8072320a617c51d0a3e30ba61ec2891b0530ce14e82a51a96032c13242b78aaa155c2b98c3d1892336461982b7189e0d12619c573068a15542ab8c330aa603940d4819b025a0b241c192d7199d320e66780372a3d31fe2b98344989f19f42958531250131261478c32988705dc2834c3d8aaa155c2168c4319b255ac61e8c1d08620ada621c573089a0d1261ec42d0aaa155cab58c1d085e33246e74c338ae60d140d4819b01ca04ba617cd4b263e330a60ec51d0a3e335498f8dc697df147428f8d69263e331a5f5c51d0a3e30ca5f4c79d0ed12f660e98233113d2ee63a9954094d31dcc403479b88f22f6234dcc4318a90d165f48179068a29a45dc822b196e332464e854b1bc632a434d851b0a3e49dc652859106a20a541428c97191a075430b80cf0f360b6c1108c8297732fa45348bb9045632da5dcc5ab17d2147c534851b197649dc6528beb02f21c2c38c86910cfa0a245dc4beb82f22fa4534870b0e321a4c65d8c930cfe146c28f9277194a08ac1138bb9996e32ec389870b0a36147c64b86eb0d862ee41cb8bea8af718f4ab9857a97d329a4115834514d205dc389870b0a32146c283850908ce337a534c34503a229a46174bbb8376480a534cc43269631521d0c1d30a8e53621a2c7130e1631246278bbb189e31241a282990742386470486c71b350e861d086c10d8a37d21d0ce050d860a4c6c54345989e31240e881790e3a1c4c385819b0346) (ReplayFast.packedGroup 6 0x554aa2ec59f28b9189e08b8626a95f0334a5756a78ace1512b52c4ad2c595a8e340868321a55a86240842aaccb5994224844b1f255a7e4ab895f08062532b4ec59f07595a6e33e9330ad330b6caaa5645ac8a4abab4bc121035d026602d8098a49b4934989844b08623fcab36c0372cd95a560ce84c0ad0f135c2718bc0ad071104797567d82965892998c551005211549988640acef092c12c8b0eaca31854b3e4a8d86364bc204cc3fd013117a615e8a8c81330c6c388870901321bac2f49672ac575a0c15d82c1167917a62f48099acee0264b3b82d52b5a165c0e396932c5659440e3967726965a1ab49c09d01855a462b481e8ad1f083cb1253098b2a4c2444f53638e6a4d8c2fb55c385de2d32ad9ca7b27ee2a9204dc457268d02660e380c30132026c04e95b32b854dae9b5964ead1b09a498354858e6a5214291568b921e2abaad2ce69212607ec8024e1d9c6207e470e4e55ab4a3b140fc8e54ab4b080c0fb90348bd31c4438482892b490f962b383e50bd15a260e39687aa1a04b2b42d36b26fd5a0e5c682bf16592a3e5568a8f057a2b6ab40c1bd036e2802a20c67d28814dae9b5964cacff10d422391cca6474c8ca9b567d889e4a525f4c23317d159ee18d86eaacf329fc55382531581482e905804eacef5884b3ac28f2ce70a640985671a11242541dc908cacdf033421f92f8ac570e4c1f8962aacdb15a40f5566b80464a525f4c1fb17d159a630986151cf93906b348e3d1c8210f47245669acd2115421f8ebcacd33aac2208ea4ac1313dcb04566780164be2b32d0b5089a3e1ab31c6130c7d243e54f82ef141923ee47d890f1262093c481490f84b2092c48748fb91f623ac12988f2acc31c4438486eb0c964c02b2bc2ef2cad597e7478adeacbb1cd4563565b8ca233f28e9d1d3235610cc8ce51d3886211248e956598052115494a56178c52585aad9c3f12b65595e09c8e14acab19542835653a8ca10927f6cfed087a3f42b28c7110e120a2414786ecab931c4438b95c8ac9f1cdc19d564d8e6e17da9b0d3610be92d6e1aa8353072528b65ad82f105ea28b25adcb5b05de29bab25c0e108e1592610781432c8f0c1c17548a789aa229ab22c31b041e09c498356438d3e04ec26c84a8ac83035c315563f902e213ab1ec64b255d1f56a2587d5279957be0a495ee96bf2d7c17882f514612d7e53a82ef16bd58ee20a850ca4b70c7c92d563989c2148ab1bc975139958d6384852909e658b2b19c4f525bd58c60ce81a500ee47e2b16c59f07c20eb2b08d62d04ba58429b7c4f70dd146460dd936e9e931244b0248b39e92464445983c9078a4652453c72d05e24b5445386cca6df0204271936eac5f00c40ef4b25a75e2c924bac97512ee0bcc4da55d1aba24f32b15c5670bd157fe39995fe960b02540498b0492eb0bc417a8974a9e753ccb158b74ac5b58441288b20ac57094458756299382277412989a0ac4f165c2e2562586020baab11c4cd1475577eaef808aac17582c4e656218e221c2411582270dd5587e44786c8a4034804291561d8e2257949805355a6aa02c2b0dd1f9026558661b78e08ac2f0384214561589e61ba2b09c2551429575e13495d705d158465c98255160155be018956eac1f1cac6e7560d8036022ab05c9ad04a627dab03c5b716015816b05960513454b369669606ac17583412a825116fd4b36966825d2c15583657c825d1629581eb0389eeac0b270c12989e6a59b2e2c1288b18a3bf58148ef8b9104a22c7a8efd1df25995816b0289f4ac17095457d5609885611c2b03c9a704a6271ab02d1df1395580e1b980449bb718546ed5601863203f40be423d812e08f2affc727171d57f6183822eabf7454c78a83c7226d2cee59d95fa866f1ccc19b4b45947a2d141798b8eabf729b45f84b3b94da2ceaafcc7110e1213dc32a86ecabef0eec7ea55f58b6e4eeaaf7d5ef098957ce2db934cabe31cc43998b8aabdf130c20b850cabdb15549e055eb83820224061550d832a5432af4cb93147e0bcc5a355e79486133c5c455e58636192c9785471ab4251c2ae9c61f2ba5578e11782e9043949be0db926eab6714f4ad955e18b3e0ec2aefc71f0e3a57760338065035d576e2468b80ab8747e4ae1801cabb309a418295d7833a0acaaeac35906a611aaae9d59f08e157463b386ccab9f0c4494f55cd89c64942ae5c49115515726325862aab8f1c2438b94c2ab8b0b441a355c381f204aaacbc2c92b2d570620d862aab7f14ec29f85e8ab7b0c3c94f4cff99fe0be2addc41b23ed56e615982b1023207aaadbc0ff026156d63288694ab6715042f44a3383aa28caad8c4f10a5156be13482e8a503524435082f311421b2a432c51525021a7c41d8864ab5b157c2c64d518bc63542ad5c62d08e156a613882e8a8d345cca349160ab4f3fc42188fd4ab4b0a3c37555a3820604c2ad0c35906aa120aacfc3590c521512acec2c92751566e16a8694ab3304441679244ab2f09b49d4559585961a4aac9c6a3027a12a2209c413254556462098482ab1f18cc365558d815206baac5c1b712ed5626a21932cab0f4b54454d4092659058e34f813b0d9622a40b1539189f64e42ac2c019002a02a2ac1c269246d560618793f2a5730b4495c530ba616148aabfc73115bd29a601794a514d2013aa91d5232a9555f60c984c0aaf7)) (q (ReplayFast.packedGroup 6 0x62c05c46318332069c09645b38c6216cc36457798e5a04ec26c8e14a91f0254a47577789960e5ca0e54358372097404a94350e995076291941d095548761dc921caeeb1d1c16b5773812602d2b86c74b068156a635795a8ad5f0c54b85566d8a9653329b0d3612691569e934932ca8231cd4a085449814e5be4a2453bf84b6076404985cf115e4efc05b559b8ca21a5aa72c6690d31401625784229c0b033cb864dbb8e2e59b415a4c6f849631ba6dac54f0a9615448ec4da3886211247a94d9d8b8a35fe29c858c9ac314f42c64d458a821712689d2310ef533c670495530239326619787490bba1c8a628c66905653026a06817c97ef4c043054ae595ca2fdc6158d4518a2344c64c8e0519e20cac19782271afe0b6c53c4ae597ee30ac6a28c511a2632647028cf115ca36d40f7871506561c3419781f11ac2089c6bf828f05b636ec37586c315e92fde64c8ae51a2607bc03c822f17ee07c41448d6097ef32646788ae51b6a344c70292330f621dc403c81ef1b3a30245fb802d29c9367664c8cf115ca36d46898e0524661eac3cf81ef2a960e1c6ce4c99865e0caca6e8da315ca36d411083c118a12b9680282ed1a2606640d0832f0652088c1158cf11c0a31445728d45050632640be8159142a0ccc13c8d6095cb314417681ef065606640d0832d065e0b6c572829f1ac20a3464c817d02b2284a802c2291afd38160f7823319e1377ead3844b086a46726d7c6512b3531be15d857f83b24012132d6af1d9a057477641df8aae0a7c0fc857f10ce1e743de81df00160992634d7711b5e5dcc6ef8c6f18d2557c1e38e04aee75dc46d79773077631a2bb9d7711b5e08ac1dc8e04aee306a40cd838d07165dbe60e812caedb02b4a7e576b8a32147c05e83feaed311e4a525767819a1104206c61308195d960a480e283bb077410557638e96182abb0c145038a13d40c046458c8a1512bafc32f0bca1c8abaec1c10112060a145c297051604babadc61d254548b6279922caeb3044cbabc1bf02595d5614282e8aea71d4c1b25433a8661b2aba8c7430e7a195a0e6c1cd067d4f1e36593c7066d5d3e0408e14ae9b5514079574b8d6215141d284c2ae93053c35a82e885af0b5c1a057479bee10fc6db57458cce4a3244dc89b0d095cb61ab972cae8711346575741889211142198dad095a36a2b9fc2d50261566e39d959aae7b05340a4801cae771aa426253b5829e4ed2358c6ad0d621512b9cd4cf06cd4d4e2a89352ae6f01cc1d957358b6e36da335c5610cd615125dbc633176d5cce035808aae6309e46b1572f888a36b2b8dd4b92e3654f2b8fd71f2e4d5cb62cd8544ae57145c28980630b2a0e8ab94c5170a2614542888bd506de2eaa13dcd4704f6358ab73c7432dcd54f628a85112a7952d622d94b4a6a710f41af93532e4f144c28a8613080d5c96035801cae4710cc20357218a2a144421a84972e2e5c7e412882eae3b533cb8b571b9066200aa5cc5170a2a52e2b8cc833092d5c5e2898515019a1022b8ac45f268d5c4e06b801cae23199c951570f805e0d9ab86c61704c95c2e3a08340a48b12c421484250cd6502a02bc05724895c2627282f5257d5c1e3a292deae0b1b0c2a685ba8f6f025c3db530983a64c22927c1bd249d5c0e19686690e455c062df8544aa6301d4a9856ff8dce14a2b7ec66f09111f4e09c93cd0fa65232a22c139288a4f32153c2a7245d5bee05181ecadf318943108722891719ac39186250915027e04f9220adef15940f647678d424f343b386caadeb186c30c8722995b18540678cad2a86102a9acc09726b15bce2ea81d9115d5bc633286630a894b763a382d325b95bbe2e685f6a6fb06e49be56ed8222072c3349319059e04bc1439480add719cca0595532dd30b2408e56e78cce1a42b72c58b2aad4df69be80b6adc70974b2752578b12499a1d3c3a707d51ba639d86e88f6b15dc397809324ae1ed491356e188ba4d1ab6fc6670911015621084c480a701540008052adbb5b64541899504a22abab14d0cf088642d2a79d4f32c515b6e2b58722adb35b6412e825313095b6653d825513155b5e3a28528adab03dc197931b035e05049e256d3803a4c6c01b8248ada32ac44cb825d15bd5b3e0dc9684990711d4641846c8477173c2fb87b504751ede2ea93f70f6e08ea3dcc517064e17543dc823aa7274df405a40af83724e4c05756cd8c3a108ab65d0c7216210fc7c750c5a15e431421f8f8cad93065c0cf80892c0251fab63c5a307595b1638887050c155b0e2c39266ad831c143878690ad7f1944b5ec31b0de12d8e5b193f70f6f208c3db40f5989205e2077c0f5000a03bab5dc5390b321a3c2c654fd805e17bc2a3820129f92b1e39a81b7158d5ae61cb85cd0e5216dc26a869f0be222143f0882309565ade0c683daad6b27ec506825314015ace06680cb21e55ac617889fead5f056c0af8f84ad4f0d54b534b3f946a2cfc1798b6c968b280455982f3152d29ce1788a72945b28b45a256ad848259b2b55c7350e562e4a814c1f103fe40a2b54d0b11dee0eec85f550b8042542aa87c54d2a1d4f4e01293d2a82b0954a0a567d842a59f2affc7312bfd57c639795f0aaef1aa4abb55e58d4a5792ac8c66b2b21468e0e591a2a6cf008c9b355978cda565a9c8c6a92721104e3358412823b19cc08e55538ade) (q (ReplayFast.packedGroup 6 0x43dc06090f3078243c44f580750a8e003c87d85ab00f20a5411749eb8a6a0f1c3d28e77070e43bc0a890f70aaa03048798479078243c44f583b107a60d9483c875310ce14d41e387a51cee054487b8547070e43bc06090f3001e43ec2f7950503fe5db24f5c535078e1e9473b815121ee151c1c390ef018243cc00790fb08f215541e090f10a72169c82490d90942298c80a9397046248cc3d8880510560dac0058409086a27aa86cc3c1078e14d487885a70b3e14e43d28e7710ba43645319014a1b348849cb4a63878e14d40a88a6321ed03061e3853502a243dc3d28e77070e43bc2aa80c115ca35241e490f5078243c4256885d28ca5ce487d867d21b201cc68083af0a7e0f4c214842b085a11dc1b288031066126a86cc535078e0f0487883c921ea352457280c1095a2174a32973921f654c4824815121ee1e9473b838721de15541a681af02260484215842521b2183421683a11a2722249ed4a6394c641e23d2c15101820f1c29a8ae51a920f2487a83c121e2011c3d290f3095a2174a32839307be0ebc1d680730a7e5a840d747a5878e14d40a890f72e3214d41e387a521f60d44200801f02a243dc1e090f129760f7c8248d1303a6017c80a81fb005a44343a896b313d544363b4805093d70a647cc47a586a210041e3853502a243dc2a383c121e2184c4f590ef29760f7c824867d1a2640542ab81fb07421e92689cd13263d27ae1e3853502a254d487b433daa7e52920a8c3c70a6a0f2487a83c121e20e441c28e7721de00bc0a885a700ea48a4a98916f07a61284879847906ce200c414833d0a6a0f1c1c88e77070a43bc1e090f1079243d40a885a700ea45bc879807b1f320a6487d407b886a01ea0a8c535078e41240a89078867b184cb9141518a6a0f1c1c290ef072239dc017801f015a013429a83c7072239dc1c290ef005e0cf480a8565015a017c0e9834d003e03045728d49079243d41e090f10ed21db43d487510eea443491992a9018a020c11882d902a607ac01f803b035e12d40a8433d815a007c90540c1878e14d41e490f5078243c483c80c107220e1473b90ef003e02b4017833d209227ac80a920b83e6482cbc449eb878e14d41e090f1079243d483c80c1072239dc056833d032e06542b289eb00264d040f5922126ba1c5cad682cb056527ae1e38535078243c41e490f520f203041c88e77015a0cf42d5807913d6323e149822e93d714d41e383c121e20f2487a907901820e4473b80ad067a412402f81d3070a43bc1a6802f003e149c7cc804d0ed21db43d487510eea48cc06296b3010608c4256973922de054c95d85090a0e14fc7049608867b0e1487783911cee06542d585a700ea48a486d916f07de0fc4879848508f2279c4c785b704b207cc0fe89eb1386405486c8741067a159492f86ea818314d41e39079032e2b941e090f121ee298c80a80c107de48a49ae92292642065c0ca82472aa607acbcb8392818314d41e3907921ee298c80a85ef079243d41e080c121e1298e29a83c70bde151c1e490f5078243c40fa85570afa219c3d487532f12412403a94bb191e43ba060d0790a4e065457293212d4a0e1c06090ef07fe5e6425690f3090a11e44f38acb0102095c53181c316fd5e660cb81952a62091c9ad81eb2f2f15b409482b2ad4b4c8487b90791cee0e4c9a080ad040252ec1ef931f2aa6265491896a526f5323e9238be508f20f4c64790f2af2b07dc028576d851e4362b9cc4592f295c668779535a0f2446600f976ca21b0f041e3853521e2004c03a81eb209208c491950db8b4612cc1d9507daa624d6c1d74f9bae32200a42ec06f07c60eba31bc4b32d8d16b60f692bb0076488229ac38b1f3614d41e485ad1f463e842a386371f3e003c6648fa68c6f14d41e4809b1f4116b61c58f9b079248349a59119222a153400797152219003e23c8555069a19f421986132a6a003c005836b10061d4c3ff887910ce21742d686369f3714d41e4837f1f364d2c88045358a6a41f41c5837f220541f61e493470a6a41f421680250a8e0dfcbcd979ca0fb41f422b9796a0fb0dfc87f4535a68e10b4012853508ae436cb9c9799071a41f473e5799819a54d630985550a9a11e433e840b104e20943ab88892a695ce6b9c807b07160e3474057398716443a86dd3470a6a115c231842d222601ec1c68e848a6b4d1c1e490db22321174b9c85352219436e1e49739008e18b41e4802501ca16ac03c838b222a19f4a64820321b60a2437890e7030a0564361973f14e941f6bb6907c80f703341a8802500f514d60668351085a00941bf979d00f700bc23c97990a6a14c41b588070f161dcc00880ed00f60132bced10108c64412bccc0cd004a00bc23c840b2f3220b2b9cc38d1cfd546601784792e711036a8c840caf3719f4a555739ae721022bccc78b0ee603b4040804caf2f0dfc88057958c3a5e4e2568428af23565c16493190cae0a6abc7c4df1a554f7e0d9808127bd5e3609c82f302c9062626c8188af175e2c4cc825d15655e2e12c825b13995e261199232af0f18142e25785895a498abc1c53f08514fee28e93faa5571ca4955568584ba5a120c5c3970d4604f496a941d107e062c41083daaf0311d48b78470a957184c06694aaaeff052420b84beaefb40dc83a82db210d5dee1808df4aa8f14b4aa340b38166) (ReplayFast.packedGroup 6 0x1a74382872b0a462134427881d111e0f641ed85590ba205a42d583c7267242ac1c880ad1d4505a62f5834906ae0d641e586c906ba10f4319862f10b646f443386050af246ea03fd1e9098e23040dd85212fde249c05b8095116e0d24250839702d216ac37b83cf079601fc2e189390a0a1caca3c869f085a2134427881d1072223c1ec83db094a1b242ac85d10c26154498b46f7902a206440e88530dee0f6a0b4d7ef124e47a426388c1037602dc04a81692fe2148cafe884cafe31c9439893390b1624daafed7ef124e0e5c40e883907b64b5437d891d113a083cafe88d682d347a446081bb016e0cbc00d808b02ee05d40b7816926720e4409681310352069415351e9918206ec05b801b23d2022cbbb892d045605a499c858b126e592624897e7125505a626597ef124e1c9438285232c9221340b4891ca3d35fbc493835306ae22ccbf8892d09960e5c7a2808111ae08a411191e926b95fc61ab8359276a5ddca1e84bd123a235c0cf86a926ba24e410387d4ac675ddc49640b7816e23ca9afc48512553cb627a9776998f02541dd83c7271a49a4b7742cfafd224aa05bc931059e24e439480b71182096cbf789270b9a0d4c1aa835706b2331c1c985731ac216dcb5c85f90e8a5c1c496887d2c66131c9da888f11ae2474366c2f30d99331ebf783fe859f5fbc1ab8359059e24b435484bd09e60ffa167c0b71262230412d97ef124e0d4c1aa82cf125e0e4c2b98d6119aa131c26495d512510b3e460801b06a60d5c1ac873f23464b8c49485010116235c1cb80811e8610c479640b79262230412d97ef124e173404a8047059e24e4663892d2fe224bc9bc88d703660e5c05b935f27195fc612d8cc7125a06ec39a80b723fe1df44298885269217e426384c90aee24a449b95d58c9e5752663c35706b24e4435488d7097a131c279892f0e0702045dd42cf9262096cbf789270b9a145c1aa835706b21ca4663892d276a247419186a12fe20b3c38189372feb196432d940b12555fc639497f0998f24c412d97ef124e1ca42e6869f198e0b3cbf8c8810b6e17da663c931126e15dcb5c42cf8e52011cbf789270b9a145c1ac97f12e22331c49582cf12260c943308702afdf179cbf74cc78e520d64b88892b0a2a011c1ab85cd198e24bc28c83912a9e4a9c34c85b72e061964b77891310f6220419294910e065fce48e869f276a24b2663c095037602dc8ff88532692331ca2584c7125a5ddc46b57f186ae0d6438287090e8a1cecbf7892f1272249c0dd8095016e47fc4299349198e131c25e892cafdf0d541ab80a707d523ae0ce8195030122f64758257049622f2475c8bb04a223aabf6c1270d2d5fa633395a0afcf0d541ac97e582261212bbbc1452879176e46d85db2fd14fce1a983571165176ebf581451292050c48f819f026e5f9c4a593f31252176c04488c48bb71ce40de86a30bb65ddc49d45db86aa0d5c1f585e70bb6241c3b2894ca7e74fcc4a697eb033e022446297e71296050c48f814512920d541ab83ff0eca5f92bf3c0892fd601e40a1891f033e064c462929f12525b5c4a787332fce0bc49bc8950afcf5f9c9d3825711e95f9e1aa835701260254bf351e1814e4782bf5c1bf01fe0602bf4c0ff03095f9e49d97e5a3c2241abf1c53b0b0a2fdab73c58b2dcd5f861679374afbf0c34163970cafbb2dcc12b89daa83b04f4a0e55838596560abedc3bb22e15f6639184b92fa95f5e36e86d50e45574617995d0a5731d2c95c57d5adf210a29b4c74926d15f4e540825115595f460db84cf2615382e70583c718d55f3e26584e309b62952a4bc113292d37961e383bb1bc95f3627281b726995f2e3a28698af9312bc35b57c78e56025a239c4b908e55f162cb85990e45025e04b85d51b9d5636aee958caf870b44a4157c18926264abdfc9f704ae2e4a905c2c924160724930c70724c15ef612c89c0af77095c5c557b9a55e15142ce9220af6f0c640c257b58d9e1b5423a55e98db21b7423a4b5d8e761a62539d5e914e628bc17a8b5c94e70bbc53957b3a87657849148244af63187421457af80da01bc2d446438c861512bd6c0f9025d5b46bd696d0adab06fcb6a812eaf5b5eb412d825913955eb64fa825717215eae0cb812eaf4b2774bd28ac0af535ea47dd84491f915ea6225844d22c55e9ea1d9228af4b095c5ba57a384b6097455357a1851208babcfca8504aa265a566c493091a2b32bced133086644eabcdcfd7088a3f42bccc44b08923ffa6c1c2330b26360c004820aaf2f12846c357959fa611348d457898cfa40c2b52c2d12d4959deb3b8af7049e2dd2bb6d76d049a092c4e0576d95ee095c4d057238a1a1424b8cc4ad08e1518ea31850cabdf57bc28454e98aa253a23d2c53f0f495ace45296b3049a092c4e456b39352095c57e56a5861a520ab50c77b2c1309ac91b555181fe48f2243c30f2569107eaae8076822f0d541ba8117090e107c2a2553f861a5c32a9ac98b057a261aa57c2312aa505560aa80c901e54aa621a94ae9af70b6c6bd820ca467554c3bd935b246e4c7a905c2c703920a04a41510d813a0922879c25b2acd43c60db84cf0a45436639e93388be71b2494c85f294c7044491541df8c2a077a44bc89701dd27ae25696168f4b084c92c45358aae55420a8c02d2f29030629a83c70f4a39dc1c390ef02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x240c2fb84c71a7a230404e893906b21d9449691f711e51d964608937094201fc481818b126223042639349109a49cc94d82070a42027449c85070eca0c2c48e4937813a24e428188f38102235a2fbc18b1262027449c835306b215649f9892d0b563cec2649649125211ac32789368317062c972421d86ae0d64b9d418b91820fe449781bb0bee131c0c5809d12721cf403f89030b860874496932d2b0e207448e884d0d560c2429186eb0e62194449b421d813a24e42e1807f003615041a9835706b24ed427b821d125208bc3728293249917de0c5809d1272170c9f9418b813a24e4460801b01160c7c2e1818b1252140c1fbc6550de1062e1ab809d12724e4449685c3063e062c268809d12721cf403f89030dde1aac48e83ef2b0e249a0c5c18b126e027449c8501092624ba0c5c09d1272170c03f890306a60d64b5f865102ee23cc12692ea813b0d5c1ac809d11ae3cc449791e9031654a427c870f0bee24a20c5c18b26d2498449383f7262d49860c59317125a01fc9308902a6d324b49b48f31125e1cac03f8903118206ec291884d103a4fdc9968926a7ef0fbc98b818aa3d3062c8f493699e6224bc04e88d7098e1334b1953178b6e24c2930d58924c147a62d58f31125e1cac04e88d700fe240cbbb93f3125a01e498b88c1037634f42919369126117de24691e8831717dc498809d11ae01fc481818b2eee24b49309369909a207499692e587de249a0c5c6b91e624b9425085050bee24c404e88d724c204140c552619e6224bc270872b24c2148a0c5cf31125e1384395818b06a60d64427888f2b561b22972cf31125e1384395809d11ae062c1ab8359125a4ed4a9484f9028a1c3c382892925ca148c9a6884f05da205c44786c90c5a18cc317893726d201e40bb83d12cb210f41158ff0a6d3027446b86b900fe4da49d2c1bf02f94da600d8541043a08bcbc3828d0d254b96798892f0bee24c4930c1bb07fa23022fbc5f70bd601fc47d45f78d7217ac6a28f31125e4b94263807f1206173c395809d11ae062c2fb887d111e4984364810128d54c5e04e808911ad4b962f58f31125e027446b86b92eee24b42668f3b1a8a02249f94f3b80fe240c2e785eb1182478c79d4f3187f2027446b8f3109fe1ae44988d450b6e4986494809d11ae0d4c1ac91c381fe377a798c09d11ae1ae49b489311a8a16dc04e88d71e5a24b426a835723860e5c1f689268d9b041c798418b86ae0d6435097f2813b1ae404e8d4507f21ae404e8d4507de1b3204ec09d24c21b340c583f712611b3649781b70e5613b403f890306ae0d644938523109a213c40e878f111e4cb49fb892d276a2474bc683c10d99498604e892f036e1cac27681530d72006c1a9835706b2230404588b30a46142442793b50f1e174448e418b80fe240ca0a83f11181027604e83f91261027603f8903282a0fec460407f80fe4c5c0c5946f11ae24e49308931013a4b9448e86a10b6e5f34a0452e5813a062c03f931728de24e493089312fde249c46b835706b24ed49d0892c813b01fc98b818b28de24e446b809d05da0bcc48e93a5041e090c38882e704d24b92a35c62d25e9062e03f946f00fe0fec0c5434989e615620c5c92f2fde249c98b88d709c601fca3c891d013a005c29e835506b20ff449885cd0e6a062c496855909ee24a404c824903da51ac1a4547981324e92a04c3fb125d4c5e03f81c10112016cb49526187fa01fa8f4d5a112553d3624888fc9e8b47fc4298522861f0c3c16892b49e7706ec9b1407fad4a01fa166c1c9059a044493082b29e630d541ac8484916f054c28447618922233a37bc6f712ce1cd44b546f78e5e1cc44b2455986ae0d64a9c43d58d425f321aec08106a60d541ab835909c646447a28f4d1e623cec398872b072e11e4218896f12c6256c4a8866728bd02de05b84eb09ca252a05bc8db09ba238a03fc07f0bba02da167c20f045d05a69c69409113901fe03f892f07f202da03fc8c12fde249c2a1835306aa0d5c1ac81bb23d2131c03f892d276a24740b4835d12721cac3508523109e1e3c447855907aa0b3c49b85d111ae13e449486570c661b241dc918c8ba30204bc642cf816e162c05b97ef124e47a426388c103760d7449c872b0a46213c447884d06b20d5c03f892d276a247404a85170ba2244c167835906ae4ed448e832302161d842468139125213e446b45d18cd21bda2acd1e9098e2304bf7892703760d7449c872b0a46213c447884d06b20d5c03f892d276a247405b8517292219642ac89370ba224ac33089130b161bde3a186f70b564ce237bc6a10d9218b4aca45d18cb256822acc3552fe90d761ac835700fe24b49da891d0a3647a426388c103765fbc49380b7012a0cbc39e91f70d5213dc46b8723098a24a40408139032606741ae89370e624804928804707b30394096435d8cce0d26246892a82d301fc49691e9098e23040dd97ef124e025400d835706b21bdc0b483cd06921cac1ae434991825fbc49391e9098e02540dd86f702d20f3c2d583cd00fe24b405b801b06ae0d64291884f0f1e0d241aec93923ee13dc045892908623d0a1a4c35906ae4ed448e84c72f1a235c27c952912521c1499c858b092624da0b4d7ef124e230404a81bb23d2131c37b807f125a02dc45b835306ae0d6404088d7272213e4a9489391252) (ReplayFast.packedGroup 6 0xd5c1ac8fe307763b6a40fd16d1e751bd6492893d2eea02740a9835306b224c479582ef103e19449269165051a1bd4899481f86ae0d6440f493d86a60d64149829524992496bf3894707f60fe44638957127a0fb449288dc85af0b5cbf3895485af252c247896705ae25a479c829505320a3c14297912e7e5dd448c805b013a23e415d88cb04ae421c17a91bc9e73252c247896706a60d64926916511b20a4c2c5977512ca23e404e825921963cbe22490ac85af252c466848f12ce1cec1a9835706b21b84373924d22ca3cec16b88d9013a162c4b288f904b242ec1dd90ac9e570bb417a97750139250e190832700fe24324a0c5cd0b9e24fcbf7890c9223097412a807f013a337c48848e98e6a173494d48d986a60d54bf68392919b0d4c1aa8359119a236446f83c111d23cba466c35506b223348d783bb1ea211e479f48e988f23caa472c9450b6e250246fc35306aa0d5c1ac894291b30f1c1dc890a919b0d4c1aa8359233a11e48c548c9927613fc46c48c3919223644a088c31289232646f88c9119a23441cb85b7235d237e46f8397235e242c04088e50b6e23a2485c35506ae0d6479c84791e85237e46f89631216257a94dc86310aa43c2942c5cd2909242ea0a833900fe242a461c8c3282a0ce403f8904a3870fe449ed37912b60d4c1ac89571a8a470a492c93d124a06cc0409284924b097412a8924a50b173404a92ab016a256c3bb8349103a254c1cb938ca4c323dc15d924e916f25544ad8727098e0d5c1ac81b7116e4ed449081390d42464446383fd269a16dc4ab524392b60fe44ab93a107ea24f2904c3bb22e9050e4ad89550e5625640df810102fa4bd40ce92a1028618b4097805b12420ae416888c7013a06ec17893c6a3d3255c6a285b723a546f68de91e9091a47de2478966a3d346f435c88db11aa253a8f1c969091a25428ded775013a0bc48f1848d237a236a8f1c8e3124606fc90451bd837e490a663c9671296241e082865325e92356248894b12d204040df817d033a050c097892305a20bc404e43d7813a1ce40de894d25262134429881d107247fc44088d5120e24ec9c783d6920f02740de894d2526214c44091ff0e720d4c1aa97ef07e2241ca7988c50b9e024ca2394372acd23561cb893b2fde0fc448388c5288e0f0496348b986a60d5c1ac91bd11aa4de41a488db11be123c20188e707f60fe41f697751172239446c809d072e1cdc12e918f198e3d0a46ad1bd06a60d5c1ac88d511d22544796896308060fe46a283ed128a0e5c8c78f43078e46ba46ad1bd11aa123c46d8f2d07f225246a291e307da47a246ad1bd0a860d4c1ac88d511ce253c32b80ff2499235649491bd06ae0d648fb850b2eea4ed404e82f111a9490ebba809d05e2247c904c0ff060547de796835306b20fe41f68d4523c647a44a4895f238716dc8e151e986a60d641cb893b1282100c2db8f51077646728f1c35306ae0d648d785b72d3e3d0c1e3918ea35f0d541ab8359235d46f61aa835706b213fc27e84f111be23a41fc83ed11ca351446c85b7072e46be8de8479235d24e61a983590ca6240a497c3fb118924a64948939125d46fe32a92f4924b01fc484481f903e249237ac6f5215945b61a9835706b246fc1dd919ea2cb0d4c1aa8431086611e48c64f3b86a60d646d1cda31e5e10cc79b4f3182a60d5c1ac8f3b129e5dd404e82ef1e62247a79dc15306ae0d6424689672eea02741778f3112453bce0a984c706ae0d644a3895912aa5dd404e8ef305de2484798d3b50a0d3bcebba809d0e723bcc798895302765f42798c1b706ae0d649da892102724c2a779c35306b22d8e21a844b22b5250e8c78479231124e61dd893186a60d541ac8930926f0d4c1aa835706b225749da84f7124625a41798929125e0eec498d15b08f2455a497c35506b23c7423c8f20925b020469e492b92ae503c463492986aa0d5c1ac916508f245b2253c07f013a5dd448843d78956129c37d847907ad249e1cb92848fa34ed448f47bf8fa20b823cfc1a30e45062e14f8e050f7e1e7c0c5491d819e244e16d8267241247d2481c10308e123ce0a182e491af05ec921440f8a2a144c20748c182ce06cc9aa40118022204c1d148b586b20d4c41dc10308d9207e9da850a8ecb4f5408447478036540a37ac2ed066602741a0c74706811b362e785cd12865fbc48845f7a4820d7a280c70f0e0a1a52185c73b2b69062e2ae962e82cb1c3c375409d82ca0fc4185892d013a24e410e819d0ab213dc494818b125e0d541ac848d26bd0c2e0c58927125e059404e893900fe240c2658397265a561c40f881d123a20ec426850111ae0c2c1038b6307fa23ea280c89d0dea43c20c5c3fb02cb027449c8165125e140400d93790115059604e893902ca1564496850100f201fc0c58931120623042658d3c82cb140403c818b1262230403f8903098e059469e892e8a03230404e89390bee24bc36687650a0223ca3b2c07f0316478c1a9835727d91b3604e89390bee24bc1a4892d00fe062c8f1835706b21b3477884a31de51b362fb892f02ca01fc0c591e31de9059604e8939069224b4289807f0316478c49889031182024c19384c70a0213f446b8929036604ec05a81910eee1de4366927310721e3c495929b02ca22d4085820705da2474b4689128bef062c49888c100fe)) (q (ReplayFast.packedGroup 6 0x87415080bd1ac22d6a150c4ff002e050c05c97e700fe259410e8967091e252c37b8941098e006c465874701160ffc97a850309f25fbc316896912ba243416b85b70d3e09542bb85f2843b006c47c821d1196022c33b89111282250c28a835706b205ec0b783492eea246404e86610e6e06e415d833b0fce1f8c3e4886105421a74130952905d225743518922843b23e44a089430a2a016c5ad95990ae6246466f8661013a1cdc12c82bb0bf2485443f88870d3a1f243f682a12c9e0cd413082dd036a0bb449188e302de0ba200bc0b92fce01fc2468491002e253449c896a802f5f9c03f8491028601e4263835306aa005c2a082a70a7a0e4c023805b17760872153c735098e1b3402d8b5b017615cc66f82a7013a17e40de941111091b3603c84c70036022c0bd817706925dd404e81bd1a564a4c15c885902621fb40238bbb1176220c45f4541afce01fc24889110a82087466f88bb04b202722a0c14300b62d6c29e8cdf013a096404488d28a7b02e46b04017afce01fc24880b9028601e4263801b02a606dc045929300b6213c5ad878f017615cc1538ac71ac2016c00b853d2b32337c0f6809d11f6090c65b8259041e23b2153c05b07e2005c29e85c70b9a173c36689052b3207b4124421d89fe5f9c3b0807e817313fc00d814307fa022c05c850302f605d49f8809d0a82131cbf3807f02ee05bc10e8047120e13fcbf3807f028601e426382d7054e1d863b088ca854f095c15345418e721cb44b442d789fe5f9c03f8f4d11f10a9e0dc80b323fe214c3f48523067623e41608966843b0ff42a1853d1b362d6c318813103520694088860907de162c30082b9054e19d445e87231a561a744658969123224fc47c8967160a2434393866103b21ee205cc4ff2fce01fc0a18079098e006c1a98355011605ec0ba93f1013a08744a588c5037a1ce43e885230b16214c1c988f523fe011c12b80b8843b050c00d808b02f605d49f8809d02de05dc27f97e700fe0d4c1aa848d091e232c4b3858b06920e4c47c8919008e0fbc15d8257127e0b5c04a895d26fa087439691e289ff0fe445b85412fce01fc0a1854300360d4c1ac83fb0116054c0bb84ff26f2195c6a2924d129a25442db91af072e0fb446448b78a825f9c03f814300360fec04584ff1e5a258424789488a83050c00d854109fe22da2a0d7e700fe050c03c801b07f6022c0a9817b02ee3cb49bc83ed0a8225344a8892f1192173404a9775013a23d412c81b9255515066a2835306b2377c47282d712c616dc4af42d786ae0d64201839711be112c7f1407f85ae02742a0831505ae02742a0874100fe050c00d92910115150603f854105ae02740a18079118e233c055892b12aa256c39588dd036e131c1ab83590a1216dc9da939f1241233e03f960d0285231e16b830d01391506467807f8a82050c0bb82d700fe242404e8079098e255418982d10e9604c44ab805b1a7a231a467c143003622de1fd808a869305dc0ba97e085af050c29e82d711ba05dc0ba88b725ea0a3c09788f7044206940888a6304860d2448b48b785ae23742a08955028605d40b7817702f6131c1a983590dea251cbf0924d0442245c328828505ca49844ad82f11241150627f91c3128d0b5e0a1815305ae15044ac81cb06a60d6447b82c1116e0b24088812f02060a644a388cdaf3a1124218914a916f089c11088f7002e14f41ab8359122e07b445b890918de092c0ec8279200e400c806900b200222e630b891c916f006ca4c808a8a83005c00d853d05aa5bb448b808b044202ec47b81ed04860d26637890885af131c16b89591272251c49e8ef285af255433b86f5020623dc97a82c10caa256c166c2f5249d050e16b852106921504bf382cd0922050c46e88b712b6040c8df48b78d7222dc17a97c30139050e16b82cd092219dcbf3854106921484263850309f2050c4ad869f12a50b362a0834905ae233408188fd25ea0a14147813100b6233c16688b911ce240e0df88d582fa129e0ce812e859b06ec023809d094e5c34166896b277e246a45cc8cd2fce25642a0810325ea19544b783491171233649c854091730bd4494481f87824f222a0c2d70a821f44bf386f48fa31234248894e8deb251c24989588a830d24bba809d0cee0b5c290854101fe0a0c14c88d92632162c37a848d11b63cc449446f5afd2251c47b88dd122e255c12c82bb2f1d15061a49775013a5fa416b84c706a60d642a08947249a1944142979112b6245c93082f505e2237449081bf06051506b9f805b05aa0d24bba809d0cee0b5c29084c7091a23d4462825707224ddc34b8f310ca246f44a8434986a60d6414a829325ea4934bf3881f128d0b5e2a082d706925f9c4aa842d119a08a449486f511c6235466346f585ae0d24bf38955119a15041148153126e1284284454185ae0d24bf3895506a60d6446686e112050d2627f84fd09e20d242a097e7253e23744ad8953013a0bd492188c707f20ce44ab454186a60d6414a829308e10d2627e8541119a0fe42e242d785ae249437a88b91e7224a43e88349129224bc1f6808112760e5c48547d182a60d5c1ac89510a160bcc3e84f39903e249245cc92508ee22e440fc22911991bd64928477127a22e4492848f0a861bd41fd88cf119a0204a768f3a8deb1bd4218844908963ce414c881e9e73) (q (ReplayFast.packedGroup 6 0x1512467c4f9028a233a663c13b26a2558c4514c9983764cda64bc001001603c2604c04500392fde35486ea847b175411e4b5b96b6182a0a1c4d50b9a050a5adc7170e121a4a564c4f10a520654a26468b863e06122c1c5650d161a1cb7a85a50a8916062c1852b0b01014601080508acf159cb6d4017802e5b52563c0172f71190e00b8642957b005cbf1496f802e50fa4b6c0172c791e9600b87a492d7005cb894645802e19124b4c0172e49259e00b974a8d63005c358466b802e19aa4b2c01717ed258e00b973c92c3005c604495f802e5b4a4aec0172819256e00b96c892b3005c92b4957802e5bc24aac017276d254e00b96c292a3005cb80494f802e586a4a6c0172cc1252e00b96309293005cb0e4947802e35424a2c0171b29250e00b8d8a9283005ca45493f802e50c249ec01728fd24ee00b94729273005c9e240fb802e03ea49bc017255d24c600b9420925f005c9d9492b802e4c9a2dec0170b7924a600b9300924f005c92c4925802e4b0a379c0170de5248e00b9288826b005c09a4921802e499a48fc01723f5247600b91f89237005c8fe401d802e00722a2c0170a892466914907d2d3a027a3cfc625095e10aa0d0c1a10f3d1f4616087d08d9b1114366491789aa249a48ac30927c5244617a9778921b1aa49b7490b849a5bca452c8a52db12426312900480af043c02b490783725b8a0a4c519193101560a48054920b1ce4b5548fd802e4c6a47dc1bb240123e629d95d282c713640b148f783a64f8213ac66d04e923d6274968691db04fcb0048e7814a580a472d35b24f1238e225889691bf030477f48dd89f65d7246dc1392919236639f93e691a7051427c938691a3514c29148cf837e04040c048cb849606d49e548c98aee17e2463c1132dbd231604a937c91870b042bb84fe854306e41504169872e05a245fc6a90dd922f62719376917722ec21884351f5522ee7d8844b22651f4612c85770fa122de00b9644916b179caf04893932e263c2488992910f159496b486580521544a56483b802e193c387925719f91f460de85cd09fd1ee60bb97328ec317fc30396f48eab2b2455e474780524cf237bc029019a4cf237ad6691d0a185c75e46cd889210cc8cc442f888a110c217919e8cc3099498a45f3836e06d40d989c68bb706dc271808124011566b5996dc897f131425f86a90a19150e00b81a501420294b89812e8a833bc485583c7218114f6bd297a32f7a263227fc73726e1134e3a1933888d7136c69544038e86530a1ebc5cf2b4e593215ac66905690d7617e948286b31aac18492f086af433490e90bc86ab4ad40e6808a86a73d747a5919707823cda1a4cd6d22e645841db917e86871d540284335a43e546a18ec1a507d50b7639f91a2854f2094145c8892cc508762a494ff1125050e41187e1072e5adc9c440b985e64c3a05bcc971111027617282e703261c141a1401bac3e213a00bd7e7054e24e400b82a72e0e027405c894b063a25a405b801b12ca2504145872903260b74a1e895c803702e404e8017054e5c1c4a5831d12d202dc0a188e31e56087400d858b07fa236414b808b12510c7604e8017054e5c1c4a580b911c608741a983590ab2257420184d32332112432891cc8517005c1539707013a25044a580b911c608741ab8359016e3cac39482d505ba2574a1e84bd033a14041458931086245da16ec09d002e0a9cb8389430172238c10e835506b2100c432847b23610a9e10e80b9002e006c1ab8359054e072c29492e307f60fe41f687050116351425e88c2854f0a9c04e821d23ee252a153c0171169027610e801706a60d642468491013a20ec4a7409d843a123405c809d1272236a04ec21d091a148400b82a705da3cacbba809d05de0b7439d831d123e194435586ec85bb087449c91e2854f0b7400b835906a60a9c235862d08da03941a484cf0276333c3c7884f066a06dc05c801b252625b41fe88d107de022c1ae89448693133c0db872b02c50a9e16e84cf066a06dc10e848d0a42478c15395f512990cd610e848d002e0d541ac831d11ea0b5418588090cd2027448a82bb228e11e489e431d802e575216ec21d091a005c1ab835912720b544a4943d097a217c1c892a6843b005c1a98359043a20ec4a3421d8172237400b854306ae0d64216821d12aa073c0e58529013a5b5c39287050e7e06d44ac84bd12b6195c4a982f509d618ccb3f8162843b02e446e801706a60d6426f8143043a466422482992399087605c88dd09be050c00b8353086210cc14c91a48287005c1a9835905ad02e600b835306b25ddc0a180b928fa08744a9894712aa132407f82d7a3ba3f4421a9198843b03fc00b947d2eee0d4c1ac821d091a47744ae84031f9e111c8cc421d802e050c0a985db063a050c00b947d1296054c2ed82ed2eee25248f1821d054f1cac266801706a60d542c583fd0726231402383ef03764eec49d85ab012a4fcc03c9200843b050c00b9777129251f44a591e3099a4b741eb40b98286054c00b80b90fa203fc10e894b0bb624bc97181cf07f20bb44a8809d07da25340dc893b0b6e0a862e69684843b1f4400b854306a60d64247924d12ce4b8c32b4143802e0d4c1ac810108d902e600b854306a60d6437a894712aa4b8c1fc895b0cae47a203fc42f1f9d005e27f97e700fe050c05c801712ca) (ReplayFast.packedGroup 6 0x476157811d084d2d662a8933e909708042ab8b588f5b115442587ad240510e60b581ae886f2ee421b8ff3089e3f3a21bc43708723f5a5dccfed1ff101c603881ae807b0ec41d785a3098100e601c803c8b0700e42c145678072159a5d4c03922791d8601c8760974f00e4ac64a5380725f12498c0392fb1248e01c97d491d300e4beb40178072005a44bc0392ebd1ede01c9652891700e424547a380725772391c0392df11c8601c96f48e3b00e4b5d471980725c0a389c03924691c2e01c8e008c4700e431146f380725192348c03912611a3e01c93f48d0f00e4968463d80724b4a28fc03925b1147601c86f28a3700e434745198072248a287c0390d0d034601c80d088f700e439141af807206ba1a2ca5315850ade393958e844b04e4350943283a3092c12689c2834700e4b7c94d88337255c34a41798a92304431e40f5804e4a5201cc713072205e401c82b708f611e40cd835b068a1c849a187fb0fe61e2c3ab80f503360d6c1a28721005230740bc870b0e321a440d18dfd174e357406580f08347066c1ad87210052152c28c850f0a36147c33e96590e3a184430681a308e22fd45cf8bcb178a23a444b41a383360d6c390851d0a365444215403983361c4c3d181790a9600e40e8822503463164bb583450bd600a41af87f30eae4cec38e8d69051e375a112c3870e2507463d18713070e05e401c819b0a96009c03c822506be1fcc3ab933b1ad21fdc43c81d1051e375ca6282791a95068e0cd835b034631a45d4843118290ade389839102f20d140cd854b056e0d6c390934325f22ee43f8438983b21eda112c19b06b6068c6348ba908621c846f1822483375dc40cd400f8a92003a0cdc713072205e40cd8dbf0a9219f48bb8ba90c7a222c3ab871d0bd6372c38941a98aba216a0cdc1a318d206a428c819b0a3632a41c48c55051e04bc2338c428f470e443894389834631a46f18ca91b561c4c0d48719189e32740e883891b420a1c09387a305661f1444388050946333260acde31b8d2ea60d18c690e4230546df8cbb08622ea46fe4c158e42068c6348449086632745d48daa982321a44454c0d8c2a0a7c9f7922527b51c4e38981a9033604ca601c2c116bd2f763b980508743184c1d04713851a1c4a566c1f515992ebe01485f6959b2d644584a53959a2b6a3d1cd6503521c641598d49110e2f74702479b88f2128ca67949e8e3b0adca99469b8a724e5a2bec029112d128e23c924687b30b04a78439d94ae294c2488a5a844b074463241ad89222f4a0d1c1ad044a068c66d8da7236237a2112c3b7077a0efc0d191a31b71068e1c581ad07b2068c1df83b70e3a0e7434d976b181a05e468b820107260d8c01c802d044a128c67a439d8e3a06b40d183bf073a05e401c837f071a304462c802d03f634741128cf7094708cc67283450afa1e8a1cec1ad03461e6c1c680f5069e05e415b870b0e32146c28f8c290d22152433e84a318322e9c1a28c0303aa1854a62888910b60e641ce8bae8947147428d84a28f3730541a244a389461e6a60ac0e5008e1c4a38ec1ad03460edc1de817907b231d46dc976b06fe30946e98ca11a6a08046528e190a9219f48ce951a8afb1dc402841ad8a36147caaf8c2f0759068e1ec85190a3e068c66d8da71bd20f1462f83ff2ed602ac60a8d25035a089467c41ad82f208042a58be9007231240178ded068a114ca6641a382f20f6428c851f03460ffc1c681ad1bd217bc69241ad835a066c11580c28347068c1c68c14834705e41ec8345183a1c740d1857d06fe370a0d1c047098e06b40cd81a30456349462f80c302fe02b40ad897e8afb05e46f485470af91c761008d2487b31c7438591af07b2182a2bec02f02f20adc2be43d9a35e466428f851b18f60eb40d4819b237a369c1c6822b18be0f640e851bda332147c28d8c7b075a46c61e2822b18bd46be8cc851f0a3631ec1d6838b19b618146f45199a3320edc1de871d0e1636e41c5860aa34708ac62a457d8afa4676437877100a20d128ccc605077e06a40cd822b0d360e34bb74c7b8a7214fc4a88c7a9ea300bc7a851778c2618546d58ba71a9131ee3858c2f18f6336c6f483b71b71336e1e183bd1b4d31ee29f838b12c931d663d8c75077e37a263dc3c9077a317a617c5390a36147c66d9277075e45dc0099347250e30bc8cc83c918b231ec632854d0716003c0bc5199a2ee131c63a838b03a203942374c2fa2ee11a46175177a2ee36e41e48c54a2ef0f0c1e28c74895704ec1cb83cd102a207441c83db0df612aa8b9c4e11a5545b62f3851f065e5122239c4b308e545968008694a29724dc4b7513d80e204a4b4b50bd852a5d52805c1032e7d4016270924ea003191c2a24f5d84a2095c5404f5188f2033424b882f0ea62094a694f4d8c2a153436185930c7e22243d487bd1af50cd6a52820306693d2e066843f08153d0e3fb87f310f21d5c90b4f3b879242ca79cc7290b6e511a2fcc7350bf1331e2db936a89b3136466345d1836613b42e8492d89c624b2798c411090922a645489169e5b2474096403d808200f2795c5890a893bfe39a93829de7020492e4ddf829e1ad418095ae9b2b13849494d8ba2e20ef48be43118e82195418886ec9adb06fc970817c9ac3029400e41879076061a6a8c2c926e9351618d83f6999f0af419b4217842e)))) (q (q (ReplayFast.packedGroup 6 0x2be42488afea87f247c159543d92724e92a1bc4c50986115c28652359426492a8cfc3cb2c7e148a6b7cd6f0b7510ee21d9235233d50ce1d683af0a72004c0f554319d364284100917ca843161c4a854118a1a14242588470a81f1cc45ca53c78e4e4f1a654c4c508ae32a291dd23b0b7517a656185e9154d45061dc9140a7134e240d740dd81ba06baa06c1ef03ee07c45ff4c0583de34240f98c04a8133a3484881f3203d4fde2569764a7eb34cc1e38c388d271d0c34953f38b7e36829f3ca41057e288a9f1d129210e080474353db87824502726ce4d2b4940a6814900703f2428a57ac11327b6502a509caf514254f8680c908703ea44a29edc71b09152a8e55193da968b2a5c54482bd15412bd612582f505de2bd2509c24b14260bc45104aa3968a0bd41778aa2a7b72844b588a00a79313a42768bcca78b09c41734bf78de22fdc2835327851a3cb298ac6b10c5512de25b8508a61b14fc2d2932708f531f64948c7c957b1cf455e860b0bae4c5275aceb51c560ee47194eb5878e0eec75a4b3195fe076459852fd85e62baa912d2fd244a4c3421b53bf88da1bcc64153bd8c9a25423cfc79f08e912be28684af08e124c63a18930812f1ce404b53bb89c2138c521495b92b657aa498c9310c15006e395801b0a454ede27084db16f14ece13082e0a3fb47f423d53a18e862af2377c73d0ddd4e4630e80e299fb255c67e538f80e60eba9afc6a908f549d638886eea4af03e400e49318bae176492b47a182064d1a31ec1d703d211ce0f7863c82e349d40b8418388f624c4391847326bd052e4ae8182828f14ec0a584b7003a051c3d05371833a01dc48f46b78996138c504414d89c24dc20a5c14d02961ada9c4c9632e6d4d660ec9358a70f09a4ace538389c6136c502537d95a2135c50553758e42195a9b8c4ed14152ce659c82bb1701122e24596fd0a8947eeac885450cde47ea9b7c633154d27f650789fd057a2802020c04102260df2068c0d10de611c29b4c53b0cad4d7e2d186b6a6ab247400e80d1025d409e017802d204d188e19685450cda188cadc4f1fa3d63c7a9a6d34d230d4d469a691eb1dfa3c6ca748ed8a3d70f048f5534da2c23f1ca7490eaa05740ac74f81fb23054cfe5fb850ca67b2a5455982bd15c54cee2718d2aa66f428c73581fb200d4cae858908129d23e3a3cfc79f08e14c9e2b08674a6371cf43755317a90e555a98ac64329a14c3e2a5854721654c2e33682b2a60319b49d44e13834a5eaa63ec5a90a89189e63e876e822f384c08b8626a5eb58ec28452eb8d661abc795525f8e16497a972ca9d0d422b7296cc10306894b4e8de8ff8a5a301ac1f54b4382762d0a961c7210e4611c295ac7170e121a52957c71b034e122294dc70f25354aae2729622a53716a433652918e7a182a944c957080519162eb86452b8d4a1e01c837c96b71c8c96247558e862d6a061c1990356030a1a2c755068907060e0817e807b00f44595279817e02ec0d752678cda11ea930c32f048a488401d923ca4b300ec0f64e8f80263a3a471c02911c505c60b888b2a4af4004a685243abde007291ec63d03d948d62288436a44b10dc22a92fc8957135c255520581c60072900c5990d5e15128fed3fb0cde15122edc18d0bb547ee1ba8570a3f30e4c1f7931e866b19fc19a51f7815a014a788cf171e220ef478951e98d6257027a9c43f08aa3d4a8f1c6f32589470e76a8ee3087a3b6a8dfd5f71fd13b6676a8ee107723b628dec44b089a111c8d2466d8ce219b42a251b1923a06ba8d7c5a308f5086e10d85448b3b16742a251a38aaa05e278ccf150cfa3c628cec0e311f9459638b870922c946660cb81a518aa04aa8bdc9211e9545962f09164a2ef01b4054513da27a1a0c3409184a2d31c3438f860aa25733bc5f48d8c96f72dec0794bf597ea44aa8a3c9570d2544f6896867d2251077e33f81dea0433a7433e8ea09fdb1cf44a986ea929b1cf44a6860a97eb2fd48c14f4b8ca23d0e39d86ea9d1f00544af4e19833e38060cb81809bfb079400e4dedab962ac26f4c17502de06ba5eec44b2a161d1c3fd800b17b9378e9ad83fe9baf148424a4dd38e964caa6e5c1bf243531969b3867d18ca1fca28cc9570a31371e39d86949b870fac1ff4dbf8cfa11247a193669b7304a409087a29b5704a409081ae9b4f56fc4a14da192ae555a6b4c26f003935964ae81ae9abb035400e4d4b8d821b1c8534d49833e06940714d35923a48f2692c9630981347604c85189a2f01dc00e4cf9934e092c4e34cf799ee3ec422b8fb299ef119422f914699eb20cc24a4ce58c8a066a66dc07300de1c4a666c103053532ee14f925499531ac42614ca5849a095c57c4ca18b2628ca64ec6f3003931ee0a58c75828e0072634c88b18cb1d5c2c04c4f823e048c3d18c4f011605ac3434c5f865a04440d74c59a7fe585a62ac0f911f9313e3d189390115312639f93bc856f13ac15b4c439d1e0b048104c2f839630a6089812e85fb0bf494f4c2587be4c7a60ec03f007606ba60cc45b2ad1305622c96cc9823184c7a54bf59f8e3a7c8b48bf50ed21dcc3a987fb182245fc60a91612ed2026c8bd4c159d3e152ca854c119d3e2fd43b987fb18224584228934298232fd43b4875304060084bb494c922f65b848c34bf5805e080c0284bb98a9248120efc54903bd) (ReplayFast.packedGroup 6 0x22a5add139226a0f24787492192422a3201ec3f9007927a63918422807b04c408193470079275e60196368907275c4f489e5091e27c21d5c5dd289d00f6098810301f20eac2b28a63026606fcb28934f10be120c14c8283263600f4acb93a928124ec41f795910a1a22ca01ec56507fa5bdc0f483ef002617749ae860916b648a404584bf00795026995935c8757162c1d553b18e2e1c3c1fe866d1cdb190404543ab8262040c9a383aa981328ac516849316bd0eae3009673026203fc08180f9269e594442f8c09068a4c6c30483aa981304c414182af2ce603fc08180f9269e54fcb28885f263630241ec8e510862110c224860907562d6c28691cc98135614b3c850d28110eae08983ab070a5f921d5c5870e46248c1c285450d624ec41d58c089ca339b40f881fd1ca139b673681f720115a1607e851cacff2ac41288a848c8301ac10c85a88907046cb0d85dd0c821c1c23f84828c83046cb3f864092ab010c4aa54098786502291dc54f24760d7a241c4831c12046c10985ac8c833824320567f8ef6010c2ee893b003224fa4b7c5dd12dd59e6748902303e64252ac2d0891d1207cc80d49e9892612344f444bf8a0e2d6c25f54d98d862f1a241c5450cd61c8c24151dda9b211c25afcb5f23b952661db90c0834711c4a4c95850345122e08991fd09161c5cbad96a6acef01041c9566989262a9ab30c1131c125bf40f65653870a0faab28c199034e04cab27c3851b854d3e0cb934eaa6b54d44cb564d85d63302b25c70b0a8958a69f585449c3b58a470e820303ee3ba22d6c5650b590ac633682b0ac9342d47c3955520f15916adc92baac7f008c026563d804e5942b1dc54b0a9e454ab19c023005238e2b18cf832112425ca7490748b4b3cac2d085a50a1d58be704961cac533c5471181fb1dcd0c2e7a5870f061533d63fb867d19e9588e27b95648c8348ac244463b8c8214b431d561f983a4e52b0ec77b24565b7ab0dd2310ef6120c242856d2455046e67881e72aa607a408d96fc969f2a8c539961d0aee477252bca5716e60bbc5a755f5a5d60b9a8eed5f516920bcc5ca42d78d8e2ff203fd1dd05ae111c03f52d3a5a646f2515d61b14562de41798b40899b2e4c2668b84ac3b2a8c539857716bd586e51582f505de2d5298dc95306364c6a47ac8f514ad58364b1938eac07173c2e68a16a35f46bc2a283712bf9580639a8729179957d65af8a40a9cb057c0ac8fd09b4f06746d3529b88ea57d4238522592c6131206ec7172535036606c80dc88773e1484c90a70f5a41da21bd225086e114c21d51bf8e8a539276cced9237e0f041e38fccabfb46bc1d655f78b6e2f32afac4b1085557aea06867d2d51320e2848c82abc346bc1d94f3babc23bbc79d90aeabc357841e183c51df1578686683c71de957769148540a7fb1cdc4624541a7fa1502aeac44b08623e2a2cfc59f0b46146c6bf535fa56a56b26e3d08908963e0a09ac957026a371a3a0c74126bd574eb8c8474a35f167c8d755c7895a1092a66d4cd0052009c76655c1806e5ab438c46d38da65b0238cc719247956fe94b85c4a9870354b254d77a5ea11c22fdd4c31f0d122e2fd848a988b31141e38d76ab6b2a5c1298a78a28f1cec8a355af8e761bb2ad5c3871b85569e95791fca4cf0cb493355a580324b120cdc73b033556864cb8339156152aebd9958ca7fb52ac9fe8ef8a487258c2618077248552ae1dc94aaa98710d485654ada98652b412c96b48133026447453df8e5e4f7aaccc50b2aca11c2a55c3c11ddd4cae10994aa90cb400c0fc8864a0074cac8694865a00640247af88652025565680092b4ab230a4c14183b5045d54ce12d9532ab1f59dcb3c43b5876a5372ac6d5312e925372a61d4c3147d56263158946876b5d241da55698a76163254ec2f11539557e84b8f8308aa422254cca99154e0bc4562500daa8640340fc96caa01b3d7c804843f2019550e8448f83087e423aa9cd1e107fd53c6a789628aa6709644e355298132589aa7fc0e11982085400e54f1889211148574a2b945629741788a36a94306640be521fa43e5282a67d4d1299d5366660829aa9a75a8c849867d212d27de4fb824f04b626b24fbc9f7049a2c82a68d4d1049e096c4d554d1963e09344fa54cfaf3e2b7aa66ceef004a3e1aa27d44f127d530eb5a824b143952b6b5a824f142952ae0f18544a93311d423884f1085528c62bb8a3094a7294c2e2548baaa615bc472548598421e02a06d0b521860eec77d4d318a9634c41af52458c2a49129e2d08d1dd60eec8444da7832a05f237bc43f0ded150e0cb85428c8b17643224c058bfa369a3d6c0290f59219622a88648e3b13b438e48f98a7e23e2357d40d18091ab635793c480ab1ab402a447383ae11ca008c34f0021232e17a88ca87af094c1eb5445888252aa9b2c72f26c94c2612e96ce8b671cbc2d95245869e4c2206fc0df24891f4e17994448e3b0bcc3e945978b2e1c72a3fc951125215c29e4d45b2792295a969c44325a546f68de979aa8fb06fc9798d34a8f3021c00e4b299f323f5c7a68f7091571854455969887b30f6459482bf16ed2ea60368ba8a5a71124969547398aa384aa35d76d28d551be238847509f210aaa35caa7131a094453f53918c3e4e42628c2cb18a1519622a8f4ca8a7361caa18e04a8932e3c2738b72a88f)) (q (ReplayFast.packedGroup 6 0x2b8c56d84e5141d0156168805493e3096c9b049b1810227ea068c0d128dd093e4d389b113de27c40ec824f0aee403ab4bc92d15095a4e37092e2ad0b283c0408996ac0b072c39f96fe80ab08ac02a4f299e5219f479297db22bd501e8ef9605091e53ca02ac05504460a340e5940707da32fc624955cad07088c146939b048559e6776909907764272794cf2922c5294e2928a52ac83418433e905c922b22dc48a40558446015204cc0990dba372ab01c67d0c7150f6a96943d0a195626a7b94fb2e5a589c1f540558456015247ac08711e952b636786d90c964822a20c1d703de5a1247ac1bf12723cb2268d7cf09a223d2578d4ad05de5104b45824b15e1510612c95b49dcb3d7c0ac8ee4a75b1b54ac488e891cb522c472519d94e62a8cbc5825b12e933f685390a31cd641dc84d8615005e0872472c9270a76239225fc5f3097d2dc6a6690a721464264a20907693b35334aac96a9281a03cc2a487870f121fdc448835f298a41e249ec243033e06948ce468b833e065c0be43e7973227645b882a11785015602a828d25424e6c9d68229274a1a2c9cd92a1051e09e416482e507261dec12185592cca28ac99b83e68d170a349508229274a4e6c9d68055051e49fc23883930d160ffa06ac245124e090c38b871111fa0354b2043e7958a2afc560898d154e5c2450243e591fa48821b8c93d275901562e0828f19fa08a416483e5051e0a3495093a52b9a5a242ac9665144a19841c983710a0e0ffc1ef892500aa0f9a1f2c28d0b8218c4ae696892bd20dc41c9892507ca4b0aae6d35b2b9a071c1ff55cdad26378aac8d3ff2a2e0ecaac3c5cd0b9e2cfcb0182f5160d55b61b1874caa27554c0f3969100760faaa55c1e725764c826b0c4b707d51a2ea3183e6896f02846b041259b36142425b84af024a06ba080c1010d1551fe33e863aa7bf4f7c505537d8d6e4df29efc99315b22a049ef8adaa80f252c0965121a24225c2991d3232ab94fce2e785cd14f9482623989249e5348247944b41a4061544a0346258daa1894be449b796e22bdc5a0958716c125e64e0897905de26da9f3d3ff14554e2603b891a9a2f53ec65f84c487cf0dcc1f383df1a2d4b86bc4902ca44f1c2c2c651af837246ba900d4f707fe5d1496451cd8102494252ad1cd240129160ac8f548d9b2de45e88ba1054227821ebca19146e296452283d714a9139e27484e7142110be21786cc91eb5f3c47a51cd888611148b14a9d95ba2a7455651c3a7fe585c8e146cd8d9a469421891cca4034604224915ca3870b9c17286252ad946be2e7936a8beb15dc2fa44d189a213a4533437187260dc41ff512193320bcc4c44f53810202ca72aca3714b225e49fe8a449c3b3b4c1dd8fbe8b2f165c2e2414785ce0b940a392009b971c3c38b871b23f935b62cd97369ab30cbc1ff8bbf23c1316662c8cc0977f166c1f19388944b296c52c8a25143225e43da8a04835b2efc0d68bcc967b2cf458d8d59244d2e9e1dd83c7238927f64dd82ef13011a5613493870e1e0b9a2c2c17502de2e9a1bad5911ad900f62c2837527e600f22c2c3750e86161401e85fd0b7e25444ab86952ca21c82262c6b109890dd6adb83748d5f470c7a996831e6d17a651389fc87b30f642f444bf837625da1bac3750b8600f21bac3f92a7e0ff43578e1d007a16ac2df86070bfe5824a9a933d151e27f40a6944b0102213c40b83cf072a54fc6e583fd0b7e582499e8a8f0e5654d44fe80812d0216ac0a6939f168a0cac098885f269e0e4c07280f9020648bc1ba84bf2b99387601e85ff0c0e1abc6e5953f0bd604c4b28885f1c3a088c114828322420b945514e1d82064dd2357cdcb2a7e52ac1fe8e1d0d5e39347288e55044616fc11492712c124b64b158a272a260f1404092e10d5a4ffc38787050a1251fc1f78363235e59e419993ec9cab0f1c72a4a27a7ce0b0415d8a26ad1b1a043418f5aad0f27342728976acf327344ce8977137e17ccbe355cd89da54d40d9872b28964e7cae6926f2cf22d1409d8333270a2aaab3cc8590fda214c8ff927d14f65dcc4c556738d1e085cac25629874a141a022c91d0089544ea8992d9a5b207f40f88e4ea5c35894173828325c158263369398aa272d7c60182bf27ce544c5995591810e4b3e48e92ce80e301b403855858d1e58a2a55c22b00795026914822ea76353741175371a14e429436090a0a5b3401c0fb8e6aa5a3019496851f980ea52aa8f3c98b12e20bd44cc512d80de0eca78bc655151a44b44904f13834a4dc21bac375240247f25adcb5b1e260f141e3914e9e273c5c1e18f12a2834adc9ff938ea263479c78d916107924572894d12922620f0c8a0512d8e1e15c2894d139229e0edc8a24dcb8c0a00f204bd67d1ad20b9a01ec097007a0e4c8fc93212aa61dec2ee9609127d0dde12882bd14ed025e9a7922f026200f4a4393992a7e217caab96c507f20e4c1f7836306ee56dc08183fd1b962a3ca9a85e90376124c9c180969b970a641498283151a40a41748c0886ef00f472683f90262521caab92d9026200f4a4392a301ae217c8b4934f1b960e4c1bb8e4d07f254fcaab96c50bd6040c00e967d05320a4c5468c09224344b4894912118ca3a1a324c6490a894c6e4c5924f1325025e5588a85012e2ae289aca05154e4cec55f5131a26a0ef48984f0f8f46) (q (ReplayFast.packedGroup 6 0x2345af82a10e2a243a5c4d67702652cf639f929d0b821cfc0f492e307da1b5427983ad13062cf4115822312ea252c14193252602147c06a855927892cf62d5873f03d20b7497186d509e617041f683ad130608ac111897512960a0c9929301260e0e441ec85e90a3e03542ac940d29a659e422488c10102488a554c2c1057e26ba538c55929a526f6141846e93070e349a5813092eb252c974442389da108a49ed63712ea26f41778982921f26044fa89ab2702272a40acb8917ca290a0a0c14100ed1ede6f892211c32022a25fc25d2c250f2e4f4868b079507a616a81e8879757bc55a43b384ba243a127c5c529f653dc3d296fb158d07a61148015071a07a41468015057209e41649347044608ac1d982dd049d0ece65f96271a31093e1ff83d306fe0e2c11192a105ca08ac9d28631268e24f42ac842d0b561ae42e08cfd07660f2c330809b275a1c5c12783951a310f2e3db8a4114e223048d78a1e849f4d1c216835b098e026c1e5881524e612fc1278aa9167a2fb2554c7b7193a020477b44bf897e34acaf8873517210ece1ff837f274a15641ad93df2d165a041d9873523f634641ca919f04ca35622e3c25d1bd90eceb4085c72bf2251c9be95a926c65a2a0f4c01526062aa4216828d059208ac1118279071a1dec0eb81ef0b564e6c9508247274a0b94009810f168257341ff855903d2544cb4883d30a724c442b694fb076623a435c86a90cc233f437687251ab21edc4608a712756287a3dbc7b71ac2434c82290850aee0b6c5174d618cfa3bdc7c790412102007cb4c4d599416283c2488a069a3b1dec8f09512897f467c69584be9a33252c1bf8b412736370a5c4c4d709da2e2264ec67d210a432c809879b2171301613b931d2c492f9626a8a3a977f082c44f805f1de12ebe33e85492a352d060e5812c949f5e2cbdf8ae0854326045208a710542293a55ac37f1ac20ffa0f2c1e5127d2aa69a3801493fb11e419e49e986fe370a4ecd0852196411445c90c2918327f44e548b7a14619f485347b79ce619f4737401587d20e4400a471581022302324cba922ee32721f4c2d507d253ec00a805b051e08ac11182290b8a0a342cc96a5059209e40948059012e07b44b08d1d2cca400c5a78b70834711d41f685250a4e13c40d145e392c6131225bc2112d3d10ee2198f2e87d30b5400a83e926f2016c25b871f024204a478783e92b9e005402d96932c0a12dc094963505ba049c1f693790d72011c15c843b0ab259944f48e5488770fa4ae7801500b65a4cb0284b7025258d46248b410e2e502c02c82dd024e4de438f87110e121ae40238231126e09e416488b72b9248f421280c51dde0fb4b68853d1e52123c34492e1087607d4bca443b956a5a2c4c78aa92a4650d21f4c01500b612dc38f871716820ffc1f485e707c2178c4a38127024204a44048059281606bc2ac896312ba577c30684b70e3e170435c843b085a192447c93bf0dce2dc44ec9559281a57ac065965920f110ee28387b709a2431421d44b7802a016c18d84b726f2573c39f8b410b821ae402382b907da049c094969305ba2bd4624955d0e2a599472a822b13d359e46ac95588e2b1c5429e89e924991c5619787152b4e501a25bc01500b62d041ff83d3180a049c090812900b212dc5df81ef15ca34646968c850a962f942258bae896f005402d8b4107fe3014093831b0d720fac25b80c5051e08ac13c8eefacca2dc44ecd6652ab227646acd40d2bd605649988eee980b2d0400a805b024204a440480591ab215625ffc44915c92d061c380148d1b0a34b4441a1ac22582a00ac01507f6068202ac45919b9005602a801516821a346ce4b4184522d0433b81a1253e00545ff4b4180aa00546ce43d78f1603ba00ac1a126f206841fd822b051e08a41118055051a0684ae785c10d720f5c33b8f2b12b2183400a85592cca53341f68c050a362b945a08d36802b068402a85c12b9e088c11483d712b23cac00a96828d1311242258feb07763b8a00ac6892b5e13cc2c4828d2af60b2c13c862b03da587400a842487af0a34abd85ab2b5a163498182450ac21564b3283ed24be0f5c330863111d1497e39f8c490d5206643854aed833214a2335c2ef15d9165e335940a834308ac0d0442389ae2f9a0d0c423065206842cb8054927b5a8c49e510da5d60ba2211c0550342108c061859688470154211868d0cee06845ff4d1d8ab2467449e97a92d4614f25ffc0550b2e0cbc57285591a6e2ffc13c84492cd618546834437a33a295429e44238342367402a41a1901208ac0d080c300aa108c34485891a39108e1f891c92a1a030c981858d2b5a55a42b092ef221a23a41468437084654dcad2932288474db4211443788ea57a4bda925e8847108c21d828f086d10eeac793ec83435aac18f81530b820154146822b04461a2c0c286d50dba068433b86891e5618349668243051a15641ff94cd0dc2599435c82792d5a10ecb2488e8a59b162434494cb11d20ffc2f38d8483431634ad685610e160684a504f49a59a3d248ef4045808a0072b55c2c9051e088c1158055051a0c6c16a96aaac930f84a669559281a4cc481d907905b65922b56cae5252a34dab55d3030b1a56b42b082450ab2599431888e924fe198451256a9af4e5372b53ceab015a3cdab51c92708325a7e47e8242a6c3) (ReplayFast.packedGroup 6 0x8ac093812912c209e409082c9044607a41fc814b028e1774938935d07ca4bb40cf80e328c606b2132d17d0cfa46020d6cdd307f216ac303838d0a3e11d434e8c0925a60d141ce8b71035a5f34bee4147822e08ac093812904f20b2415c81e90b7e052c02c89611ba60fe42d586070bfe0fbc1c6838715ea051c23a834508ea3024969976d16e1051e263850d2e4610b40a38aa32636197cbe98b70828f051c3f78b71049a095c7948afe828f24f479488ca822f07a41fc81e90b7e088c08b81470506040cb28934f26024d1c9ae803d25761c520a3c131022f07a41158223051a09e40a381172911051e0f48223051a4e6c9ae822b25424e9413c86310592374c15c814b028e1814172822b04ca4d1c28692d3068a120c1f7856684cb0b942d586070bfe0fbc13292c2828f07a4111828d27364d742df822b25424e9413c82e50c620b246e982b9029625442c383ef028e4d1c28692d3068a120c2b3d3c90c49051e2c385ab0c0e0fbc0a3826586fe159c5518d59112617cc349826509c65f4a349c65f155a2b7497297d32795197e9278dec8acf197c2b386251216252c45b86929297095c12693bb15f5242e5168b5f09224eec509866109c22992312c7ef2861159e21684c708ae142425087ef0c4a426c84f90a31cd6159c853462584ae09343128a15010238923f7ca2d16be12440dd87310a46213442c92730fda1fbc59f8af912162caa32fc93d129650c432f8661116e260232fc6930cbe33e24a5c93d098e115c46588b72042189610091671e4a3f1420fc07b22f1045e2df8413032606540cb92ef251a25448f4841f022d159e30989fc828f11d423883930ace0de40a38624897b094453b4073898212f403983ef07611a4e5368a7509c62fc232fc4e3277612448028a648b3306ec8cf43cb89c62b7215ac50925ea4c520f4c14b0341068e515908683372764853414b829607a40d185c10e76066c67241a38cbe17142cc858929ee1674b13814b07160054a4e82b529021d14333866924c2040c0d142b5a93a0e2c2c494f70b3a32fc2e283cb07fe252c0cf8197034a0294050961f27d60ad407d91dc8cbf066c34b414b829607a62df92888297052c0cdccdf03d1052e0a585c10335052e0a5869707225cfa0a5c65f0d260d0433b85ab0d2e4ad42c4822304560a0cafa809f0b5a03542ac934729e2052c515920f2132429c850963d20ed027e33495b9013e50fa32fc65f0d2716fc2c5868b92ae1a4a32fc68b0d2e53dca7d859d072208ac32f468ba9f653dc282952d0a1a26ec2ce8d1704561a2c5638b3b053526eea968505197e1a5c68b94f70796069490048cb939626ec4fc89ab13021a844654ce592ae1a642c48ce4829706fc8f9814b00b204ca4a5c3852a7112164a5848482831a2c0a04d199c3a3eea566c023159933f621a8f50995307d46c148e983f223a2211c4e3084504062818100993b48a48a04c0587fa54a25f6c3fd2b7d23760a288dc8c4b1664312474186521d023b2c7350ec912be35484ae8fdf48d43f7457b8a9215ea2d0c6b1195105c62d0930c82db05b40b84acd8aae2b325f2c44b25f12e2681493e0951f58ac5474b53812a064259ecad5099e2b6a59dc42719e23162529d3d1299d252e0ce81a52711250e07086291181057e4a1815f02ba3b424a1cfa9224e056c78643178c620c5a45fcf1305650f2e4a1964e862f4a841c99489250d0c4e39f84f3117d068611581a1129607a40e1828d002a05f4bdb81451ada571418983170e0a1c241e5494b834206fcadb80ff00b208ac4b048e98cfe2ee2460c8fd114f24dc91046cd80b2258232fd325197e252a28ec1d703de1472217c0590039104e3838dca83435a940d042a189ce4f220d0c22304560a840f4842f0536104c6ce85c5197e166432f85591296534c098812f00b2065c04b92430342142459d90a08cbf53dc127826b0cbd104e35c82a103d210bc14d82230262378c2ac856129a60e342098f83212e4cc48444413acca1b340c9947b114e49fc209962308e1229e9658a5b16ee22f45e546cd9aa204bc1ec819d021a23e46024561872204c221bd3032ad2249a217c283044610bc2e280d304560a840818cbf268e143421b93ec885f088c14193070b82039411582a103d2040c9809347114e156421794d30ac2421c84b908908924b2a2b0c55903d2534c9a3822b0b5617a41ec84e929e21b3436e86d50c7a40a446080812446112477d442f8ab21634ad695690ac24c44964842f07b228947758081090510be21788e91a4e10cc69b48a7865e035462a93030e2b4c84123470389c61c0a366c5e9168a04e436647138c665b42366ca8f2cbe54d439a91cc8cbf24dca2744bf8376562a209d311082624920d0c93d16be29cca69825d04aa068497e84be87cf454433e914c85432cf4a7b94fb03960a84194865f039e506c00a828d071a522433a8a52854307a459e82a10456088c65f897485432cf4a7d94f71b3a07a4150870d0e2a016438285ab020603e49a3801d23ca0f9c4b1871300de149426143e7a5b6142c21783ed145644f41f386cd173e2ddc4538b528e2b1c54487d5a3268d1c560e583ed17110a8696f84c707da07a459e8d9d039653ec2d5822b04461714b138cbf130625d45c480e5020603e4141804700b2142c49f80d3003a258c2ac807729a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6e01980a886f70dec2444161836602040b047158dd6410c8608cb121051bae1dc90c320f63d3481e46d989fa1bc2068c4751bd2246c06846cf8d8a352c86a46cda19a1b0c867467582b23cd2310c34d005e55e20eec233006207722b5ce2101823a0a23fc47f0ad6188433a46ada67e141a34dc7090e221baa349c10d2f59015e02d80568d1b1aac1b8c73f0dd5071e14c89572901015e3468057038e04cc086892f06e11a360e3805b0d1a0214993468d80b61a322edceb50bb51a4659e8a0e8cdb0a7c544465fa3963d3c1e491ce8c87247409746319b6a18c48d4854d234d18c62a385492355180e38694248bfb58fc011927a896b12d49c745ed974e0f048c945d990763d0a2b7cf1f28d112be2a8875a883310647998f5907863d5220cc419234e0f148ea441987920f1c8d0439d81ba56721bcc2af0d364c2a18bc2ef14950ad62f6957483cb42d481d90791e9a42ca0b8d2ab2bcd050602c94fe824b045c0a082c907f2161c490858b051a11c423a82890722180430486312586151415a8125044205c418b81e4856b574c1bc41258c624e6c23a85a9056a0494bac810d28dd0de61f7922924ee5e8215ac39d0a1212bc63e41e5a6221044490850882830fbc1fc828d08ea0a2413c811705722534a4396c50806190c1648141044248a40f2953b062e0d4c15a9350862f50140df86cc856b11d42638471073a5044a31850922960ba4208856f154507961f78141245208841648117051a11d41fc8289129a190ca4384032d8a11c413c82b90a764c4415a835303ca4d4215ac1bf11da51ba0f2c5d9098e5044a3182e9154615bc0f2896e82830b2408b96c522d2521c144894d07de0fe413c828d2f420504336847108ea106415a81bf010e05bc34883168283045c23a83f90c86521c8b483ef098e17ac21685390a76154c2ec931124ca05041c38129024201642b88f0f03ce054ca378231018a0de49a685fd0c063eec8ac85470cbe03ba2fecdb525f20ee47df437986f2180c2fe905b0a8e2ca407787850cbe21d4b8291968cbf1e043c187a90eae227cb2085788bfb417c87c91951faa46ac2ca88aa86f336d497c837907723fac7ba8f4d1f390de67f48fff1efa49147d24141822e14ec4b2872526225b14173948708060fbc1fc82b90726108c1bc88e511ea17f4551931b1ab2197c0a045fd8ade4cdc81585fd07723a5c10091708cdb24a42a28c7d0c82574c1d74643ab025d8c1ce89288c07180c8af4625abba08ba2fec5fd1d5608048d445fd8c4a080487b85fd22bd18967548e771d263d3472e46239d060f0c73f4603a35243dc2fed05d1e9a469a2f1c3c307723f922edcea91d460f0471345bfa76e51222ced35d24b209122a1ca41147a124451c451f86960d348c4446d80c6082a228c5110a2a145c5d243cb8bb64642127c24d15fd068602c8f2c82832ab458297d301024e9a08bc22900e7045c03981412d26170ca56943b07fd057e3218957112d050603985c1022e06840a0811700e606840af86d90d9e170498096090c3e48220afc0731012170c2ac81a1022e1b841158299030a19842f490911f0619549a38a2508a242220a0c64312ae16245ae40a5832604ba04fca2b169e5b2a039c0a5022e4d1c14c80a500e6045ca7c8cdf29ee53ec2ce8cbf2c4e0684142822b013e093c2ac93ed29ee53ec2ce8cbf12ea19b428640a5814a045c326807329f6167465f81a1053208ac4ba40a5822e01cc32694fb0b3a32fcb1381a107fe029411583ff050a0a640a0815f0262150cad5415f88da27a46a48ab4828311640a040a5814a0dccac441418bc614246d38141079501ce08b81a102be01cc2c586030bfa4dd40cc81a7053204ba039c1170532045c0af81a10b7e36849b48657268e147cacb805903da337430c92a307f2186cb86947d0a1a088c03985ff0d5a051c1a28b89145624f451690c5091a32920afc1170342057c90683d5871a04c20afc11702be161c9de415f822e068428f838707de19344a89311020651f42df8da100b20fe4023970d0b56088c142822b0bfe189498081e70d260f540af85e909c62a3a0afc15f1ab2242c5c443d587aa449c3118aa28d2710b426384590d260f562f48a8f0e2a2a8c5a283d526791c565c489d718062d7c0408b3f2bfe025447d46938c462a8c891912521ae1e6c80c4623971215be3f7893c8a3f00f40eb81ef08461d844a844238b0e15bc1c943cb92ba48120f4c54b159905360a683cb14210686147811683070154071414ba6d2337426241478846518453784d514cd045e0a581170b86068208bc11703d2088c0a385ff03061ab4a1086248307045c11581470cda07a411185ff1ba60fe42df814b0306161c1c786030bfa188c28f81030a1a302452a83d928d64f24848451f8536567c28f466d837e03fc46a462580b21ab434a809712a224a4a49870f0acf0e1c2b8418383d2045c11181470bfe374c1fc85bf0296060c141811f02064c2c9a3850d2926302489e8a5517122b0a0c1c1e9022e088c0a385ff045601641fc85bf0536159c196866d1aa204446dd893b04d6064c0cb80771ba60fe4303838d0306147a2ffd47326b9159e14d8cc11ba60e3428fd24d08e251ac9e48a2b0a1a42820a3c223022e01640f48279035a18140a3439d9aee14320d6c2e52a2e31d20a3c11700b2) (ReplayFast.packedGroup 6 0x5ccc03589691a6a247483e827927ed1eee1158ee28c0f0dfc7eb403f8b3612b48b7962d0032248c36e8607197d00ee0eb81ef297a00ec01f8de88f43321421f8d268d9f069415992588d9b0b6c73246a7a6e21b3c36645e18786526221dc59304660b6c10442b18bc21a9a0e3d3031afe0ac20cdc28d0506089ca418299125608841158a9301fe040c07c8b270ab2071c98195690b1a0abc2a9931125921eec1ec808b05320884113806b03361e8421d47bbaefa1eea0e3c92b16e22a4c07f8221053208ac9af8501269e5ccc2d49653038e0ffa593d35f07c92a4e14c869715251eee83a9097206e4254847854d194106b60d680a30f752a4e5b8822729060a6449582210456217c9a782e515261564b688243244244f4a20869b23392a4e110822705321e84a69885f05ca4d3ca4180ff02060e4c91982af04862a4c9659357164e2ac45988e4d0406403a593cb272efa0bbc2f44b2795e62a846378b2695272e2483b9087200e0a7c549492b851a0a0c115892b290e4ea40d58c4f0f4200f4a2094bd268124ae11080ff01f22dec2b2892b26ba52f49ca4b7b82060a349a3803d16e306ac6274b5d81ba4ea2171cd33077234820d5c29305c606aa5acc0571e910b8e171832f06522bb602b855883570a6469b8aed03562ffa576c079035630ac1108aed1a0e34346738f4d045634ca576c2991a6d06ae02b934b15da03fc0d54aed8e1a2bb20d5c2e30e3e06acb9989e885c71c7c38682e30ec2182a171c28d071607bc0eb8391007904f609e82e2967b14c429682032a0d2cee22384ee965703bc594d32929352b3616a8acc960b112c2218f8c95f306fc9d29467085e4a820c0c1bf030206149508067027e10ba566c1bf159304bc55a891c958f154c96b4ab586324bca544c1bf01fe0b540978a75837e0c1c979891c9473132c26a8adc8ceb19d47ea496392c610a2503cc7b256d25ee1cb937324d24d92456d53313dd1eeea0988ac8e33170c4a64649a54e553c38c448788aa2d621bcc5651b0a4c0a13ac44702ba03ba12fc0e50572011c098423f82220de206ac21104ea4caa04ec09d223e03543244195a8e6092206ac057047e43741108227210a4134876829b0666065480b80d503e208ccb528a7a832b027488f8221044e43b411f90dd210a0a6c6ad9441189e3a140fe825f0462022c009951703d64e540f3856d0566065419f8559129a2a8a12fc29b288243b486e9085066641340fe97332216227c3d587bb04be17bc88e838b12f5027604e822b1e1502765369085047e437411490ed0666088c74280ad03fa015c4c584872d5e027489043e98ec20fa211fc23f0f6f015c08b423fa23e08fc324c0c11e15091e2569530847f0a347d3823f1d0a447c123911d044241342c9838b21f6153c3248385220919268269085094700bc010844b2a1617f497c87f10ff600343d4877304160934a734247a10a08fc742828d1f4e447c10085470bde091c87d802106fe4414a8292bd29cd091e842911f0a8e08fc7428201051a3e9c1dc910b00d6015c045815317b908fe88f81271f4e016411f911d071e0a2487d90ed0a9e112c1dc857d25f2442c0ac80c512d23c2a11fc059223e421402b81290946405c32483872cc244140938fa702420b24168828903da43b429c8569127e0064123819f047e029c071822f07621edc885809b12f70ee487d4247a10a356c0d782470de604fc11091131e1611e40ac8a3912f6095c50346498592079a251c387220a15542f785471ab600c40fa950510ce1ea43a9879d19520da4251954b209a0f4c88982310c9129b602d811694cb1a8417997cc94ab529c16d87af0fb60be24fcc3df07251a9e35393b88b0b02242c249d78f521f5a4adc69b252103de07b93e491d723ac02d895a91d70c7c0394603863e295404480730c060a64536460394da194418f89d714aa29b43018d7f2b5a27e44758a648c0706640d3860302ee30f2536c31f14aa1bc40bb8087123a29961c8975682cb1c1c0b24a5587220c7c07f8da72ead2896039830a94271b6c3688651244d27f64ac8f4a93f31b6c36887212c95276603983f693af0e4418f895325e20a3cadb49bb92a60a6497849919d5207cc817475b8eb646c24c7d6912576182a2f1c5e31fa20ef47e6498d9f3a0ee47cc49819d0639d43618e8492eb149c23a43a186a20e82092c3fd024925be4ab97ca92a30e5c3bb881d26e5252e1cb93729277199c6d7492f822e182a490c61501962dea485c7290b6e5bba476c5cd198d23969b587eb0efa208ca8f80b491ab235439a957e91ab2b643978ada9197164c10647bf8f7e49f2449cde518e2316a0eec55d03b91916021837d0bff0fc408b45758e1249d226cc5750c71005e1fe80171126265a00bc01707fa232c4c68645131e044ca43944d13224a8c200940b07f2264c95c898b070e366c4b884cf09b24c6c4cc82ed1299005ea4383fd0c8a263ca0581130cee0fe44c982b92a7e54d49d4939919e209a402193390bfe262400b873d040e25c43ea899891970ff41fc97c091570c6c4a6489387fa19144c787432742182c2eb90012dcd191644983fd0e86182c1fc89930c8a12344c6489387fa11dc1fc8892826b166cbc386050b1a005409a48978de65ce23f7c4f108222b24294870f2af9036e96292c901b604ba3b0c3fd022d)) (q (ReplayFast.packedGroup 6 0x4d1c2168d8b05163fd401082d9239611748eb854d0d8604c41a0827922290d060658615172d0b669a3842d0bd90a2e1de83b923420e3475f837f236a00bc9a3842d241a117c8eb91cb0a9a1b0c309847905161d4c4128367072e101a161c07b07820ee41cd8f33041619bc7e9420b80f60ee41e08f33044e457c2d5822120ba244c89b820b05861ae42db828521ee22e416d919b08b2470c66e90b106824c5c1998b46858744dc110905d21620ccc16182db050a43da161d1f513ae0bda105c07b07720f04799822700ae244c07281312162457c110905d23521fd487b913700c603942c885ab0586232c1058bd905b208c48169493290635442ac8697037e25343408b5e858742c419986c304421ebc3d488790f961f6c439950f05ee5c148cd82d90bd6330414e920b12865acc1614913851e457c110905d23521fd413c90f68feb032c30a891288db0334a6a950e873701ec1e080ed19920e6c9a3842d08ca115c1c6837f1c8a3ae47638ead019a11e461088892a1e089c74e439ba69601ec1e080ed08da0e6c4c18fa287370dfc7ee802f01363fbc23c9347085a01ec64988270ffe0d9c1cd809b1fde0dfc7ee9347085a324c41687b304423dec11388cb05b63f12236c3c101da0dfc04d8021199211b48d991b70a9a511434092a9227e2244a87828922cd11b6664809b268e10b42f691d1005e11b43d887890ee2492402880cb0fea443a236ccc901364d1c21685ed23a200bc2c8846d0ede1e1c92480cb221e260e13c89828feb09e486381fd229111b60108051009a08848639069049a11b22f6c0cd004211e4a4280f081db4d1c1c6809b26960dfc21684631c623d3c76f8f3d1eb6033423c8c210f02492203dc5ab01da3d1c1e485ed23820e349a58eb300f63f9a0eec4332cc501ee04d837f237601ec8d640ed81da464c33781dd23263f9c1109067044e2e9c8b841dd8442419c2c9866f0fea04bc0d2810f123a044402e90bf228604c4833838703ce46b481981f103b91fd633780570442419c2c98fe7089600a42a781bf0392022c113805d217e45c42be835f0fe21fd43d488751196082c1798231114a16ea3d1c1130f462dea5eec5250db614325d3c28f04f2471ca329106974b1b0c31d40ed81da3f9c337c05703350f5e1eb883681db4d1c216838d06fe3acc8d680ed1992115c8e391bb0c26033423c840b2a3a20b2076c38d1d6600841bf91ad268e10b48e0866f174a471c22e91bb019a33f423c80ed099655142044ba581ca0884113906722e23d3488386d584f204c2337d1c102ba089c8b840978602025a09ec6a3027905460118150874f1cfc36a40f7821a03da1bdc66f06f5028605083a691bb0c7c46e451f869e147a0f3c1ed0a76229c0f3443982e606ac21c44bf837a015c25f476583761d92578c33115e10dde160837696f7015c0454b318a92580a593c0d32b212a9ea4a95c09257112c2a796670bf922761fd81169083053c35a96248f77193c37446e389e25b5a36ec6e30dc23f0a36ac6a92c291b2e34086ca8c8b06348c84607839656c2202c09502760e5c0b0878d103a20e41ed86fb11390d560659074867f24f45168c9914e50b5e39b80ae8597156400a833e83d34a9caa785a8826b181c7eb81351ffe191459381351ffe3e4c1658ffd0bde10143038fd70a9e0b5c65c804704020ee41e18feb1ff218841af81e90fe63da43ab950515823f844fc95d31232554a165cf93026a3ffc3038fd705ae0e44724835503e607f47b48fb926061b547718221059616b4a2e83b91fd51b563038fd7026a0f1c7ff43558c0e3f5c09a8fff06aa19161e38ee286ab32e430381351ffe3f5c1dc8feb07863fe431086450942153c202835f0fe220942568ff31b0e0274ae9806b1f26210413c8fc906aa3ee41998aa68c8b181c7eb81351ffe153c2028cb907723fac1e18ff90c420d7c3fd87730722392493b83df29ce3f82310c42d249a10a6a5b84ad0a7e21742148db30de510163038fd700462c9a09ac60705ae00543dd84050c0e3f5c16b8cb907760f147f58ff9197e1b5436e870b026910164958e491f263ee40fe86071fae008c16b8cb91ffa08ac1118ee31efe02b40e9805f17d23da41dd83c51fd63fe465f86d50dba11cc49286451fc200bc53486212cda11dc0628405085a571c7f9464588e619149fd8c05022d181e1c58607164f24ac7244a9384061a0c96046079f263ff410086071dc608ac7ff85470bde0dfc7f0950510ce21ac3a9887504425da47bf8ff30b26026c2dd8ff90d8e089c7e446079ffa181c3db8ffe8c0f446454942d7925639243b08fff1f260b5c7718b271ffa44647f083c70c0d2c9e3b08fff05ae3b8c1c583c71fad0b5e593838b0ec23ffc16b8b311fd52c9e16b8feb0ec23ffc5938b3187723f5a593c7611ffe3ff42a3892b1c923e4c10082d71fd617ac1bf8fe12a0a219c3a997691fe60ef404d8ff885af3e4c3b08fff125639241fe85eb00d62cc47fe82010a8e088404582271efe3f242c98b2706c20dfc1f78fe1075e541427c886b05ae3fe2598c38b164f01ac1fe87611ffe3f5c04583c31ff205d44958f2c95270dfc7f0492bad4a3e4c5368fff00ae32e402c892b071a15647eb83ef078e0ee41e18ee31fd63fe4b998585021a25a2495c05900ae0e347eb83c707720f0c7718feb1ff2) (q (ReplayFast.packedGroup 6 0xd4626c828f051a04d415486c30a9a105471e8e3706fe4d1c71f838b085a391431f867d0aaa17bc1a844158af6105428d45e3830a1bc48de94e508ea297228dcae509b203b4154828f051a04d414482790a6e52a4914953129763f2c7c391f922323f4c2b286b10a360fbc981453795ca1b0c7b883c914aa0b6c7a68fd102a655242169313018a12b4bc9962d0a0e142c39f8722882b075426c828f051a04d415486c30a9a1c4c1bf9347071610b431f888b10f21d5c20a8f731ef60d3433e85550af216bc29b4415851e0a3409a854d09b20aa43619347085a18fc444882501da0a2413c80752a6256348fc84a11b0e178c20a84171bfa4b9a2f1cf8b1fb644647f7457b84f2030226cc383051e0a3409a82790c2a1362076c383051a16ac76c8383051e0a3409a82a90d8615ec30a85e30b2204d49a3842d0fb60ef41e08ecd1dba17bc1c580ec8bc70a3c1468135055215ec30a86c307160dfc2f14713a97e3d322f1c54d1fce3e247ec85ef0aaa2cc433e83508af70e0c146827909b303047674383851e0a3409a82a90d8609e42bd85e309b2026c9a38221085a0e0c3898f9d1f3e164430987da89b315ec147828d026a0aa4144827909b208844c688c90b263d3421682db0c2a1b0c2a688b90fae21cc44482f72e0a18e419885eb0cee10dc2c6855311ee28cc7c48fe304b2470cada48c99eea0ee47b844d98af60a3c1468135055209e403d898d04421854361854d11923f347b8905b05b622e447b887311121364b8248c987723dd42c988b910e654bcb8248b98f521ef443bc6151af5178e147857b051a04d415482790bc64d1c216822107061c4c7ce83bd1f411c4e36186151e9a1f6c2c88f7487070e0c2f787131e9a0e2c7d1471387163dea36acbfd0f8115ee147828d026a1b5430a81d5044215ec9a3839505521b0c2a682b90e26131c43b8f4d0c7e3dc4640888906961ef441284291eee376c7028d87293e12849ce927724a620f41ef858f0f923dcc42d855d28ed21de146828f026a1124146828f055215ec11086d50e264d1c57286208e274d1c09a92d31e9a3de41e18f708dab15ec9a3828d04f23e6436a83c31f411b56146828f04f215ec9a38f990daa3e04a2e82211eda164c0e9834b191201ac86d871308523e7a389c279051a3224147813505521b0c2a686132cc61f6c44485eb0bde216c7d185530b3e146cab485448dab112409a457b885a0aa4147828d026a088436a88771e9a15ec64087131ef521de1468279051e04d4154842d04421b543618f6d1f46164c45c970510ee21e431d867700d60a3c146838b2ba65e0493b83ef1afd22e664487138bd6167c929838b2ba51b5613c8221085a0aa4147828d026a1b541c1c3831f011b5613c8221085a0a3c146813505521b0c2f7857b1eda164cb82887710f251fa2bdc42d00d61b0c2a686151e9a18fc3ed88890b1e1d4c412925324ca12846c38f77095a12ec20a84171ef200741e1802b1ee20dfc4b394e31ee50aa6147828d026a153414482791f2e1c4c71d857b1f7e0aa47e286d51f760d842168f85040217bc33e8c6929351f6e2a68d6f0c7d1b5671d8f85040217bc63242a98daa0a24146857b1f7e1c4c71d828f026a09e47cb854d04423dbc2c9838b1f760f0c7e182a9070a3ef2154cc9500d6436ca2e851b005e3eec09a861503aa5ea49b387f10ea620940d494e319263d8c2c68fc10b5a18241f784ad055257f22bdc28d05121c4c71d828f026a09e47cb86150af60ee41c58fba8af71f6c7e28f850bde08041bf93471f7a10b433e85550af51c4e144828d0e263efc64a86d500b636e413c8059003a022c0c080f701361f6e1dc8fba8e270a241468c950daa016c6dc827900b2048400e808b030203dc6f484ad10b91b5614682890e261b547dd4713871a1c4a0d4c34d03511c4e38985ab2f411c4e144828d0fb61c4c7dd47db8fb60a241468ed31c7609e47cb83c11f7e22e41e48fc2917301d42d394dd06c248a4b54907d22de10b41e984a11f82514c067829d2a321dec7de47db85120a347698279041e0f04ac68fbe8f970e2c7e2471385120a3436ac3c71da5197e31f932f116117b67238e831d921eb475445b18e5e2322237c31b045d102e29d959703d90e0e7a68f6a86a355cc2bc42d98a7a1c4c52742c3803e002607587850f061dd43b5804d0012020a0eed347085a17b47a7840b1e0e0b0c16c934b19923b7c7ad854d03ba3cf41c18e31004211b4a228f250d020a2478a41dd8a9a033c0ea835119261e6c23c882d105220947748cad0f16222414e924903ba38c42d88ac70a6d0b669a3840b1e0e0b0c2f68f4f085a16ac7aa837f071a3cf47188c93104a222416c8f5b08de197c6aa440b88161f2c36a92128f9733247ad86c30f95102e20592108f9709fc792440b8bda3d3c9a3842d0daa4d2c6648edf1eb603342a6861308f20a9c20546d58bda4d1c2d5838d1c621b5416cd20d1dbe008416c46d5937a4d1a32fc681051a3c522f6d347085a117c04d845d1dbe3d547ad86c10a9a0e3471880210bda117c36a45ed9eb63b7c1a08f0687370db4298923e85b310b4231845d1eaa197c1c680cd08f238c467e84cb09c65d3420442c38c2a185c7ad845d1e9d0a2e1bf94e7236d01ee03d83c1077a0b0c7aa8227058601ec1de83b923420dfc8da838d1d7e) (ReplayFast.packedGroup 6 0x15341af87f7106621e435e867d11c6553424f85310c1e512c69882b5109915ee010809b0af6439232fc00701be09e41448e7500420a3c04e87b721d6153487484550cbe0d7c29887f30eae4f0483b436b84f21edc144836b21d643a487387850786437a3c2c00701be09e41448e7500420a3c04e87b721d615341bf90e10cfa4b04100907686d709e4147809d0f6e0dac36286c3222d0dae13c80070f6e037c147809d06d61e149a3837f085a211c741856b0cfa088431d8e671cb222342f7859310ea5c12423c279051e02742a48007004219f445a91012582080483f4785ad3622d487a46238c4639da1b5d11522363a04010854d02ba1b1422988e321ee09d41bf87810f0a1e0c3c491030ea6211c43a876b112200bca73923f0c760134299853106d20dac24885bb1676096c4bd48b58d8a114c33e863b265209d2402c09b0a9200842bd91108fb71b0cb4d47aba4ee01ac1fa808a8f4f113401083408eb70184226802f18691c5667f93f88e271ef49fc46af84024352227c549089a113a344c2db00c6232a2f1c1591e9e3d642368f5a8b4f169c0ae81591ead169e793815b22fd163e74d8e750d8218543ed457b8cfa511229bd0eb02b23c2228dc51b02ba056c792451b948a45f2206c0cd0819136630a9344895f10b4484924c876715342a89160840b095c1d941e596022acc12689cc825304a44ef8bcf27fa2e7a094c73302521f9c3d382050aee27744628b9c825306d467d4121a2ce19f48b540df871a1edc003828904f20a3c14680df024212bc02d97332d4a04a40b781808253016cb99812905aa5fac0f280f700b225a20f2c05b2e66054c035916f095a14fc93b907d09b20164092801d0ab235fc06281e50c621d1a26cc4ad29d650bc1f681650a0904a602d9733085a4934094813f08525faa09fc13f09765e0c8f744af81be04843db97a08253112c5724121851209e4a98922900ea5634a6f8121025222d40538ce112bd120e0ac80250196185416d928b01e51056065802502b2529ca1580f287073d34171c7f52329037e3db8007051e120c1c187b7051e04a420a8ae500b60b8c1c38483085a0a348de924d01be0e44318868705125ea4090800704f208846dc8f0f003a054c062844d013a41848d49197231a46ac16d85550bde47d43d887ab0f1220143ab80eb0af20004247836a8907105457282e302520484b5282d500b61edc144828f051a12bc1108f0f09b2060402d8db900f20e1c0948121008e131c6f4816f011a0e441fc812507de1d6ca43933928e21c94241834511f65f7226cc5590a7a4d6ca7a927e895f105417196a505aa016c3db800705120a3c14684af07225b441a988b30cfa082c8d344af95ca08bc5d484af041e1774747839115f20fe4092895b279228aca1e915c895f016c26c444f8cfa2caa20ac2e32d4a016c3db8007051209e4147828d089e08bc344841506a622cc2a884af041e13642ac44af870e016c25785590a7a47841ff94f50db24672257c4af09b30494a3544af8bba3a3ca88893e889f001c225822105c604a409096a500b60a3c22785590a7a0cbc9ad927f29ea3c3a227c22105c65a9402d87b7000e0a3c1c881250c6251ac97c85dd018a0f9220ac41507724d3220ad17529d2438a171c1290242016c3db8007051209e4147828d2cca150411081e505c63c3c0a980ef0f021ea438a83e9a14a0ee484e41e583ca42621c1c44d06a50d4689581ee855312bc90140ed8ec232fa003c2d5000d00c62a48350800f0a3c146813501da09e43db8fa50c2a001c72380311ff60aa47c8837f268e08047ef842d0cfa468a154c383051a001c07687b71c8e00c47fd82891f8e09e47d2828f026a3f5401182211f223df410082db07d23fa459382a887d33df409a859511721fc4bcc920287070a3c146813501da00c43db8ffb000e391c7708f91040202b402b867d132d0d46362844f0cbd0aa633e8aa0843b27fc5188a2e800f0e3401880ed051e0a3409a828904f208747d28fc71ff63f5431886150cfa5e64a4d92951112009c3de8ee1000e08847be421d87d200c6018838b002b1d8400a40f5889203d2018c28d01da00c41c28fde806303b414682791f4a0a3c09a80311fe210cc64984790f3620a46568f670fee0a744438e4726ce0872018c38b07220a3c076828d1faa00c41448587026a09e47d28cb31f8e391c9b386090c021fc439185450b1e22e47be85a704423b62018c2d5051a03b401883911c8d00c6076828d26063d9c2c685630aa635fc14782791f4a0a247ef8fc7006208761c58fd4806300c41a681350c2a07542a8979926ce1e6c3f887f71fe21d4c42d887906d20e6431f83d31fd21b141d684ad1fed03b610e83c7051a09e41c18ecf043a0a3c09a82a901da3b2c2248f4c81db0a3413c83831d9e08741ad84d901da0a3c09a82a90d8654c41a886af089e12b476e4351894204d42a6863f111220946c38edb095a0f0c76e421d89b203b41c1828f051a04d415486c304f20d4476a8ecf0e263b2c1bf838d24524d1c76b8e1b07a60e2c216802f043a3b7a1a8c4d901da0a3c146813505520a2413c8351071a10547e982c9110e3e648fc8536882b0a3414782890b560aa409a86c307060d441c685e304f23e6426c80ed166222243d48825294e3dc42d3807522de54c47e7924d2f2d)))) (q (q (ReplayFast.packedGroup 6 0xa7444488250742324c2ab8e950ef6393a0aac0010512037c05b809b1d324d1c216828f1d42153404e827907023a54649879b08f220947278cad1112159414e949b257619dc98189450b3902de14780df05120004750809d000e53a47494001813a037c3db800705120a3405b81550c2a153436182a9041a0004713815908da29542298e5d1d4e091c2ed40018d86153430a9347013610b47218f4d0c7e11b449088891c3e38bc00083bd0ea638ac1c5837f245238c4a708e28841b001c0aa809d0c2a1b0c15480b701be08340ae822105f24d1c04d842d1e9a397a17cc2f91d4d0aa6014845505510be61108ae51cba3d343fa842d08523a8a106c1550d86027406f80070f5a08341108e5d056b0b6c38a420d82aa1b0c2a6809d0c2a001c9a3842d0c7e082e448878901dd055605b8007013a032c06f828f041605541069347013608842168ec31cca057436382f90fae1f743d487891196000c079420d9d5608340a9815d1d860ee475b806b095a0ebc1f8808a841b3aac2a780cb08961d1a105ce350416026c1e38eaa841738d41e48ec282ab027406f828f041502de14780df04f21bd404e800702aa02dc9a3842d041a0ad42a68f4d0c7e2224445888d104a1d5c43a846d08fa088472b8e610bde19f4b82852f0af111f604e8155016e4d1c21680df1c5a324c1bf8e2888db00940ac8920856b055405b9347085a0a3c06f82790dea001c04e80cb1d8e3af42368e35004a056415a446d8a8e001c04e80cb01be0a3c1108e731cca17bc16d85930daa099a106c155016e4d1c216828f01be09e437a8007013a032c3618ebd08da099c3e2882b041911b63619347085a001c04e80cb01be0a3c16d82f31cca088471a8025056b03cc3c08825041b324c1bf8eb0816f0a3c06f82790dea001c04e80cb0f6e0a343188e41016e1b0c755802906be1d1c3f882f3287102de14780df051a390413c86f5000e027406580b71d563af4014835f0fe21ef441282671b0e0b6c2508e65077254c475b40b7851e037c1468e4104f21bd404e80b7000d055614780df04f21bd404e8007051a0e2c720820d0d860552106c007013a032c06f828f1d5600a42a7835f0e8e1fc40ac87bd1c6a099c105c2210d9905562a680b79e9a18fc44887f9090e3a9472e93d30442389a04ec0df0f6e001c1448279051e02dc0aa820b13020e2c04e8e77005211542b59331055219dc29986f524760ee431185eb056a39ea105c0b70716082c13c907908da082c106827921de00bc147809d02aa0a2486f86c3016e1edc00388df0442412424d844d08fa01440f9825704b640542b2930322f60b4c5c9449b805e1b0c010844d009a11f63b4876f0f3a21e41b5863b202a19dc981446d84f2055410588df041609e4147809d0512437c0aa85eb016e08348778221209241e42c9970510e61e741b590150c020b242d6436b805e15740f995608417001c0108279051e02740aa854d016e1edc144835b08aa0d7c3fb883304160dac236856311c6126c24b81530cee14842c68fed024a4f2428690e688db34fc6a18455004215341af87f710661fc43a990e1005e0d9ca5185d30a62156c1e182a90d7a1aec43188e3092e215449581b30a450dae0038279051e027422a802102aa15341af87f1104a082c6088753016e1b0c99882a90cee14cc298820d294643fc1e38f0124760ee41e185eb21fa440415acd7f296d08361c280b6841702dc1c28279051e02740038455004205542a6835f0ff61dcc3c5828911c64924495966f192e0314028820b21c2083477e8221208e41dc2c984a2841b09e4144800700420a3c04e81550a9a238c495966f08aa0d7c3fd878b192e4924062877300a2082c0569076841702ac0a9847704f20a3c04e800708aa05542a6835f0fe21d4c1ad86c302ba056415485310c1a082c7818f051e0210ac962836909e20f4c09283fe841709e4147809d000e11540aa86c3055214cc0558221011601ac91d825b0dd505563db8279016e05541c590f882ab09e4147809d0aa2001c06f87b704f23a0c147809d089a0a249b392f911c61fc43fd800b02a614dc3d4877300a217f411080ab2096420c045824d00d6227c88440b784f20a3c04e80df0f6e001c144836b016e446c7418549100a43e422a88b10fe21fec3fb87a90f1621e4419867d11c64924aa69331093e14dc532800d0a660884106904a816f0ad41b58279051e027406f800704164d1c04d837f085a055473e86f51cf20334a878479016d05561059347085a0dfc1b5809b04f20a3c04e82b50d86153400380210af611b46a78d4d21fe19f4017863b2582222444882010ea61e243b894a52a4e0554077804d08fa055c0ac8b5288db09e4147809d08da001a2bdc46d221d082e13c828f056a0dac06f8007051a15ec74090f70042015c10583c71e0d082e6a9809d0d861534105806b0116054c0688bc7221d15ee13c828f056a0dac06f87b7000e0a342bd856b00ae39dc0148c01013a1b0c2a683b91cf601ac045815301a22f1c73e40d182ea01ac25694b70852217429f80d08af709e4147809d0cfa09e4147809d056a1b0c2bd854d20f208042f7858110da21ac43c88750c7214ccb82457b84f20a3c04e80070fb60ad61b58279051e027406f87b7000e0a248758d4321d239d469f854d0af6437c32f84550042) (ReplayFast.packedGroup 6 0xb6003802502b200240008021013a032c0ea87b709061364079905f053a1e1ca5d877b232a40bc1a78061005a1d62018c03102b2032c22a87468063185401080cb1eb23cd422a80310e8e0d7c15481570fe21afc9cf871282431edc14780530c6202740048615004a000400386c302420aa4a6b8f3282431b0c226846c80a7001c04e800900a615349a3842d0002008401286c30681014e004800700020274a6b8053013600940008007013a032c3db828f1eb2178c0904053a68e10b40048025000e0004010809d01961edc14485a700a61b1449085491eb2048616180ad21a1014ea6b91d48057005c4ca4009800e000409e8121004a027406f828f051a05541c580210196075457290b50012088483082db00a61e0413a80f1234a18848cb834f0d12018c3d887af0eba1f0c015802d04c640c414e96f680a7164c16d87a90f7a10ec104826300a640c2004c0211e6e5a9c0ac800882ab0484147813d02aa46a40038001004a008404e80cb216a08040d48f3702b2189c8fb41a9827a04841478155235242d42f780010402009404e80df0f6e0a2413c828d0442418416d81db05a206a20edca9f25420b920d4c3f912b6521cb62812508060b9c54c8aa109262a720aac007013a032c0008021268e10b407887830ed61e043d48025051e0dfc0aa8221035241c48db828b21a60b6c2c9802f0412093402641a98f061d5c3c087bd0352419485c82db278214c413341a98f061dac3ab87810f7a1d4c3d485552a4e539c9e0904505b6164c34481a882ab0dfc003809d019600040109347085a03c43c1876b0f021d4c01281d5051e076c0ac8155058602b486990b9069a00bca93875107a6018491490c283b73d6c7a08efb0402539a0d4c2090712098a0aac0cb00424d1c21680f10f0207540ac8415058641941a6802f00fa1d4209ec121000e0004010809d01961edc14791ab268e10b407887830ed60e2c8ec837f23721abca734121804a001c0008021013a032c3db828f051a0d6c090979925f203c4296852b0f021d4c3de826705b641cc1108353245252ec1e99525237104862a78007013a02de0658be480a708c414e92ba804b0a243db828f004a461c02991630a9e001c04e80cb051a5ea497c405386fe4d1c2168289051e0094003800100420274065916b01e21e0c3b594e70716461410090a6804b0a24003809d016e53a40d4915f070a04841ca80530512001c04e8001004a02dc3db83b302aa53a401080cb03aa0a3c1469157069a00bcbd48921186a1b0402f955522ba04f482882470419048605b8289004a47ac0aa40538512001c04e8001016e53a40908025010202dc1448007013a0004a7480210196492492a8783053a1dac029804d03b600acb7b9024841b10348ad41fb83f62ee20aac0b70f6e0a2413c828f051a4d3205bc007000202743db8289071602dca6b9182816f0e2c05b4025800202743db8007051200940aa94d70716460a0aac2890f6e00948b0809d29d2001a012c155071600940a9854d013a001c000802101960a24147828d0742113c1c287bd27de0a741c580210196075417c82650419113e06586772f522ca40784265804209943b797a9298d0e863c097a901e10be6a748f1a84cb02ac1fe9303204e0132106c08b297a017403596f70a3e409c3a841a980020274a6b800682ab055405bd347085a153404e80070002008414480b70d820d0205bc37f268e10b4a6b917d016e032c8b392492a8a324a0aac09d000e53a41448007013a0004090d4d722bd02de04d9178804b00941038593016e153404e8615000e000401080cb03aa0a24147828d02420e2c1c297a922ae05549a280f3069a0a743c0885b0352154c812858d0c0216b2090c54d000e0004010809d01960a24147820d268e0dfc216892101e61b043c087891122526c41294c504ca048404d8c9322f1083605b809d000e0a24227915e82bb0f7c93241558cee5ea459540b78a9a238c0034025800e00942a680070002008404e80cb051202dc49080f30d821e043c4882511220554a62815d0442415c82c809b07024154649905282bb3c8c792809b07023c846498f1c82ab0a2478d822120a102de2268006804b15344714001813a037c3db800705120a3c0008ec91d3e185405b80251cc60b6c9fc87c50f7a20ac3fc8889090e3aa49a3809b085a3aec649954d1d5e0e04762402585121edc06f80011d3e001c13c828f051a05742f6934702aa10b40128ec482bb05641108e3282ab02dc04e828f0f6e037c0008ec90c2a0a2474f80070136088475d8e3326664ca4aa64025816e0a243db80df00023a7c003809d019609e4147828d044238cc012815901e617b43c0809b0702209475d8c931d5d02de14487b701be000474f828f1d9202740038279051a3b04229815d0d8a17b405b82211c6611b42a4838b1d8902de14487b701be3a7c1478ec9013a001c15a8e628003027406f8007051209e4147828d00023a842a680b7268e10b40aa8e9b0d8208341108e5b1cd6164c2c785ef05f108367128e43004a24820aac0b7268e10b414780df05120004750809d000e131c04d8e9902aa081c1108e25041a0be61c58e9c841b1854aa688890f7a20949fc8d87078204f20aac0010512037c05b809b1d324d1c216809d051e3a8430a80071cb6055474e8bef2a9a)) (q (ReplayFast.packedGroup 6 0x450a0bcc12f0242015c0cd8f65205a08ac81a854f027a0ee4819413d889605e2097c12100ae07fc0fa812f00023b9c09e819b20463d842a3838d2036112c1dc901d02f301ac02b8059003a03140b4c74702af054c0454155837e2582097c12f027b29b4090412f83ea07fc000902302560f1c80d412b871a0486095812f03fe0482097c12f0256394c0f88120825f04ac0fe8120825704ac090820303ee403a095ce4b1cde07e4090c0011c99020e000829a80bf04ac7dd87cb1f0a04ac7dd805f1f8e17bc0978e3b0402048476991190105048602f8fc70a8e04ac7dd837f268e08847de8f6f069a54140e9859310ce21ac090875310ea3f0cbb485bb1f821b0422e8134825f04ac1c68fba8257015c02f8fc702563b4c1dc8fbf00d65ccc0008d348257017c1e38fc6824b219c3d4879d1951020e1bf8fbc80bf045c02d8e3b00be3e140fe80011f51017e08b805b1c7604947de802f04563b4c00f82231ede017c055804f0ed21dbc3b687730ea621e43ba87fb10e2020c0959347071610b47e297691f82115c22e8fc3026a13b433e92168257045c1158ed300b638ec1fe8fbb1a320f149b38cbf0dba04d2092c1170456016c7698e3b07fa3e141c2837f1f8a3eec68c8201078a32fc35c86dd1b7e04d2090c5551992026c09a8fc10a92184ca80976881e7170c4ad40df8dce5c2a061cb790b6e2dd2060c9e10b6e277205bc3d915862cdc2bf8b10813b135c0b44085841e06b2029cf0f00631c6c000870d010a1a6404e80530e3e066419783290a5200c402b892f16b100c6018837f255d02160188001010902760008031034e06649a5812e80a7014c0008d0880a7014c6968031057202161c7965080a7014c683828500a6341c1418c85198a349c0f781f90aae34dc33f8613088205e2029c0850532014a042c1ef03be34da029c2b9186100c605b80470062027461c822119ce07bc0608d091856341c14f808503f215cc38f870d065a0cbc194805b0456014c5458a77130e182c16d823705ae2a4205bc031013a30e40d580c1034e0664095409d8062027469b82990062027469b82851a0e0214572854b016e321204ecae5004e00c40608d09010a152c0f781df11d2341c4378cc505061fe43d0835e80630004018809d010a15cc38f870d065e0ca4115860b0ab100c604e807918560884042857315ca02ac1fe8227011208ac02d803106a2301a018c1ef03ea0cac196832f06522bc4b458a8b0bde00c2060c12115c90276000809d00b6000404e80850ae61c7c386832f06521564536860a813b07bc0eb832f065200f40618558810b069c0cc8085035600040974085810a2b9406f93f4810b0214572832b065e030404e93b111250276060809d010a066419780f2818304940f7832b065e0ca403c82211856000402b80c10466542469d82db14f22bac12b899a824b02140f7832d065e34340928079044230ac6778d41000208cc6af81f1053e29da092c0851b1a34345728199065e027462583c71b26181416540f38ec20b2a06fc09d022d03060008ceb01be33b2042c085044e027407980df045209fc61f80c11aad03ce0008ae50452311206fc1ef065a0cbc19481f1053e2a2c25e8986810b021406f82271871037e572807927ea181457283c5077634a469086e7197d027602d80c2810b2b9404280790452382a042c22718d5014e0f7832b065a07e4336403183de365c6ab402d8da21b6c23940258aca5912004c70b0d31001eb0d948a8003001c04e80cb000200940048085005a0bcca9093f8805b04840798009000e0004010809d0f6e0494018918b089a5554029802d1e6900c609280250012021436280f300620004003809d01961edc1c080df04423cfc85b80ad05850496000802f024203cc0188009000e008404e80cb0f6e0e2c859844d249255543c180530ed63cd4056804c810b00c41c5808481bf4d1c216802101964924aaa878105b62094831906d1926026c835408581be1edc09080f32166049457280310012009404e8007051209e414681530cea04f4110805320be02149fc87f50f8246543ec859f07622c9c17b935b15e1037e3db812101e642cc09280310012009400380010042027406581d501be0a240aa82211e6a02b40ab83f1070a48a48c591950a3e1d6a0abd0b302ae27f43019303132225c20abc999149e26441699302824b0484079803100120094000809d0f6e001c144828f051a0ff409e815504423cd405681251fda11344f04155856a417a09ec1530cea0884045905f00d60b8a090c0250012001c04e8001004211542a894b281e7001c04e80010012153401286c30f4d018636182b48063001c0008009013a535c012800900c21b0c04e8615000e0aa4079802500120184018809d000e048485893f90f8221d43ec92070d86153411082f720ba164c2dd8253041104860798031004a027416d822120b903ce012800900c21b0c2a6809d000e00040109347085a0d02030c031001200940038001013a1edc110806105b6535c837406180c24d1c216809d0012001c00080212aa90186004809d000e018407993f90f8a1fe424340f3813a002430a8025000e0aa417987ac80c31edc04e8009000201840034053804a02743db82db0442417a018c7b70242001c04e8001004a0024029828f0c6200c4030d4d7234d) (q (ReplayFast.packedGroup 6 0xcec84587e708f21f248479477084e0d42024c05713420ce466f8af703720d04a798117161e15cc1c8838507160e245eb84ff1cd2425484590890b96012402583690a9e17da1c4c33905762b9c334931923e24e1c6d7826114322bbc3df8b1286a34c64573434d8c7a02321a0c3390b160fe458683411626015c4d081bb0e56138429188590fda0ce43a192b915ee0d3434c866928d629fc4418ae6869b0ae4a35917286830ce42c58057022e2af219cc3392d4a2bda19cc33906820fe4586434180ae0cc41a68339162251ac8b98d2b1626138c26584910e7a28645858b092b764c442de925a8673015cb5294f315ee2c4408b833906a22c341c48b03068234ac24884c716121384a178b13063e500a1c4cb0f06a22c34b528af716221f4453f4381857256da1a8c34d161e5a9457b8057134206b41f68b0286732c3c02b834d1432045c5888a7f0aee0d4419c8b1286a3015c4d08b0f2d4a2bdc5eb8b03120e1fac42a8351098e4d241f68b0c86a3015c4d08b0f2d4a2bdc5eb8b03120e1fa444087e7112a53cc588872f25c62c342fc84910dfe2c24342942f0c5a4bea19cd6a515ee2c3c02b833913410d36b528af706832c441608a7e867f0c6cacb82170d290cbe17b896a865b0bd445e432b803a107469243298e5251d213ac26504e90b3e18082ce806300c43d14307806210a2004c0310011034601880d085f300c46d5403f806200fa17bc03119b50b9e018858480e300c403842e58062284a171c0310c910b5e0188896813300c404c42cd806237a2165c03109150b0e01895e081b300c406c42b58062478a14fc03123f90a6e0189374851700c49aa4289806249e213ac0312479099e018851884cb00c460e4039806200e2131c0311751094e0188922846f00c4391423380621c8210ec0312435086e018870a841b00c4379420980621a1a0fcc0310a1d07d6018847a835f00c40d741f1a89a1044b4a41ef97862f445ba891114b107a601882410b05076e01885a483ab03fc69a41ad837209742e6809511ca241a0d5d0a51dda0f1c84c41a9a82a0ce453d41a78442089c34a41998bba1a3c2c3821b2b09065e18380848283192c2a2412b806206fc6b24121803212da07bc4e5059902de3a48606811b000404680b72876015c07b8197245e0ffa07bc08d01ee1a4cb4f40f78242023402c80f70422190a07bc031023e048c07c925700e25a7a05bc0310242072c046805928e6090c1089354813f040c974408d8256027c1498001013e023413f8198813f027c09080b70506545c02c9256816f04bc046800129a61a5c07b809f0242520c0cc966504d202dc238814102f3015c08b822e81ef027c0908057070e0004a41808d025e066c110819927fe1a5ca69947d2cca022ca5e826900ce59f48f28a07016e508c3888af52b3211d204fc057022e027a079c0ff28f9027e090800117120234079812f00ae0e1ca4180590d2e534c04f83ff01422d7c34d81a9014b08bca6e8540814300c402b81bf0141027e018805900ae072c1f6809f014351f40cd811f127201c4117409f8062072ca41805716be189437881650db20dc40cd87a3273212bc05b408d81e60004090812f00ae011c14c82952d4a2e2405280f7011a51f4539893d022e0fb4ac3862500f20884b9980b30efa22142d88b5f03d225ba046c12100ae00040798299052a5a9404f80a501ee0e1c5c4812f008e51f4539893d145a045c1ff894701420cfc5dd808d00f24ec41f540a1898e518479d80a1011504a604a8093142e19ac59f40f782420e1c0908057000203cc14c96a5050a0abc04f86550ca2045c0528295171204bc023817925d2072c617937925c623641f6891d01b6069c263806901ee26dc1ec812921265df410e417980ae00040798299013e029414a812f28fa05e41ff41a7855e04bc0d583d9034d06ae0978dc7144e3b940fc90b108963e3a0bcc117128e05e42a081a9a5a2022a0bcd6a92e6611ba07bc12f201902960528121013e1c3c38886b30ace1512052c285052a545c48e82990002029485e409f82420004142829517125a9414c80f3025e186c30e86470c9a192c07b809f2b5204f602c8c7a813f5a94481809e81ef0884173809f037e4bcc07b842e81e700040908057257204f40cd822b2d8a521c9cc838707f25b941f78179052a0a144a680f3035214fc30e864d24ca0f64a9591288353015c49485710a8a190469a8e6c82f304f41158121290e015c1c3940b00025b949cc96c50442066c95c812f03325994a6980b7298611c447c929b044e593209ec001025e04f4079817903320a545c481a702420abc95c812f00ae01641fc811702aa5b1498b894d045e289c1f783d90cc20ed428484592449069e84990891dd63e0c83a854b02b2032c3a34199825e2194b184179855e4ae414c94d30d2e040c05b40f3800204bc2168179053253c414c8697025e534c95c829301fe2e240798b5f2e92142a0bcc12f02f2066430e900c833310b402b9751022e25920bcc12f10ca557a09ec2830242016414292b9000204bc02b94d30d2e09fc08b8b89129a08bc0aa8b5f042a35a2097c00102420e34097812114da05e40cc81f1205a04f41e38ee8833304bc09e812114da57ea0bcd15303e240d209ec121025e015c115819b02f207c489b91532c763ed489b83b9027a) (ReplayFast.packedGroup 6 0x54072802926a600fc1c88e0d1be60ee46f080d12e6508de17d831718a608dc616802908aa00fc636840d07222fe2206c45507eb14542888a5f26cd08de17d823718c60bec1fa829318990fd618b843d2e4e209444482fb002a31cc2a69238846f0bec149823707ea317211bc2fb189a116c2898511095a091c4f594b52c5a30dc8e18c41046e0b6c2928b5687eb0bec00a83b918e50de602d9732869f145c288845108222e6a19ac5170a2a55ba199c3c1078e369217dc015069e0cd46db802705f6374400a8317089208a49018e0d0fe20e443a98332866b005418b851506fe0e2c1c68dd11c1a308c2a48335000235e21a7c3170a2a14441bc837f07160e34a5f81d3069e19f424a882f0ea652e41e483f4869f145c28a8dcd183e00bc1b3880310665c541a741d38a2e145420688030826074c6e644138a2a144433e94b9092a5c7c6e2440d8a2a144441488332e4e125433e8df287eb026c6e44379862e145c28a837907220e141e38c0b1b3e00bc1b3880310660f046d283b5085a113421984452e82326c6d48dad18324b6c29f8596876b1454288849686f30de41e38db086f30c5c1bc802704510de618b85150a220de460583871b3e52e433e8803106612721bcc31706f21454288867d093a20dc3b991f71a290de61008d14869f14542889743092d0d1e1bf83851b610cce1be8c2285f700541c2831305f60f1c706431388920c5a17dc317004e00fa14ec3c71bed08a6224803e83a70d9c0178c1e831f33ccb958da4813330cc1b3403f8a2a14441da40158456005401f859b06fe0e3408b83f107f654342288413091100fe00a831704560e3428b85130a22045c1f8837f07f654348e48bab08a24bbc26285a12dbe106c4928b9b176e2ed200ac0150132063c18b81d3053a0bec01383bb007e37846b581ff01bf19fc2a89203252a1fcc2988868807f0d1c17d81d3062e02641148027053a005428a85110b36037c01f8d8f0cfe12544f1920281bf35d42018d6707be0eb425693531ae100fe1a383170132074c17d8551053a063c19980df007e37ccb938613104a318201fc03f08b60de465740df8b360d1c18b809905f60a7400a818f03fe19fc06f8313069e371425685ff07590d3eb938613104a344a189c3df075a1a5c189434785f6074c0c78317013208a41dd83c5053a00546c48dff1ae6377419981ff0cfe166c06f8dc907be0eb418991470d161712189c5170a222e7c5da955b16d50bee1148317031e026400a8d631b020ccc14e8db10cfe07fc28985110d2e2b6c56a8ab12ab62b0a14ec22b01320a720e9c09904560a740e942c58826517a14ec5170a26144408b805b07e20e141fd950d08a22e6c7988baa83a708ac00a8c47062e145c2888c6d0cfe045c1f883fb0d2e2ed206fd21f2971026600a818f062e08ac224840d18a610b46b182291b020ccc0e981530102145c11180990a1a142c1a393ff127a0fd459f40998a2e144c2e080df01320c4c5b283f51389026628a8511138e02645be41d3862e063c2248d63081a074c2198da883a7088c67981d3085a08a46c08333007e470c6d2834f2e56165440988110f661f343e382fb113e2f6443b86330c5e18d41188ccb1a8e1e5c6608553053a0b149cb81fd1815103618b84492e5d0bee3ef82291b020ccc17d418f831e045a201d20307af4904a5c43b599ea480a1bcc6810a2a14440ac83d7093108ee42484ee831f08ac1148c3b044633a42d583791a465cac2ca881310161ecc3ff8bbf07fa145c0c786f90a2a14441fd83f117660eec11d8d15248e0dfc68d43799a1e0ff428b85110b3632fc5f688eb07f60fc464e8a4b2b862d9a1b5cf5d155a093457d422dae2e0334116431786d6385c3b0836b1c2e145c28985110446045c11485ff07f636645d593ff169a0de42cd8cbf17da237418b8b6686f30dac70b811707f617fc228822b18f2088c6f583bb077e36f4703837f013612121b5c37906d60e1c613436b86f20dfc6de840306f20ed46f5837f1b7a52ec1b543b586f20ee41bf8dbc86f30de46ea412f8a8e04bca6d437986f2309c1c68dbd076a100e1e38c78876b0de461380bd033604d41da87f10ea652e41c88e10876b00a42a7835f07720f0c216843f1bd6381c1838dfa86f30ed463c840307720de46f544038a2e145401783670ea6219c6de838b1c2215549e08d38876b0f1c6de838b1c22446469c437d8a2e1454b87437986b601ac11083c31c0e0dac61380bd0336022c09a80d102a600a46fd843f019a5d34b8b436b9a720f0c7038d050a9e01aca2e83b5011602ac1fe937b017e0dac6ea83df02ba12d429c82890072246c1be436b8046145c28a802f29fa0d9c70888070ec61dcc1b5804f19c607f41bc8d7c876b0d6c0a98177026a034437b8dfa8767207441c83dd0df612a21d8c059127234d21d0c07b2ad50e2618c80a08343004c0d04369837e4bcc79640a18142043a1a9c35307820f1c219918e81430da402c8057022e049c0504369800251f21a8c1b9272505f647e821102f90d0608f812a82fb24740d7410f81fe5d5c08792a1037e0c6447a817c8673044caa0926c85a7015c29e404b85a65aba024c33905aa29fc1a08b0f0672337c57b873700ae53cc024808d0d2e075caa9811b00960aec57382852631012e584805713420ce466f8af70372))))) (q (q (q (ReplayFast.packedGroup 6 0x144c2888bab03860f1c0a284ad09f213ec5cd80ed2e8e32d20a2c5170a22144c5d5814502ee056c0e0876107fd070e28985110a2e2eac0bb80cf006a0eec0e18ca309f2112c5cd41c3819e00d41dd83c51bb905fe067803507760f1c08b8de682db110c6b9413f8fde1c1c09f415b819e00d41e383c51c05056604089ec827f1c140f840cf819e05fc1f881171b6e00d4067817702da05640ad817f07de070c2898511027e13e42818be70b6e2f8a09fc035019e05dc0b6815902b605fc1f781c30666144c288813f17822f2427d95f6827f00d40678177193605b40ac815b02fe070c1b7801504f610d42828da90dca04fc9d241c3819e05b40bf803502ee056400a8dad1b224a341bd8619077e3694b9683c91b6d05fe0ad803502ee033c0b681591936015c28885170a262eac1ff87611b6e0f241998dad095a13e46d484351735056e01a8177019e05b40ac85170a260fb41fc9379113a36dc1538bad0b6e2ec20accc9b02fe0fb41fd83f90a2e144c0ac8a49149a045c6db83c90b6e36b42798a5082b3005428b815b02b202046d68d8113a61b9408b973513a905fe00a85170a2614440bf8bab1496056c0ac8dad1b021b9428684112e4236a20bfc3ef002a144c288817f14ce29ac2ff8db707920ccc2db8dad07c20e942598a6f0db60a7a0bfc3ef07e20054288815b02b202046d68d8113de1b942ff973513e505b601a85150a2205b40bf8a6108a20fc404089e482ff145c28a83fb07da291c04089ce82db033c28b85130a2a05b40bf83ed09ea2e8a0bfc5130a2a14445ea845109f60fc41f78bdf022e5cd45ed416d819e05dc6d681c3030a0fec1f681c5022e05b40bf42a789ea05140e2817e84f7005421a8da90c3a12b41998db729da251c18e96de8387131c0c282ed006a1c0428985150a222f54228814507920fbc1f8817f17b627940e1930916f9033e0bb8015006a0e341bf838b268e10b422e80cf17f6303c60b971d031d033e067805b04775c846e240cf803e00542898515193e32bc653833d019e14b46458a93046f09f46484229888e016a067c5170a26033ca8c81d386fe327a030c37d00c1063ea5c837d183d00d601a8177185905ee2959753105d05de14c80148073185c067840e806b00e401a8c5282e7152c1af4039807210b400a845d18c60334b8b882d0f160e345fc802101e100e601a934718a500d6225803518a600e45fc838718ae0e44636816b87ae4d0a01fc6370a4a07d201cc03518a61454288805b18ae125c41987f711620e146364035871a0dfc5fc805b18ad005601a934705f6005401a8317085a0dfc62b971b00b631b41c78bf8802b00d4a5f8035268e00d401f845702d600e401a837f062e54f4418888b0cfa20cc436971b002a37246e88d5500022cf46b34039862e00d401f845702d65c6c33e8039002a0c5c2898511181e37246e880bd0d820ef46e097330c76054c11d889082d700d41c5837f1b9a016c1c68c1e80b714542888f9b06f900fe01f8047006a0e2c18b837f03a500fe01a803f071a305a01fc035062e5c9c4128889071a0c5c309803f006a0e2c60f954d17f500fe01a838d07160c5c1bf9347085a117c0e9403986fe00d618b8039006a5cbc18980358072016c0bd803f033600e402d8035062e103400a815799560f0c65a405b807e00e417d8015062e144c2888c531b6e36b436083bd1b4a01ac02d884502ad016e17d8c53062e00546db80391b5a0ef46d2806b0d8200fc289851100b6055e0ab84ee80b70bec629803f109222440cd83170ea600546db80391b5a0ef46d286c1006a145c28985111936016c6cf83df08ea2e6c5cc83a71741016e28b8515005e0e6a01ac03f00720bec00a8317006a314c6db8dad18161b0402d83bd1b4a5ccc0b58227030105ae289851102a605ac0b984ef041221143fe882501a25c9c4b58da880b700d401c8236806b0c5c224805a806700d4019843880b7016c01f803902ee306c0c7819b1955063e01c831700520e1c6e48403072237fa0bbc015031e0f0c6118177062e00a4114418f807e016c00a83c3033632d20bbc3911c1902260cd8cae80b700e40bd403f807205dc01f805b002a022202dc2fb00b62fe20bbc177031e326c15380151b6e0c5c01c8dad0d82153413d8891106a0ed219ac0011ac509ee31f863b0c2a1a0413d42a78072063c11bd72f062d063e1fa8316811302f4044417b85f6005463983c318cd05de07280390a2e1444969847507f60fc45cd408998360f0c611403f85f6314c05e8c0a8073015c18b803f0112326c2268039002a36dc11b8221044e022c6798d8100d603441c186c3101e351c43c863b0d025cc2068c06b00d2063a044c66f046d01861c88c0a807300fc18b80151b6e153411b851302ee05ec64d8d81089a1b0c01c8da9054e5d9a01cc03f062e08dc0bd8d8102ee326c00a8db702a6088467980611a8e021c044816f02ea03440708da5003a5cac01d80391016332c6cf87ff0669057665a83b9194500fe02b803e8083008c0148bfa807f0c5c01f801507ea308c1dc83170aa2112404c803f07ea303c11b85170a22304c3dc83df02ba49dc29c95d300822d045cd43f588920fd204cc5170a2a144424b882f10661d4c3fb8098807f08dc05e819b007e0c5c2248387193e5c6c1c88cae807f0c5c2248237017a) (ReplayFast.packedGroup 6 0x108c0348fad0726180430483ef031e0f1c1dc83c306be3b447d78fb30fe201ac068922924ee20942d684ad05563ec46498f9480d30f1c0348ed083233eb40078fb0831f10b49a38fab078e0ee41e18ed11f5e3ecc18388ba8317076445786ff054504563b0931681fb013418c81e10bba03541d5895d2442045407e826b019e38020c1c7390e56503a0bfc6d10db607d20bdc3fd022e162c269405ba83e016a0bbc081012a0d420b6d0b3243a42aa0b5c1030f3d05760c984a681e70c64079415b86d633e44c9415983920444646415783ce02320a8c01312a905162708ad081db0c04138808281d7162c3b0893081af2c142238f8680d300041f7837f070e00f498f80d700ca01a49ae811a81af0ff404583ef06fe0e1c01e838526424c7cb50947881a307d435882c2819f060c04140bfa0f242b4804818b215102ee4dd8560814359fc12b824e813311cc0f5400380064852044c003250101f6001949080c3000c0c8405b80061e62028c00310c1013618f80a080833e1c7c483b91f2100e66ae943e806b4d6c48c4033822204aa00ac2a50c79000e02d8015070a000a00ac039006a00cc00a844b0a2a144460f8d751a5e07f424b88370f161dcc64b8050807300cc00a844b005214542888a5f02e500d61c38003800600cc00a844b00521454288849710661fdc1af854f00c2374200ac0330006005401a8d9f268e117411d403586fe00ccb908da9068e039401a80150082034401c8da507be49dc2568dad088e0d3c1fd82952ec2022a020c5150a2201044074039ae5600e467940419066127434183348073088401a4033800600cc0bb81d3193500ce0bb8033000600d400a8c9f007202fc05d820d07f60104216815914525ec42588481051101061f8834f2e5100e60198015022e32d402084c708b200e2020c11702ad00e61dc804c8067000c0bb8c9f070e05dc0208ca70a2a144421884970a2614544178833104a1fdc6818406800b015c5b84003800600e41b18393000600d40028033017a0222002c035017a0014a5c875310ce1554019805b00fa324434192b303fe321a02dc28f002900ce00285170a2a1444225849702f60262002c0030072001401a80151b5236c4a5c8801101a00cc22c83071b4a5cac1108cf2806700e46d68033181608a40bb8c9a806700e40018db129722004406803501a200146d480bd0116016c64d803312d5016e01c80031b6252e440188330a2a144422384968007000c01c83910f6e308c6db805700fa32d4225805a80fb066c01a40038722000a026c03519460c1c65540038072000c216804d00b6302a026c54f078610b40028015009a01041af87f10ea60df460b84591835013600a846708c237ba001c5ab002a00e400280350a2e144c0678da918161874017837d100e20043c58773101a034406b8dad060e36942c8972b074633cc001800d03b6337436886db043615140768c9b01d601340a982e5015652f403e82b12729035e01c803506fa200440680d1000a36a42d584c704520ef464d8da528ba005430e83632592498c25c81f919ba0a5ca019470819f00141dc80cf0786035a067c3b90a9e16ac002803506fa1d4c3f883c3019e37646f7950b00d6329c076c0572a05033e076856506fa1d4c3f88015006a18742a2950b019e0c1c14c815c819f005430e80351bba32ac03585a32592498c067832b097602fc13240ed80460df43a987f106be201c3b98035002a0514a858151060e03b20a8c37d0ea61fc4a8588070ee600540ae8cd1052205446b5414586fa1d4c3f888070ee6001400a8cd32a16054465382911ae103b66558cd7052205440b640d7806a305c60d83071825033e06b851d011501f66658c0b002a00f468a829103e6014464d4061845600d201cc38d002a00149a3842d08ba016c60b4005800a0054076842d086a01f40308039019d03b600280ed104e1ffc0a2805b181652e41c88db0828b03b441387ff07160e340c74061904e1ffc0028015241a52e40308db081db001428b85130a2a5c5c01c8409080e002c298836d100620cc00a85150a22125407681451936322c1c58caf0d0608da0a2c01508d20a1c6a340ed802a01f4067c287241a351a03ed3471935001628b85130a2a10c40678409080e001403e40cf8a2e145441388290ffe1fdc1b283670a5630ca03ec00b0a5a17dc1b34035802a03b40a2807d0a4e056c067803507f6045c14e807d07f6045c0bb80cf006a5c841e38cb482b712b442e82d682b3112c2218caa81db00d406783bb078e379c44e807d8a261444076807d14ce145c5d5803507e2056203ec03500fa020406783c7028a03b40bb835b0a2a144402b815b13ca045c1b7817f196a12b41d29747058a276a03ec0ed0a2e1444525807d07e225f203ec035019e144407683c70a2e292c470851514c205140bb802706b60d2c055807d02fe045c1b784ad196a37dc6e89747045a05ac0178e0d0722308a0adc5170a22292c04089d0828b015c08b815a81db05dcbdb80ed0bfe05dc06780350a2614440a283c7196a0704281844b17810706b9485110a2614545ea80150a0a1164bf2414581da0fc40bf84fb09f203b41f784c7006a033c1ef84ad078e05dc067835b002a18b438086fd0df2144465a8dd12e8e05ac5e48bcd0be24a6436440ed82ee033c1ad80350a2e)) (q (ReplayFast.packedGroup 6 0xbd40a9813b015652343c687cf1072245c55b80a70bce4d6c9d18207279d0a9e02b95c5155e0bd44ca8227054e2a7cbbd855921410a9e04082f50e5a06cc2e882250f1a18b43e7819b054d062602b89950102571455782f50e5a06cc0c48ad309e23d5c113917e86171ce40da833100ae26549bb85230ab2213c48a878f11b62a7a152c2a524f902ae0558559155e1cb40a6974e85f7131c176937685cb013451b42e38cc618aa16bd5d50bf50a6e388870505350b2e44382e2841b08fca4941af835e08344b142c7a2aa0b1634b80a085871edc0b241dd83ba3d62155cf451ea508ee0d980810475073e160857711860cec37f889a830304140c0414d8712015c16282ab029a131c1618a1109aa073c50442c3858a0aac27684d705862b5a162c2ab09ce28142768ac485870aac0a684c7058628440e7c1cf12e228040dc9707039602dc506825d020635442f488ed07da280a161c2ab029a571415584ed133205342638ab32e0e072c05b81031aa22b8499e81ad07da2aea158c1172d790aae18d82b105560b0c26384e9157e015c4ec42c38556282c158c4c725c50aae26386b709c64e0c29082ab0f6e195497d93c31ab10aae35487b70f750a9e9d98082854b558c9c542a38e561914a2a429d857203fc1ba41f983f24c0a14bc4ed11460bd4a0c42918d0602820c0c319030107664c581d913390a1e07f8368837b06f40dd89ca84e342c47c390b52012303483c415f8e76057a10bc291270d07b607f8acc8013199400441cd8b820ac20dbc4d70809035600080d4833b0c6c51241998a7607b429f861f2601036e205865681a70c6446740b3985e305422c8a290842036a050c0a115b65714069827301a602cc1c482708167028456d83fb01422b6c0cc82ed01a62b7c4cb811711b22b54059878d103a252c0ce40b381422b6c9bc8a0f03320bb4558811711b22b5409d82ef154250042639685132e1aac0698adf02c203941f680b312a22ae20cccab101422b6c9bc80d315be06644cb9685291e06761f68ab8833302841fd8ada81674b1c0598a85008e4a84b4740d381420fe456d40a18712283c0698ae301422a840cc8adf0d420bcc0db827a83330e2450780a1154204e40698ae305e61cac1fe9191132d0286000819901a60e24050899707fa09c417f81cc81432a140698ae30712283c496809315be5154a9f80a08333034c57183890a424d8450793d1156209c417a83fd132e06649bb40d38712283c29080d311aa085c1848057132e0a1c14b8ab1053a2fac6fa81370326067456a869121e234ac427885305721e3c8ff8f5302c2011c958429d81a6015c56f899707125a5c507429780ae265c10b80d315be0e2450793d12d2d0a1e52996d084fb0a44aec42178712283c10b8ac309be2a840698adf036e4a4c427878f00ae5a1465b88091561085e55080d315be085c5589297132e0e24507892d09c62a1477f884d2d5e20e4163828715aa4e7496a83951572099668e943a842f0e24507813905de099429080d311aa0e248c88a0e81a70e2450783fd132e4ae45588739053a034c32a835881a74ae4558829715420d6439e85212bca252418d86ab068a4c441658217054609f406942978712283c39c83fd052e265a151c13d2ce50a76550829785de0a2209ec13d10bd0a46338833e851304e48c842878d5213dc188427b89c257ca139c0572da1067e3959638833302acb688117041e4d740cf83012d1e4f5c0cc96c484e32b8c507827307f609c2139d5a115bd09c656f8a0f15622b8c56d970904cb015c4cb424f8e7617645fb423b8b6e0ca211bc44b000d07c62a581f0821304249a4422d93122a5c12e8a9e8453079c121421b8ef6513caa941f986360c2a0fac3190105048e06e88be823f1c5c23f83ea80e303e4091811f00e210ba0f9c919298100b6016936883e314d4a13817281f70bdc07d41e1897e17cc51e41d388e2559404140d583c2035205ec19f11fa4e4405e41c5a60601a49ca403f87da00fa0e1d09d21320ee4852419190ae4e3c1d7969d2f5e06ba09fc4f1027d026604c808c828b28e40a28ad6831f01ec8ea417ba3320922017d535155200ba0aac91f198103f608180d1800204c205ec273010501a6304876107220e2c01e83f907de161c0bd8069269e04c453193e902064d7414982990d5a48a445940698bba0ff46f88221011603f42d6404f871600f2017c99713960aec4d9401f86820552003c04f1f6e007c0038fab07164d1c04d802f1f69013e7c1801f000e3eac2638a6d1c720e2c9a38fb508c633dc1bf8201026a1d7c7d6402f88c60dfc0c88134800f001c7db8a6d0261001e02796331c7200bc7da80d10fe61d5c00f83c71da2153c7c1884b2bda0ee47b08fad04423ebc1ef8cbd000d00be02796331c72007c1e38ed10772063c7d7945d00d6436c06887f10fee1d4c43c83851f5a00bca7180690b1a089c33b81f91f522e9409a406980d2013e1e38ed1017a007c1dc8faf00d65ccc46b947c803f3e0c0e18ed11f6607140e981c31da229b41c58e3906fe4d1c7da801f015a3eb4100802f14d2013c23c87731f6221c422e8baf0269074e0e18ed11f660f147d541c587923eda0e1cfb307aa3eac0e183d51f563ecc2ff94ef076e3eba0e1c3c31f6d070609097b281a3153c0c7835e80d30d6cb19854f007a) (q (ReplayFast.packedGroup 6 0x15c792831f02d20e34143973282d305a4792431f8f6e01ec8c142c5878e457a0b4c16922bd066e9a5917c82ef44f4162416980f2066c8c28057063e0f0c8be807b00d6540c02f854f02ee45e4066843f02d10c7e3db918283373c940cd822b2305066e02b8221033601ec1e1806b22fa022c86d945900ae01ac045815300be11542a8831f07c60b3448f87ad0e8e43a40668cc122f10c7e0a9805f005249dc25084ad063e45e219fc7b70ea90cf6556941d15550cd69ff94590a110cce2b982b90d06555c050432b93164ddc4c9432981aa229a18fc43f019a551c3a3431d8102505a15bc6a1056d0c5e27286ca862b51cc91043138892127a0fbce73202607dc14690968623123402442b185aa0f54158838f20164d1a185c04d1481008e011835e860f141c3a0850c8607131c042427b95661a8413d42ff8b6e2e5217ec00121290ace6d1835323a50ac69068696854f17bc03942a385664c2c628940318ed000e33c867b0cfe000a14bc29718aa384c14bc243114e565c443426b84d63142137d37328864d22127c697011a090c53880a0843b146c7fa41ef8f6e2d6a0e4c50d0d4d06de4a986ee835f1cc434288510a45065e04a85cd24d64e320c5ca01049a25da0bbc459060d05b633492ba82cf0c24a004151a5d64a9a057c16d015e2ef40858151179e01cc15f817717a2059c169838914b22dd493e87e70f92015c4ee87e324e6062c02487eb0f26065cbbd85d116a1065e0bb816705a60e2452c805713ba02040f74167ab8a02bc5de8151032e2f3a057d6a5071229640bb8bd1015e2f242728151179e01cc0b682bf16ea0b4c69540af82a22f3c0bb8bd10e4e0e2452c805713ba072cae28b7505a606bc17a927d0fd61e4c0408e1502ce063407280af008e52220b6d6a5166a05445e7817717a21c9c1c48a5916ea0b4c0d7816d2cae07bc6ef8b5082db0e2452c805702d906be1c484ed14b105de0a8880916ea0b4c5e7838914b201cc160817726762f220bbc07305821ccc1c48a5900ae27741f68177173905460d78bc902a20e2452c805709c606dc5ba93771a560bd415c819d17a106de0d78bc902a20e2452c805713ba5dd440482ed05462f420d7c15100ae27741c48a5903665c1c1f684c7173a025404080b50ef247fc3c787e9035e03ec5e841af80ae27741c48a5903665e3493e8b5105fa2dd20d3c4e30311065e2488bc8831306ec468418782265d120b6c08113b9058e040829682a3337c1694145857203ca096d35b0091045e3398488803f016400f40fb80ae0b540ce40e381fe5d62036c06d00ea0faa06bc10d01c502ae04680a081532c1406b90ae810b02141ab40a38a1a03ecb9140858bc205b2039c07307122832039c0731582021456580a3091e0282051c085159601cc56080a3091a2b62051c0a305725714b8380851596015c4ca83ed2dda2adc5488095021602a40ce8ae08153015c4ca8081155e0c8426381b302a601cc35c872d05ea142c9d380a900b5028eae28aaf2e0e072c0428057132a06cc0a9807315820b541f68ab7012a020434980a315c2142c39682f5052e4e9c054c1390ab25dec54f40a398921944acd842507162332042c0850396028c33382d50671028e04295c50396044c03980a101460ae4b2f8c2f1c12565c3398cf12462054462a81ae814702a402b8995010a571455780a315c201cc56084eb05ea228c3f587930102059a054c057132a06cc04295c5155e028c5708073158213ac31980ab15a60bd40e5811301ca30bc09682b9278e1a743508a9f029e087410483ed2cfa5dec05440ab85ea1cb434f8163278e039415c8c2e814702140e580731582015c4ca8c4915a602041f68ab7012a06dc22584aa810b02145708ad900e62b04249893b0141021656c872b00e62b0426f811300ae26540d9849301425d14b8888c7156e0d8c04a8dcf27ba175454f8a830602560c1078c59010901ce0c48ad901560284039849115960724a4b82d100e7028c0398ae1155e0bd40c48ad909ca4ddc0c48ad9014601cc5708057022e512c02b8559155e028c055807315c2062456c899510b24ebc3f68a9f11460b3c0d3965e814728340df80ff00e6062418c8ab5119e051405182b91a69028e1878aaf00e62b840c48ad900ae493c8b982f10ab22a7c0cb92f7060609bc0519478815701cc5708057132a062456c81bb029a067c42788590f1e1fb40c38a0d0ba22a7c66f8aaf015649f4569977b0ab1081617f9774830f062456c807315c24b7455780ff037e2a2454f82f1200a0ae4564407383122b640c38aaf0e72015c4ca807305da0c7c18482a71419061e18a807380e6061c102407383122b64102864f0a06015c50684f715a604ec158831500e6093a158ca0d00ae2654557873923220bb4b4586ab00e63d0a102c057132a062456c81bb11aa01345068809155e0ac4263830b0a465a2c42988590102085c8ff87ed2cbe4b1c925820515050ac632a805705610a9e1448a9e831305341c482dd03122832102c15300ae265448a82048313571402b80ab15a613c408b8ae12b8a02ac56982a7031216e402b8995010210b477a85592ef6015c4ca80811dea15645578ae105ea3c8c39681b3153e04e42e8871d044a0a5c3c68791040e1f3c8ff935b05c20a4c55b8edd012a52c401080b08157015c4ca8aaf15c2) (ReplayFast.packedGroup 6 0x2dc540803901420fac0dd819f10b21fb457683ef01ee27ec02881bf01fe0b2453b8ccf09260bc40248a7903024cd453a81a105cd03de08381b114f602dc54083eb0072028402893dd01ee29e415c8377270e09a438782e9047e217a083c1b715d902de028929f027d014601c82ed016e02840f4822302a604e4028832307d606cc186831b15da29ec0d8873303162a041f98a7d012a26c40a6816300b6089415c81070c66027c024418b816e0144186831b03620fac11193dd03d1014618681e90446062c028825106360792111c0b7061a0c640f141e9861a02dc18081a4831702dc028825500e64ae40c593dd02b5062e05b805104aa0fe40394051807202dc05082ed061a0c64180831b03c60f140d281b10e661a840c5836700a206d439987e311420c5c19b418b861a04fe1fc8aec80a300e405087cf00a20b8432c865d04c256741eb40b7861a102418c8301063602dc09f8257142a079457593dd03d104fe05b831b06020c6420482ed00720e9c1c7839b07e20d6416088a3036a1fac3f288550fc2223c15b8049031604fc9ec815a827f0fcc09f837d122e0ed20c5c03906b20d9424883f9070502de18d830106320bb401c824b049a07940c583bb053a1c9c11181d10cb6014445082b7080e02dc248815a816f0934125840907e60dec05b88a904d5088e1258039049a0a7418d81e50e4e0c041dd831903160bb400081d9081e0adc45080510cba5bac1a941d9822600e404f810302b633c408d8131083a00bc1a9838703b23cc4284901e83f312440f4c3f902b5014635083270f9e014411a93cc83c727ec500825107a906c65598a8704a20d5a0d2ca9714f209441db403981d600e466f8aec8073000401c415f8426255a099c169084a0a9c5fa4043886a01ca01cc133254e00e49ad943b034a010c10981e32001010e09981a5007250ec9ad821303d21c940af83ed041e081c66f80eb1a3a1dec4638043071a32fc0798c7f0ca62f740d8841883d300248004039834a04ccaa792a700721d148df800924c2084c8004039a8e603ac0798133254e553c66f81a50c5a09249d19221040e084c0af8039118e010c55387250ca60b4c21d841f085201cc11682a10ece10d20d8c2d3085210ec039822d054210d42f795d080870ac41c94039870e4c7c3bd80430262199c01c41a58d2e04ce0f680eb048615940d280d50ef658bc91592d70426255c0f49481044607e41078207201603ac66f82d3026204cc07281b10879090e0d282130681069621f82972e7d02f61218927034a02f221fc2930cde05e221ec43908770cac246831f88760c7c12c836a8877095c12d8b7e887310a4039822d05421f4c21ac3d504ba2802212c08b040205a2209c5eb03e100e649f801900710d2e0dc834a8657109420997ba80af015c195424f80ae093a0c5c057031510ce02b964e837b015c0de41d980ae0762116c0570459078602b81e082b7015c0ad40c180ae03020f2c05703c900ae02b802a85b3015c16c403b80ae00ea214c057149d109602b88ac833b015c0ce442380ae27a2029c05700a5108602b8978883f015c8ce402f80ae00ba20ec0572d0d106e02b91e6882b015c49e441380ae54ca208c05713ed103e02b946a881b015ca6841d180ae0742205c0570be5102602b96b2880f015cbb6440580ae5e2a201c0572e650ffe02b94bc87fb015c8ef43fb80ae53d21fac0572a290fc602b899a87d7015c4c243d780ae261a1eac05712e10f1602b898a877b015c4dc43bb80ae26d21dbc05713110ed602b89a4874f015c4b9439b80ae26b21c7c05713390e0e02b89a686fb015c4cf437b80ae26fa1bac05713c10db602b89c086d7015c4f3436980ae27221b3c05713250d9602b89a286b3015c4d5435780ae26621a9c057135d0d4602b8976869f015c4bf434b80ae25f21a3c05713e90d1602b89a8863f015c4e142db80ae271a14ec057139509c602b89cc84d7015c4e241f180ae0ffa0e2c1690406022a0cdd60715f905b678883c927b504d6a3684c281eb0b6c83c40df871a017c80390a3210e4264225802903e102aea6980ab000e422483a9457212d02aeb328271015600a40cd8134815702340558f8f201e434c65d9080815707c406f90128137534c34b80aa81170c7c0b68e930116389407a81690792026a0b6c08b1c4a0f1c18f408b82da022c74b80f502d20ee41de8e9301373a6c04d837f19923a6474a800f1d41022e0008e8700ae01ac14e808a82db08ac74f40f582da17ac00080571cd65a9445281c50aca4c0c1c58e9322ca03d429f8213118248842d681a504d503d633b854520021834750965901ea017c3378e24838b00043d281c506830d042af9594868300040ca41c5800256b40ca416d80023a1c73596751d4205b403992d907164c0c74997750892402c169416d8002013c743829d01d61edc74f805707163a4c0e294bd078e3892012d30302da009218fc7b71d3d06de1a0831f036e1b9400080ba86830c7c4a98a8c81331edcb628098863f1edc45541b78f6e0c6c2ba92910f6e0c6c0db40178f6e005a164c2c9058b0444aa842a58f6e521a0efc1b512220a9417a881e83373d7c7c781df1f0105a63db918302d20b140b487b723060c7c1e4819a863f0c7c02f838d1d3a05a41bf91670136107a18fc1690f6e460c1e4917c82d3)))) (q (q (ReplayFast.packedGroup 6 0x5cc341806f0ff61fdc86a86970f1621e4419949b01e203bc31d8313210603140a986b909ca148413f842f219a4294a41804f042a2d3a037c06f071a42ca037cf91050a420c065844b06b64be4987839121a101a685980690cde150479d806f053243549b387f10fee1fcc3a988330eae01ec8648247191d01ee03d90d100020e1484a90b70d024ab203dc0050cfa0744bb49011216e30941ef84771bae07c2037c44908624354bc290c880d3011c068402ba67a1f545a2401982722d0a002c001003200ac03480050f6e47b41c5806f054a06040f28015034a0524adb850d08ca04c2034c7b7000a06640b6914e805700ac2b9811500fe00ac1018290805701fc00c80050f6e17ac034838b00f6077486881fd015a00aa034c0050f6e0e84034854080ff001400c806f0f6e243c2ed406f803200143db8047071a0e4415291ed027e15040ff8332809f14249ff8b5e80330fbc0009229000a1edc04c83ad2d8e0ebcb4e938f2c4a0064037935d002a50cc11b838d05ee4bfc07983f92a7e0e4402787430d2e566c66c82530a1a0a5409a807f1455013ea9f83f9072203cc00a80a30a0e1344027831b033d013e63b804f25a62f145e98b7703be296a051c38701e60fe4023953f02b61424641927f1c120a140a38182813306dc1118099038206dc176829507f203cc95c80592c1a0e440c082a5067e0e1ca05831b00b2011c051818309824ea41978475084d02660e081b7046e0a5495c839100b203cc1fc87b703de12b405188cd0e7a06944868015013244d20f7c00503dd08de0db8223852604c20e0d347071a568a0dbd229000a05e20c1ca8f005e17a40c183ca828f0fe4079807d082a2d7c5168aa305820afcaff93bb041a0abc0e08522826b00143db91308253138c15540eb846e003a002c0eb04460e4411392b90446000407983f907de06dc03c80050cde384c0ae837918fe06049ae82eb098600540a381292141001626392b90446000407983f907de06dc03c87b7071a2dec1bc83f50a1a31fc002850900ce4ffc09a88f904ee0eac00a812907d24a3a094ca2d082a04a40c18188826b33340c0813484470004111422588060212111c66f0261079684a8eeb078242320e0ca23164a2cca0ccc4c702da3c441df9144824b19440f24119871228f2086d0d1216201ec1e383791ded01a60348014801f07ec111800f044219bc3db9139072244dc1c3912f0aaa413c844810d2036049408c410d806e384c00a935d03ce4d6c08892e903e1003e11181fb0f6e44e41c3912f072244dc844801523da07bc086913b001e44cc12384ad006904360e0805905320a1414a8199126e08bc49f9531048e0434bb24223871a07ee112813104463a24337934b03f508d69ad80148447088c112c7b71d21088e1e38e2307723a2c03580f716f507ee71183c91d19063e03d81dd031e0efc8e241f98bbe16a20f4c2d519b107963db81b10dd2256436941e390761eea04ec0950139004e00981cb129d06c60d886510586596a0f0c0010ac107160e293e283bf135c0ef41d983660c720ebc2d106b9074633e81fa83631edc4fe41a58f6e43620cfc7b70ddd064607f93a4831700e413941818f6e5b120b1c59b0321056e4a48f16825304a420a412f8f6e2fda08dc54d29b104662b9812e822f1154707410780720b6207bc0ff259d02ee22a857c816f0e54252407d881612fc1a581e080a35a3478c404f87ce1a0c34091d6807b49440c68188802f06542f29164802b000400a8017049a095403987b7009e521cb6280512e1a0fe40ad803d0e3206c4aeb81a527ba03cc0f1403d809e005400b824d04aa01cc3db8051129a00e400a8017049a0284128805104aa01ccb868a8b0cba1edc02783ef154a05341fc815b03761cc4291884d103a4cb455595b3072a49cc2ea96c5036201f40d29749270a0cd40a793b5040e0854070823d03ae10bcadb94370079013e00a8017049a095403980b72576013a05bc015002e0944028824d04aa01ccb86803907f233c46f6815a802f0144a418017072203dc03c80b7002e2bb405d81b1020e078c20d83f90262056c072926e820f014414340f780a20a1c00b8aed0f6e014411783ef016e02ec20d838b245215ba05dc051017502de00b801500a2092c05b840901ee02ec13840f781e600541258039016e0a7435c840901ee056c0fc849303a2076420340f7816e0fe420440b780a2520a00bc0510072005c05b80a1081a5c3414e40b7802e014405b9483078902de0289483011a554c00a84090f6e521c05b81630e92056ca05849103a102de02880b70d72023420487b701ee1094a4396c52bae0b1420a40f781e60834a49828504d2105489e40b7802e014405b80f708121c6413840f7ae1a5c2c20840b786ae5abc1e24017802a0cc4125801715d9005607b80b7002a023205bc10700020054027c391009d0056028810700025c3401c801506b2046c0fc8364802b000407b8015011a0e4407b8015011a013c0834015816e041c07b80392aa6005495d939502325f7c12b8117288d005608387b701ee0144b6281810e9656049f8970d2ec602640c980150bae004c1ff95e28303041c3db94872aa602dc07b82570072502ca23413faae20e341d040b7816e04fa0b1c7b7131d04fe08392b902b5041eb528aec81ef5a9408381b114f6) (ReplayFast.packedGroup 6 0x2ce00283bc815b001457e40a3800a2da204cc0051629025e002836a811700141b44087800a28fa042c005165d01fe0028b9080f700145c5406f800a2d1a035c005170901a60028b1e80cf00141a34065800a0d12031c0051631017e0028a1c80bb00145bf4053800a2e4a020c00517c100ee0028b20806300145f94029809a1b9437084032812013420180310a72340401486e50dc208ba014c0290da242f4b544031809a1b6c01182330a8a0e941f6965480531b6c011817f0da211cc32a8141009a00a4279852707da07cc156816280530014b1481f0804700141f0962d09e607c200ec7b7004d002e00081c0800708ac113805300060fdc27e80050006089c11580530caa1a6c110804d07ee0ffc5038b7b00ca0fd400584f703620004b57801d0a7655a40f5824e803b19bc041806504ee0074aa992d10019007600280010cde5ba421584710716093a005c00300a608841f289412c41000e337800b00ce089c0018068801b00140f840038442000c00a806700a619bc4a18470800719bc001800b871a0342001c06f0456009c0298221044e19bc0018f8700820f0c03f8f8c8007019c037822b004e014c11082270046000c85a83b900fe430a001c06f0456009c033800b0d86000400e822100a60034043806b004619bc0018030801b2dec0a9842d21121a04105863a8007001481d90ab00c6009c2c98d110d8610b425084f103e20f4c1d18813101e1ff43d9887910e6232c90c863b2e0a0b7c2e7800300190076115802700ce01bc00586c30a9a089c1108053004610b4014805f077201ec03f8d1f003a13e45bd805d06be48ec15493310fe218443d492190002173c0019670803b089c110805300de08ac033800b0046009c03f83b9005219bc00e8087006314244ba80312b3100760028b7b02a605bc0ba83fb023642ec0709565003a246c104803b11cd01fe03590db0806516427c817510ba494c06c82cd0a7e247c13b407ba07a01ac86d840328b2054c27c811b10ba40fc0aa82cc80bf14cc15440238cde11d2006c2792111002e115802700a6088411390a700f605a41c5909900160f0c850400ba07219bc02f842d0722131c84c8d0b00f2022c2a68023022e02ec3f8800d0016031c06487a9243217f404981b300b501ee2b9822700f60e3400081c502ed01ee2b98227116e08ac01390a70cde017c029842d21324cc4b2c80290a6216dc698406f80ce089c034c66f0105019e03380530c9a0a141478221044e08ac3378b7b07fe100c1fa80652a2e230400a96a5073a079cad1839101be055c5514067851e021c0ea40538442089c337805300de019c0268087050a005401c828f017a4da432b8619287e4b5c07b406780de014c110822716f6019c034806f00a600544b68df080d30014142951700f64a7c034407b800a107a033cb7b00ce0fd4201806f268e014c1108227045619bc02f8349012e01ec2858039029501ee002929f11b25ec45b182d280df08ac110805300de01ec02693470806021203dc05300f6026403782210456025c0b7850503da052a03dc07b0cde01fa04cc07b00de19bc1b080a90a0a12b416b407b8132100c002805301460a149a3807b015e01bc11580270442089c03c88f3015a16dc1e18b5501ea40ea051c099009a100a04cc099268e01bc1158027044201e40268303015902669a3806f0456014c1108085810a025e002850d0a0e2f7436881f107ea0ffc91281f9145218744a3829e80f74d1c1158227044201bc84c802700f2070c1e18403009a02b2037c22b044e088403d806f03620e2404c970680df01ec113929f00a60884115866f0712072c0d0806f050a5e4414d8001012e0f640d1406f8cde072c0d08389253e4b8c46c8a0719921eac03781e103860a3c08692cb0d0659c203dc66f00f601fe9a380a880f7014c664822b044219bc1c481cb00de0a3c02c82851c260de4059954316ba079c0f0808d00820e1c22580be80df19bc147813080a719bc037807f044e01ec1c4806f044208ac0298099268e089204cd29f268e100c051850a80a701ec0e58227071208ac337868d06e20fd402986a5022209dc041407b871201bc1108227045601e403d80c10de21a6c0b2934707ea100c1ff83e50386281c04c804881830e24115806f044e0724002807b015e58041c4806f044201e41ba8bcd0182516c0c440c186ea024c04a804926b62e82056c005015e03042db8bcd03e234f409640a3a7ce070a04cc005098e02bc1838a571a7a108203fd3472cc901ee9a3866f2cca01be002806f0442089c115866f0072005400096a5010602f421b83152c42179449b80ed04da107c3bd92d70265010e021800500f628fc12b834e80f7096c12c835080870014021406f800a089c337806f2ec256f49a382d3249a585c0fa406f800a0884034c23503e1013e16a8696804f013c0348e71024e19bc84a8ef9071a42cc013829921aa01ec2a8868100dd01ee0348e71071a42cc027844900f501be90187f710f201ba034c2fd00d2434410182b9009e0a641634069871601a203dc29921a901bea4d82832105013e000804f1ce201a4037837f216d01be0278e7100d201bc1c590d080df3e440278e71212a0084549820329ce5324987876921aa1d4cbb496e12191013e0008391000a42547c8838d2166112c01490d1261e)) (q (ReplayFast.packedGroup 6 0x4d1a016c001000e04c2011d2e30052008c0b2803e8057000c117401180222e5414e807f00562904016941515fd00b60088b95053a01fc0158a4104765dec5a4402b80222e540078b8d037a0a7403f82ff09c236544278853102e220479c8aff005613e4006802d00f20f3c1ca977f23c20dcca3c402d91a600ae03f800f053a00445ca8b8d037a365442988811e722bfc27082ff0e6a2ddc0158b6b005a0e542cc8df916921a84224801a805b2e348f0836f2bb500ae03f800f053a00445ca8b8d037a365442988811e722bfc426881d09c20bfc39a8935126602542e6826f07ba4a14b7783990aaa096c6fc8b490d42006c317863528590046185807f001e2e340158b77053a24b457f977b169203b40078b8d09b60a74040807f037a4a4c42781390e6a494407480e710a647fc40b84a1126a24cc05a8bbb03b2023c04887510fe200b42da85af0022542c1e6402da526213c40b93630b9200441e7402b8f6e13dc6a2400f871229040078b4900fe0a7411d8b9509e64b8a007c14f0d6a003cb4780c6801f01fc0078b95029e1ad414e977b15fe173c04994151e72290443d92730472081cb23400f829e1ad4916873f09e655dc0b3830528f60c242e0862901c248a43768947053e19545144007806600b4027802f051e0a64003802b06aa003a017c033050a00cc147802d0f6e08fc157811127524c0414c80d525d203740078037018a10ba016c00300660a3c3db802d0cee013c14a82991c2600bc08b923701e605740ac823f055e317c08893a92602476c06a81cb01ba00dc21780d700aa0a8ca01841700b228b4341816880b319dc02c82c102e21a0c10e854280ab00a402a40598cee1a0c2488ded1ab205a41778a9a805f00cc14782991c260a54027802d0cee000c1c687b7008e5a9402c80f3005617a40178a8f25d2247403e9517014900be33b802f0e060302027c285006500b601982852d4a00cc14a829900060a3c1c687b701e60574016823f26320444157959726564c2c9d491db25d2048c01b842f009e00a4a01404f96be033c898403787520032016c03305320a3c0ae829501e601640768e1300060e343db8047006e221ca9d94ab0ada15a498891db009e028459c802d07b219545af8071013e24741088077007e44c2016c42d01b600b4971848d151d01c65af8182809f00cc14c828f02ba0a541c694ab23b6016407980030f6e194c07d82cb009e28ac0d5404f80660e345ee80a8806f00cc147829500061edc01b8647001202340ed822e806f00cc14c80a103c20232019c071006e0e340008e1300664934b3280150056565c194811c80670e3401b80710002016470996a501de0e4404d803325d22474088807d295500ce01b838d000601c4000804f2d4a03bc709839129a601643db8bcb16ee009c05792ff00da16dc1ec84c717a600cc9bb827d2595013e1c8804e80e301c421f4037806e01c401b821f01060e34a61847108ea00dc10f8059085e53fc1318219042205640888cf11b76027c0b5813f03a6499c27b80ba806f01d413f87b701d6000407880ab006e083470980bc81570e341c880aa81e30004709801500b202f691082290e2e4ea203ac00302f101b60058f3a808b0ae409880f901ca568c42f87b72d4a043c0018299052603ac1038045002a00e40768043032a0b3c0be802f018206cc34d81cb04b604d2022c2b902620a649a7809b021a092415c81310532026cad182830526217cb52810f008a07dc96c806d01f60ac48868a2b08923942036c3d908920e2c7284045857204c414c809b021a15cc3db80eb000603e4ad1934f2d4a043c039800907b217a401780bd03664c442b1804500da01d49f980f1151e137cb2e40f183960ae43db800907b20284a6980f1056a4d1c15940eb8006323a015d6a501da0054a3987b70072016403e8229076224742179257040e083c02192e9018a04840ca800f005e0304547825b00560c6c4b6869a801f011c3db80eb000e003c97c83912c75048602c801528e601f421780c524ae247497496a5070e011c3db96612dee04840758007001e58ec97c412181da00e401780c1151e096c2e3407d824208440f34057802a51cc349828b02fa079c090400980e600e40798157028201f40ad8735027a194409281b10dae1b7cacd92b5098e0bb4004857304ce015c95f8cd52ace2a9437d85cf14f607341848395074a0cf454b413d829a055c55980f30282056c039835711fe240439a807d0072148c9bb82ed15461d9409e815128a22a1a0a0c15701e65bb40a083ed01f60d5c5678abb152a02540858a1100e62acc39b832106ae00e40da8081274e01841768aa3026e508cad4814682b700e4039807d06ce2ab45058add024a06c426382ed26fe3bcc3f5415780720556039814b8f6e05262db8026828f3cac4b741418396199c19c413fa0160e440f44035aa6200d2002c005063d04d60028438804b00140124133800a066a096c005086502be00280ae80e700140394127800a08b2061c0050185041e0028106823700142144117800a071a08ac00506550436002935e81ef001421140f5800a1332078c0052ad103be00282d281db00140c540df800a35fa06cc0051209034600295ac8197001453940c9800a57c2063c00507f903060028c42817f001498140bd800a163205dc0050e9d) (q (ReplayFast.packedGroup 6 0x2200bc13f0011003e007801181f60022007c2710116007c0044005800a01ec00480390f6e03ec0a48b8e8013001400882db001206cc08c4009800a004408c800500222e34064800f001215dc0108b7305b604543db9305002e2d9c9b2887f110a2254411874d06c63824a05962b0cb21c1c38786850c5a18ccb3d8b8e802f0084002801116e62e3498281530192003c004857705b60454a17836f2c3219643838b2d2c561ed457d91e1072a005c44288990bea1a142db862d171e0c6c0974017810213a43c9877d103602d41e6818d08960582008c00f0042005c008829d16ee2e1c2649349109a207400e95db053a5864704956d16d50076004800f002e00845bb81bd0e6a0a740088b8709924d249ea8aff109a20e440e848d170200744a58b6a803b00445c38021014e50bc01b801d0e0e047c8b6869f0d4654c40c98b9528f62d2200ed42f006e047c20080b6802f008400b849306d9005e0108005002e136c2df84e305c9005e0dd800f001215dc94989f1109e1e3c00b80810042124c17280c2802f0024007857713e2096c66a81bb0e6a00843db818917760634023801709220074249862d01862d845b7810f285e28dc0b282ed1985005e007800904b62eec023873500420ae41c084930262005c51b4029800600bc01189f901be01b400184f7005100be1c581dc8057000c03640299a0200a489683df00560e4c17c8050805754c41c881032f4204c2010c00701f900762bb90f30dfe06ba00bc0e50079003e0078017008e03f200bc00500f601fc00b849100b900660018100802f003c002807f019201ec0898001005e554406080870ce65864a1493870146006400b401b837604a200bc08b012a50a4704923100d60d8c20090f1099e0ecc426400f800a01ec03f8493015d00161c4800f000a004c004881507da0074010801700562e545c3829d00362daa015c02b0b6e17d4442887d0f261df43f0881b111e00cc040803f036602d41e88b65031a1a7cb2181610b6659ba019c37b122e09aa010c00901da046c12d857706f65ae4135401d902a022c0438053014601ac03f808103661c9c04a891702760e5c41e883f108622548ff881910421e540ec80b1079e0f6ca4681fd04021bfc3618684802f021c5218a3500aa28ea007c13f002600141c4850b2e0d00160028113000e0082002c0130f6e005c00280ed001e0524138400f800a003c1f696ed01da005c1c48013001200742db8a4317062db459981b3010202540ec8325021601843bb813924e62d2c9ac977b0265007600280ed003900865a0828d2649001601080170712004c3db83ed000a010c0a48a42800b1cbc0048033002a096c2028107000a0dec276865b0b9a5dec04483ba8067009c2db802a8043005c0e58389002613c496f86e30e4a1c14384801107da0082015c02b04e1008600485770f6e00cc00485770f6e040c6a881a1004248a4261803518fe4a8201ac8b30716063a019c351008628d40cb802700164872010c0090aee00841388405005700fc5b640218b6e13b401391d5002a5bdc122401783960e2400987b70116021c029805d03660204276801709e24b7c38383ed0146025401080cb00de0c8c09c871d00b6081c085802b0502021200bc05d015e005c2478010802f022c1c48087010206cc0e5800900721d14b7683ed010a0b540518325021602540ec80610eee04dc09c927300de4d6435a80ad04ea005a010d3852452210200fc039029500261c48009155a004c5598073078a280411d81a9152e5dec555869f013a0fb4552401b8d3e0272004c14d00422804026801f00362acc03983c52692214c4408f39001200d453d401f878a01cc00d839504de2a94559802114024d24427881700ae0bb429085b7079e01e41f1801e80372acc02c8aab00e21a7c0198073078a4d24429888100ae0bb429087b7037616dc79c800d1fee006c53d80a70bce478428280f70c5a0dbc0e94071804203fc500405995660164004cab30042280403983c52692214c440805705da06ec00485b71e7229ec6fa8a970d4204149b7801a80b300cc0108a0100e61edc00485b71fee13e4b34403380e61484209802114020134072805705da008450081bf25e601cc1e2934910a622045598f3914f6029c48e81a10255007e0c28da70322007c6cd952c80431484006805900e60f144968a7b02a60084555805715460bb43db803307be01c4bf2942f095a500a038d5cb001100ce004867723c20dbc6f6402180b22a5c02b8073078a4d244268839103a0bb43db939d072a008400a802b12962a9413280d5287500864778073078a23c402c8a972692213441c939d2b2604e4427878f00121cbc381803302c20e7c0108091019a0d0a02cc05705da1edc03a802a80af01c43db8073078a06ec0158075152e016403887b70056015c03ac8ef11e20f14039820f14f60534084407186022a5c03983c50376015c02cc04d04f5015e54b8073078a1cd41448a0080ab0154485400981420b54004405582862212027d44b109e223c3c7884d0f9e139435082f305c202e4952826101ca18b41868082807f07643bf9364806f0dbcbf240338102069a017c00703f500b617681b08047002c2a0401380020c6c01682990f6e0594017802d25c6008c293866f0506001c9d4801310be015c2a0402f85ba) (ReplayFast.packedGroup 5 0x141c88001000a00443db8003017e037c068960900120054022800a800b5a94003810f0002001c0988299000a000c3db80eb01f20a4c00780ed0086005489e82ef00260034093400f8382026c1c994af001e086a00ac231002900260bd800880270b3c004400f84820022006c0050086003c12c82ef01650026b5280150012004c3db80270712003400f8005003216dc51083ed160e00fc0d68b2305720072006c0090026001400f801500760e2402f927d05ea0204276925d0fd500260028019002e018c0068009058201a40c3813f06220262004c01700c6001400a933b08d6002402f4017802a1edc01385b7002e001439b8015003e2c740108a2101024cec00d84e304be00f2010c145163a11ac69580490996034c58b4017802a001400f81b9004206c4176937f0fd621540119293002e136c024402383620bb40268015003e286c77984c70249008600f804d000a1cdc3db8019002a00840118a1b1a56131c0154023800a007c0dc8737002a0064026802106761fac3be8793001a1edc040933b1ea602d458d8047031a15dc0e7802900921134222816080430aec1608ae91636287c10b808109c6595c579401f800a006400a80650f6e009c2db839b002601341c183a726760ae4160819d06b100763a28011237e4a9c1a6401980322a04009801f150d006600a8019000a0074050801f150e01344fd814d26ee34ac17782b9057a29e413e8a76803f00540aa4019803220245434019803227ec1f581bb00e6013c0eb8a78803b337c002801d13f6006600a87b7004e01cc0268018803b00740248015065a137c543802d26ed007600e830f003a012c54383eb037601cc4fd804f040a29e200ec0150f6e009c0028073002e00662db8a86802f1edc0d882fb03c500461c88131000600e43db828301d60a4c00b802502be004200bd1f90045004614c9481256a14043db80eb0506000c01c8589004a1b3c1098f2b05c604b4123806c801f095c12e80728017002c97f4009815e002407f81bf000230a2004c009012e12440f6806680130064039800503da043c004803109220102004c257037e03fc8b982b9156a0ec2002c005001e002401c8011002e007c00e84a10376036407a80af091a0174b8888c7030e10041b180a30a4602544268853076647fc09d9283010e011c071401f802e001400781bb002203640048039003a014c03580af09ba123402e88c7030e0d8c0518523012a583c42985d523fe02b4941804701c6021c9ee977b00dd0076002800f002e06ec008800900721edc9db929310a647fc00e814914862de40ec848d16da061c5c1401d83da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36384 : (runProg 6 (evenMask 217) (s36384,get4 s36384 0) p36384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [23, 36] [30] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7293 u88 88),(R u1 Z3 1)⟩,⟨Z989,(R Z5062 u84 84),Z989,Z989⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u104 Z2891 104),Z6692,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u38 Z262 38),Z3829,(R Z7498 u88 88),(R u38 Z262 38)⟩,⟨(R u90 Z1320 90),(R Z5218 u84 84),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2230,Z6110,Z2230,Z2230⟩,⟨(R u44 Z3087 44),Z6815,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4251 u84 84),Z7601,(R u76 Z498 76)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5463,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2390,Z6344,Z2390,Z2390⟩,⟨(R u63 Z3244 63),Z6962,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z720,Z4766,Z7729,Z720⟩,⟨(R u100 Z1847 100),Z5741,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2672 u36 36),Z6495,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3412,(R Z7082 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7340,(R u1 Z37 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5101,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2128,Z6020,Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6718,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R Z7518 u88 88),(R u79 Z341 79)⟩,⟨Z1364,(R Z5256 u84 84),Z1364,Z1364⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6838,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4492,Z7633,(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5507,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,(R Z6370 u88 88),Z2454,Z2454⟩,⟨(R u127 Z3262 127),Z6986,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4806,Z7763,(R u79 Z749 79)⟩,⟨Z1885,Z5822,Z1885,Z1885⟩,⟨(R u113 Z2739 113),Z6536,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3501,Z7103,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R Z7408 u88 88),(R u65 Z129 65)⟩,⟨Z1168,Z5146,Z1168,Z1168⟩,⟨Z2146,Z6051,Z2146,Z2146⟩,⟨(R Z2991 u26 26),Z6742,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u104 Z397 104),Z4008,(R Z7544 u88 88),(R u104 Z397 104)⟩,⟨Z1412,(R Z5295 u84 84),Z1412,Z1412⟩,⟨Z2344,Z6242,Z2344,Z2344⟩,⟨Z3194,Z6879,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4640,Z7663,(R u79 Z646 79)⟩,⟨(R Z1654 u88 88),Z5656,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2535 113),Z6406,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z7008,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4852,Z7812,(R u79 Z786 79)⟩,⟨(R u38 Z1934 38),Z5843,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2788 86),Z6571,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3557,Z7122,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3771,Z7452,(R u1 Z201 1)⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨Z2172,Z6078,Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z6790,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4173,Z7579,(R u65 Z452 65)⟩,⟨Z1470,(R Z5311 u84 84),Z1470,Z1470⟩,⟨(R u38 Z2362 38),Z6290,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3220,Z6899,Z3220,Z3220⟩⟩,⟨⟨Z693,Z4704,Z7695,Z693⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z5725,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u113 Z2622 113),Z6454,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z7056,Z3327,Z3327⟩⟩,⟨⟨Z960,Z4888,Z960,Z960⟩,⟨(R u104 Z2006 104),Z5861,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2847 127),Z6619,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,Z7144,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R Z7310 u88 88),(R u1 Z8 1)⟩,⟨(R Z1045 u22 22),(R Z5068 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2105,Z5990,Z2105,Z2105⟩,⟨(R u104 Z2902 104),Z6700,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u86 Z287 86),Z3842,(R Z7502 u88 88),(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5235 u84 84),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R Z2240 u108 108),Z6118,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,Z6819,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z524 15),Z4348,Z7610,(R u15 Z524 15)⟩,⟨(R u86 Z1535 86),Z5488,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2398 u102 102),(R Z6354 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3250 127),Z6969,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4772 u84 84),Z7733,(R u15 Z726 15)⟩,⟨(R u100 Z1854 100),Z5746,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2681 100),Z6519,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3418,(R Z7087 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,Z7350,(R u1 Z44 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5127,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2134,Z6028,Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6722,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z3879,(R Z7522 u88 88),Z349⟩,⟨Z1376,(R Z5262 u84 84),Z1376,Z1376⟩,⟨Z2318,Z6148,Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6846,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4528,Z7640,(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5601,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2503 u108 108),(R Z6386 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3266 63),Z6991,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4810,Z7767,(R u79 Z753 79)⟩,⟨Z1913,Z5826,Z1913,Z1913⟩,⟨Z2750,Z6547,Z2750,Z2750⟩,⟨Z3517,Z7107,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z147,Z3747,Z7413,Z147⟩,⟨(R Z1180 u88 88),Z5167,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2150 44),Z6056,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,Z6747,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),Z4032,(R Z7555 u88 88),(R u1 Z411 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5299 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2349,Z6250,Z2349,Z2349⟩,⟨Z3198,Z6883,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),Z4656,Z7675,(R u79 Z657 79)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z6412,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),Z7014,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4856,Z7817,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 Z1944 38),Z5847,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2808 63),Z6587,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3575,Z7127,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3794,Z7476,(R u65 Z226 65)⟩,⟨(R u90 Z1262 90),Z5186,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2182,Z6088,Z2182,Z2182⟩,⟨(R u127 Z3051 127),(R Z6794 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z477,Z4188,Z7585,Z477⟩,⟨Z1496,Z5441,Z1496,Z1496⟩,⟨(R u38 Z2366 38),(R Z6295 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3224,Z6929,Z3224,Z3224⟩⟩,⟨⟨Z697,Z4720,Z7703,Z697⟩,⟨(R Z1788 u36 36),Z5729,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),Z6460,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,Z7067,Z3351,Z3351⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4892,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2013 104),Z5867,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2855,Z6624,Z2855,Z2855⟩,⟨Z3617,Z7150,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R Z7318 u88 88),(R u1 Z18 1)⟩,⟨(R u86 Z1052 86),(R Z5072 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2110,Z5996,Z2110,Z2110⟩,⟨(R u49 Z2917 49),Z6707,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3848,(R Z7508 u88 88),(R u15 Z305 15)⟩,⟨(R u90 Z1330 90),(R Z5244 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2248 44),Z6123,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3118 u108 108),Z6827,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4364,Z7621,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 Z1539 90),Z5492,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6361 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z6974,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4779 u84 84),Z7744,(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5750,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2706 49),Z6524,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3455,(R Z7093 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,Z7361,(R u1 Z104 1)⟩,⟨Z1129,Z5136,Z1129,Z1129⟩,⟨(R u44 Z2138 44),Z6038,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2976,Z6728,Z2976,Z2976⟩⟩,⟨⟨(R Z375 u40 40),Z3884,(R Z7528 u88 88),(R Z375 u40 40)⟩,⟨Z1389,(R Z5266 u84 84),Z1389,Z1389⟩,⟨Z2328,Z6160,Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z6855,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4544,Z7644,(R (R u76 Z615 76) u108 108)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u49 Z2515 49),(R Z6392 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6997,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,Z4834,Z7783,Z758⟩,⟨(R Z1920 u102 102),Z5831,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2761 38),Z6559,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3524,Z7112,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3760,Z7434,(R (R Z165 u12 12) u36 36)⟩,⟨Z1190,Z5171,Z1190,Z1190⟩,⟨Z2154,Z6062,Z2154,Z2154⟩,⟨(R u90 Z3004 90),Z6769,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R Z7564 u88 88),(R u65 Z434 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5303 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u38 Z2353 38),Z6263,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3209,Z6889,Z3209,Z3209⟩⟩,⟨⟨Z669,Z4672,Z7684,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5690,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6436,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z7025,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4879,Z7841,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5851,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z2820 63),Z6595,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3591,Z7133,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3800,Z7487,(R u65 Z237 65)⟩,⟨(R u90 Z1268 90),Z5190,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2186 u108 108),Z6094,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6804 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4211 u84 84),Z7589,(R (R Z483 u12 12) u26 26)⟩,⟨Z1504,Z5451,Z1504,Z1504⟩,⟨Z2375,Z6310,Z2375,Z2375⟩,⟨Z3228,(R Z6951 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z707,(R Z4751 u84 84),Z7709,Z707⟩,⟨(R u100 Z1797 100),Z5733,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2645,Z6471,Z2645,Z2645⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩,⟨⟨Z975,Z4899,Z975,Z975⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5871,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2880 u40 40),Z6660,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3632,Z7161,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7332,(R u65 Z28 65)⟩,⟨(R u86 Z1059 86),Z5095,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2119,Z6008,Z2119,Z2119⟩,⟨(R u113 Z2940 113),Z6712,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,(R Z7512 u88 88),(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5251 u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6130,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R Z3122 u108 108),Z6833,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4456,Z7629,(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5503,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6366 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),Z6981,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4783 u84 84),Z7755,(R u79 Z745 79)⟩,⟨(R u38 Z1874 38),Z5818,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2731 113),Z6531,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3462,Z7097,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7400 u88 88),(R u65 Z118 65)⟩,⟨Z1153,Z5142,Z1153,Z1153⟩,⟨Z2142,(R Z6046 u88 88),Z2142,Z2142⟩,⟨(R Z2987 u26 26),Z6736,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z379 u40 40),Z3980,(R Z7538 u88 88),(R Z379 u40 40)⟩,⟨Z1394,(R Z5290 u84 84),Z1394,Z1394⟩,⟨Z2338,Z6166,Z2338,Z2338⟩,⟨Z3177,Z6871,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4552,Z7650,(R u15 Z621 15)⟩,⟨Z1630,Z5641,Z1630,Z1630⟩,⟨(R u113 Z2530 113),(R Z6399 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7001,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4846,Z7796,(R u15 Z766 15)⟩,⟨(R u38 Z1930 38),Z5837,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2770 38),Z6564,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3543,Z7117,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3764,Z7441,(R u100 (R u76 Z176 76) 100)⟩,⟨Z1200,Z5175,Z1200,Z1200⟩,⟨Z2168,Z6068,Z2168,Z2168⟩,⟨Z3018,Z6780,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4160,Z7568,(R u65 Z446 65)⟩,⟨Z1447,(R Z5307 u84 84),Z1447,Z1447⟩,⟨Z2358,Z6280,Z2358,Z2358⟩,⟨Z3214,Z6893,Z3214,Z3214⟩⟩,⟨⟨Z688,Z4688,Z7689,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5701,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2606 49),Z6444,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3323,Z7034,Z3323,Z3323⟩⟩,⟨⟨Z922,Z4884,Z7852,Z922⟩,⟨(R Z1999 u40 40),Z5855,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2837 127),Z6607,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3601,Z7137,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z247,Z3823,(R Z7491 u88 88),Z247⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5210 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u44 Z2191 44),Z6099,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3075,Z6809,Z3075,Z3075⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4240 u84 84),Z7595,(R u90 (R u76 Z488 76) 90)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5458,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2381,Z6320,Z2381,Z2381⟩,⟨(R u63 Z3235 63),(R Z6957 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,Z4761,Z7720,Z716⟩,⟨(R u100 Z1801 100),Z5737,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2668 u36 36),Z6487,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3393,Z7078,Z3393,Z3393⟩⟩,⟨⟨Z979,Z4903,Z979,Z979⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5955,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2884 u40 40),Z6668,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3639,Z7169,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7307 u88 88),(R u1 Z4 1)⟩,⟨Z990,(R Z5065 u84 84),Z990,Z990⟩,⟨Z2084,Z5980,Z2084,Z2084⟩,⟨Z2896,Z6695,Z2896,Z2896⟩⟩,⟨⟨(R Z268 u22 22),Z3830,(R Z7499 u88 88),(R Z268 u22 22)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5219 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2236 u108 108),Z6112,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3091 44),Z6816,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4328,Z7602,(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 Z1532 90),Z5481,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2393,Z6346,Z2393,Z2393⟩,⟨(R u63 Z3247 63),Z6965,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z721,Z4767,Z7730,Z721⟩,⟨(R u100 Z1848 100),Z5742,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2673 u36 36),Z6500,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3413,(R Z7083 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z7341,(R u1 Z39 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5116,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2130,Z6023,Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6719,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R Z7519 u88 88),(R u79 Z343 79)⟩,⟨Z1366,(R Z5257 u84 84),Z1366,Z1366⟩,⟨Z2300,Z6139,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6840,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4500,Z7634,(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5508,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2478 u40 40),(R Z6371 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3263 127),Z6988,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4807,Z7764,(R u79 Z750 79)⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6538,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,Z7104,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R Z7409 u88 88),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),Z5147,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2147 44),Z6052,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2992,Z6744,Z2992,Z2992⟩⟩,⟨⟨(R Z400 u88 88),Z4020,(R Z7545 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5296 u84 84),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨Z3195,Z6880,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4644,Z7664,(R u79 Z647 79)⟩,⟨Z1655,Z5658,Z1655,Z1655⟩,⟨(R u113 Z2537 113),Z6407,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),Z7010,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4853,Z7813,(R u79 Z787 79)⟩,⟨(R u38 Z1941 38),Z5844,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u86 Z2794 86),Z6572,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3559,Z7124,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3773,Z7459,(R u1 Z213 1)⟩,⟨(R Z1256 u26 26),Z5180,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2179,Z6079,Z2179,Z2179⟩,⟨(R u127 Z3045 127),Z6791,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4176,Z7580,Z455⟩,⟨Z1471,(R Z5312 u84 84),Z1471,Z1471⟩,⟨(R u38 Z2363 38),Z6291,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3221,Z6900,Z3221,Z3221⟩⟩,⟨⟨Z694,Z4708,Z7696,Z694⟩,⟨Z1765,Z5726,Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6455,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,Z7057,Z3328,Z3328⟩⟩,⟨⟨Z961,Z4889,Z961,Z961⟩,⟨(R u104 Z2007 104),Z5863,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2849 127),Z6620,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,Z7146,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R Z7312 u88 88),(R u1 Z9 1)⟩,⟨(R Z1046 u22 22),(R Z5069 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨(R Z2907 u88 88),Z6702,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3843,(R Z7503 u88 88),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1327 90),(R Z5236 u84 84),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2241,Z6119,Z2241,Z2241⟩,⟨Z3108,Z6821,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z531 15),Z4352,Z7611,(R u15 Z531 15)⟩,⟨Z1536,Z5489,Z1536,Z1536⟩,⟨(R Z2399 u102 102),(R Z6357 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3251 127),Z6970,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4773 u84 84),Z7739,(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5747,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2690 100),Z6520,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3420,(R Z7089 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3704,Z7351,Z88⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5131,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨Z2961,Z6723,Z2961,Z2961⟩⟩,⟨⟨Z353,Z3880,(R Z7523 u88 88),Z353⟩,⟨Z1382,(R Z5263 u84 84),Z1382,Z1382⟩,⟨Z2319,Z6155,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6847,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4532,Z7641,(R u76 Z612 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5602,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6388 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),Z6992,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4811,Z7768,(R u79 Z754 79)⟩,⟨Z1917,Z5828,Z1917,Z1917⟩,⟨Z2753,Z6548,Z2753,Z2753⟩,⟨Z3519,Z7108,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z153,Z3756,Z7421,Z153⟩,⟨Z1187,Z5168,Z1187,Z1187⟩,⟨(R u44 Z2151 44),Z6058,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z2998 90),(R Z6765 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4036,(R Z7556 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1424 90),(R Z5300 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u38 Z2350 38),Z6255,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3200,Z6886,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4660,Z7677,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z6416,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),Z7015,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4857,Z7837,(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5848,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z2811 63),Z6588,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3585,Z7128,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3795,Z7477,(R u65 Z227 65)⟩,⟨(R u90 Z1264 90),Z5187,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2183 u108 108),Z6090,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6795 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4196 u84 84),Z7586,(R (R Z480 u12 12) u26 26)⟩,⟨Z1497,Z5443,Z1497,Z1497⟩,⟨Z2367,Z6298,Z2367,Z2367⟩,⟨Z3225,(R Z6947 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z702,Z4724,Z7704,Z702⟩,⟨(R Z1789 u36 36),Z5730,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z6463,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,(R Z7068 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z4893,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨Z2859,Z6627,Z2859,Z2859⟩,⟨Z3618,Z7151,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R Z7319 u88 88),(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),Z5090,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2112,Z5999,Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z6708,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R Z7509 u88 88),(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5245 u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u44 Z2254 44),Z6124,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3119,Z6829,Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4428,Z7622,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1540 86),Z5493,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z6978,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4780 u84 84),Z7745,(R u79 Z742 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5751,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2707 49),Z6526,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,(R Z7094 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,Z7374,(R u65 Z115 65)⟩,⟨Z1130,Z5137,Z1130,Z1130⟩,⟨(R u44 Z2139 44),Z6040,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,Z6729,Z2977,Z2977⟩⟩,⟨⟨(R Z376 u40 40),Z3885,(R Z7529 u88 88),(R Z376 u40 40)⟩,⟨Z1390,(R Z5267 u84 84),Z1390,Z1390⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z6860,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4545,Z7646,(R (R u76 Z616 76) u108 108)⟩,⟨Z1617,Z5607,Z1617,Z1617⟩,⟨(R u49 Z2518 49),(R Z6394 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z6998,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4836,Z7784,(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),Z5832,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2764,Z6560,Z2764,Z2764⟩,⟨Z3525,Z7114,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3761,Z7435,(R (R Z166 u12 12) u36 36)⟩,⟨Z1191,Z5172,Z1191,Z1191⟩,⟨Z2155,Z6063,Z2155,Z2155⟩,⟨(R u90 Z3007 90),Z6776,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4124 u84 84),(R Z7565 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1433 90),(R Z5304 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2355,Z6271,Z2355,Z2355⟩,⟨Z3210,Z6890,Z3210,Z3210⟩⟩,⟨⟨Z671,Z4676,Z7685,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5691,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6438,Z2594,Z2594⟩,⟨Z3318,Z7026,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4880,Z7842,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5852,Z1977,Z1977⟩,⟨(R u63 Z2823 63),Z6596,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3595,Z7134,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3810,Z7488,(R u65 Z238 65)⟩,⟨(R u90 Z1271 90),Z5191,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2187,Z6095,Z2187,Z2187⟩,⟨(R u127 Z3063 127),(R Z6805 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4212 u84 84),Z7591,(R Z484 u26 26)⟩,⟨Z1510,Z5452,Z1510,Z1510⟩,⟨Z2377,Z6311,Z2377,Z2377⟩,⟨Z3229,(R Z6953 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z708,Z4753,Z7710,Z708⟩,⟨(R u100 Z1798 100),Z5734,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2647,Z6479,Z2647,Z2647⟩,⟨Z3359,Z7073,Z3359,Z3359⟩⟩,⟨⟨Z976,Z4900,Z976,Z976⟩,⟨(R u104 Z2064 104),Z5872,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2881,Z6663,Z2881,Z2881⟩,⟨Z3633,Z7162,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,Z7333,(R u65 Z30 65)⟩,⟨Z1064,Z5098,Z1064,Z1064⟩,⟨Z2121,Z6015,Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z6713,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3864,(R Z7513 u88 88),(R u79 Z331 79)⟩,⟨(R u90 Z1337 90),(R Z5252 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6131,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R Z3123 u108 108),Z6835,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4464,Z7630,(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5504,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6367 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z6982,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4801,Z7756,(R u79 Z746 79)⟩,⟨(R u38 Z1875 38),Z5819,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2732 113),Z6532,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3464,Z7098,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z7401 u88 88),(R u65 Z126 65)⟩,⟨Z1154,Z5143,Z1154,Z1154⟩,⟨Z2143,(R Z6047 u88 88),Z2143,Z2143⟩,⟨(R Z2988 u26 26),Z6737,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u104 Z383 104),(R Z3984 u84 84),(R Z7540 u88 88),(R u104 Z383 104)⟩,⟨Z1399,(R Z5291 u84 84),Z1399,Z1399⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨Z3182,Z6872,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),Z4624,Z7651,(R u15 Z622 15)⟩,⟨Z1631,Z5645,Z1631,Z1631⟩,⟨(R u113 Z2531 113),Z6402,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7005,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4847,Z7805,(R u15 Z767 15)⟩,⟨(R u38 Z1931 38),Z5838,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2775 u22 22),Z6566,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3546,Z7118,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3765,Z7445,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1201,Z5176,Z1201,Z1201⟩,⟨Z2169,Z6070,Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z6782,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4164,Z7574,(R u65 Z447 65)⟩,⟨Z1452,(R Z5308 u84 84),Z1452,Z1452⟩,⟨(R u38 Z2359 38),Z6284,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3215,Z6895,Z3215,Z3215⟩⟩,⟨⟨Z689,Z4692,Z7691,Z689⟩,⟨Z1712,Z5704,Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z6446,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3324,Z7035,Z3324,Z3324⟩⟩,⟨⟨Z925,Z4885,Z925,Z925⟩,⟨(R Z2001 u40 40),Z5857,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),Z6608,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3602,Z7139,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z249,Z3826,(R Z7493 u88 88),Z249⟩,⟨(R u90 Z1317 90),(R Z5211 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2197 44),Z6100,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3084,Z6810,Z3084,Z3084⟩⟩,⟨⟨(R u76 Z489 76),(R Z4244 u84 84),Z7596,(R u76 Z489 76)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5460,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2384,Z6326,Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z6958 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z717,Z4762,Z7721,Z717⟩,⟨Z1808,Z5738,Z1808,Z1808⟩,⟨Z2669,Z6490,Z2669,Z2669⟩,⟨Z3395,Z7079,Z3395,Z3395⟩⟩,⟨⟨Z980,(R Z5058 u84 84),Z980,Z980⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5959,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2885 u40 40),Z6671,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3641,Z7170,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7308 u88 88),(R u1 Z5 1)⟩,⟨(R Z996 u18 18),(R Z5066 u84 84),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2087,Z5982,Z2087,Z2087⟩,⟨(R u104 Z2897 104),Z6696,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u86 Z276 86),Z3831,(R Z7500 u88 88),(R u86 Z276 86)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5220 u84 84),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R Z2237 u108 108),(R Z6114 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3093,Z6817,Z3093,Z3093⟩⟩,⟨⟨(R u90 Z504 90),Z4340,Z7604,(R u90 Z504 90)⟩,⟨(R u90 Z1533 90),Z5484,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2395 u102 102),Z6347,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3248 127),Z6967,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z722,(R Z4769 u84 84),Z7731,Z722⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5744,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2678,Z6504,Z2678,Z2678⟩,⟨Z3415,(R Z7084 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,Z7343,(R u1 Z40 1)⟩,⟨(R u86 Z1112 86),Z5120,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2131,Z6024,Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6720,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R Z7520 u88 88),(R u79 Z344 79)⟩,⟨Z1369,(R Z5260 u84 84),Z1369,Z1369⟩,⟨Z2316,Z6140,Z2316,Z2316⟩,⟨(R u127 Z3151 127),Z6842,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4512,Z7637,(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5587,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u104 Z2494 104),(R Z6372 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3264,Z6989,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),Z4808,Z7765,(R u79 Z751 79)⟩,⟨Z1911,Z5824,Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6539,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,Z7105,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3742,(R Z7410 u88 88),Z139⟩,⟨(R Z1177 u88 88),Z5165,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2148 44),Z6054,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2994,Z6745,Z2994,Z2994⟩⟩,⟨⟨Z406,Z4024,(R Z7553 u88 88),Z406⟩,⟨(R Z1416 u26 26),(R Z5297 u84 84),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2347,Z6246,Z2347,Z2347⟩,⟨Z3196,Z6881,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4648,Z7665,(R u79 Z648 79)⟩,⟨(R Z1656 u88 88),Z5659,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6410,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3296 127),Z7012,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4854,Z7815,(R u79 Z788 79)⟩,⟨(R u38 Z1942 38),Z5845,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6579,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3560,Z7125,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3774,Z7460,(R u65 Z221 65)⟩,⟨(R Z1259 u26 26),Z5182,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨(R u127 Z3049 127),Z6792,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4180,Z7582,Z459⟩,⟨Z1494,Z5431,Z1494,Z1494⟩,⟨Z2364,Z6292,Z2364,Z2364⟩,⟨Z3222,(R Z6918 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z695,Z4712,Z7697,Z695⟩,⟨(R Z1786 u36 36),Z5727,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z6456,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3335,Z7065,Z3335,Z3335⟩⟩,⟨⟨Z962,Z4890,Z962,Z962⟩,⟨(R u104 Z2009 104),Z5864,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2850 127),Z6622,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,Z7148,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7314 u88 88),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),(R Z5070 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2108,Z5992,Z2108,Z2108⟩,⟨Z2912,Z6703,Z2912,Z2912⟩⟩,⟨⟨Z300,Z3845,(R Z7504 u88 88),Z300⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5240 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u44 Z2243 44),Z6120,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3112,Z6825,Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4356,Z7619,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5490,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2400 u102 102),(R Z6358 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3252 127),Z6971,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4777 u84 84),Z7740,(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5748,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6522,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3451,(R Z7091 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,Z7359,(R u1 Z91 1)⟩,⟨(R u86 Z1122 86),Z5134,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨Z2965,Z6725,Z2965,Z2965⟩⟩,⟨⟨Z365,Z3881,(R Z7525 u88 88),Z365⟩,⟨Z1387,(R Z5264 u84 84),Z1387,Z1387⟩,⟨Z2326,Z6156,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6853,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4536,Z7642,(R (R u76 Z613 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5604,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6390 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z6993,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4812,Z7773,(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),Z5829,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2755,Z6555,Z2755,Z2755⟩,⟨Z3521,Z7109,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3758,Z7422,(R (R Z163 u12 12) u36 36)⟩,⟨Z1188,Z5169,Z1188,Z1188⟩,⟨(R u44 Z2152 44),Z6059,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3001 90),Z6767,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4040,(R Z7562 u88 88),(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),(R Z5301 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2351,Z6256,Z2351,Z2351⟩,⟨Z3201,(R Z6887 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4664,Z7682,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5683,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6425,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),Z7023,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4858,Z7839,(R u79 Z792 79)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5849,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z2814 63),Z6591,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3587,Z7129,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3797,Z7484,(R u65 Z232 65)⟩,⟨(R u90 Z1265 90),Z5188,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2184 u108 108),Z6091,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6796 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4208 u84 84),Z7587,(R Z481 u12 12)⟩,⟨Z1500,Z5446,Z1500,Z1500⟩,⟨(R u38 Z2368 38),Z6302,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3226,(R Z6948 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z705,Z4728,Z7706,Z705⟩,⟨Z1791,Z5731,Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6464,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3353,Z7069,Z3353,Z3353⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z4894,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5869,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2860,Z6628,Z2860,Z2860⟩,⟨Z3619,Z7159,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7322,(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),Z5091,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2115,Z6000,Z2115,Z2115⟩,⟨(R u49 Z2921 49),Z6710,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R Z7510 u88 88),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5246 u84 84),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6126,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3120 u108 108),Z6830,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4444,Z7627,(R u79 Z550 79)⟩,⟨(R u86 Z1541 86),Z5496,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z6979,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4781 u84 84),Z7746,(R u79 Z743 79)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6528,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,Z7095,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3730,Z7395,(R u65 Z116 65)⟩,⟨Z1133,Z5140,Z1133,Z1133⟩,⟨(R u44 Z2140 44),Z6042,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2982,Z6730,Z2982,Z2982⟩⟩,⟨⟨(R Z377 u40 40),Z3886,(R Z7530 u88 88),(R Z377 u40 40)⟩,⟨Z1392,(R Z5286 u84 84),Z1392,Z1392⟩,⟨Z2330,Z6163,Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z6861,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4547,Z7648,(R (R u76 Z617 76) u108 108)⟩,⟨Z1628,Z5635,Z1628,Z1628⟩,⟨(R u49 Z2522 49),(R Z6396 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3272 63),Z6999,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4838,Z7791,(R u15 Z761 15)⟩,⟨Z1923,Z5833,Z1923,Z1923⟩,⟨(R u38 Z2765 38),Z6562,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3536,Z7115,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3762,Z7438,(R (R Z167 u12 12) u36 36)⟩,⟨Z1192,Z5173,Z1192,Z1192⟩,⟨Z2156,Z6064,Z2156,Z2156⟩,⟨(R u90 Z3010 90),Z6777,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4144,(R Z7566 u88 88),(R u65 Z440 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5305 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u38 Z2356 38),Z6272,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3211,Z6891,Z3211,Z3211⟩⟩,⟨⟨Z677,Z4680,Z7687,Z677⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5692,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6440,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,Z7031,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4882,Z7849,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z5853,Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z6599,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,Z7135,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3813,(R Z7489 u88 88),(R u65 Z239 65)⟩,⟨Z1277,Z5192,Z1277,Z1277⟩,⟨(R Z2188 u108 108),Z6096,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3068,Z6807,Z3068,Z3068⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4228 u84 84),Z7593,(R (R Z485 u12 12) u26 26)⟩,⟨Z1516,Z5453,Z1516,Z1516⟩,⟨Z2378,Z6312,Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R Z6955 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z712,Z4756,Z7711,Z712⟩,⟨(R u100 Z1799 100),Z5735,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,Z6483,Z2652,Z2652⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩,⟨⟨Z977,Z4901,Z977,Z977⟩,⟨(R u104 Z2065 104),Z5930,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2882 u40 40),Z6664,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3635,Z7167,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3680,Z7335,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1075 u81 81),Z5099,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,Z6016,Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z6715,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3866,(R Z7514 u88 88),(R u79 Z334 79)⟩,⟨Z1341,(R Z5254 u84 84),Z1341,Z1341⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6132,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3124,Z6836,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),Z4472,Z7631,(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),Z5505,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6368 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z6983,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4802,Z7757,(R u79 Z747 79)⟩,⟨(R u38 Z1879 38),Z5820,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2733 113),Z6534,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,Z7099,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R Z7403 u88 88),(R u65 Z127 65)⟩,⟨Z1155,Z5144,Z1155,Z1155⟩,⟨Z2144,(R Z6048 u88 88),Z2144,Z2144⟩,⟨(R Z2989 u26 26),Z6738,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u104 Z392 104),Z3992,(R Z7542 u88 88),(R u104 Z392 104)⟩,⟨Z1401,(R Z5292 u84 84),Z1401,Z1401⟩,⟨Z2342,Z6234,Z2342,Z2342⟩,⟨Z3188,Z6873,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),Z4628,Z7656,(R u15 Z634 15)⟩,⟨Z1644,Z5648,Z1644,Z1644⟩,⟨(R u113 Z2532 113),Z6404,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7006,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4848,Z7806,(R u15 Z768 15)⟩,⟨(R u38 Z1932 38),Z5840,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2781,Z6567,Z2781,Z2781⟩,⟨Z3553,Z7119,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3767,Z7450,Z194⟩,⟨Z1202,Z5177,Z1202,Z1202⟩,⟨Z2170,Z6071,Z2170,Z2170⟩,⟨(R u63 Z3025 63),Z6783,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4168,Z7577,(R u65 Z449 65)⟩,⟨Z1454,(R Z5309 u84 84),Z1454,Z1454⟩,⟨Z2360,Z6286,Z2360,Z2360⟩,⟨Z3217,Z6897,Z3217,Z3217⟩⟩,⟨⟨Z690,Z4696,Z7693,Z690⟩,⟨(R u38 Z1729 38),Z5706,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z7036,Z3325,Z3325⟩⟩,⟨⟨Z940,Z4886,Z940,Z940⟩,⟨(R Z2002 u40 40),Z5858,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),Z6615,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3603,Z7142,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u38 Z251 38),Z3827,(R Z7495 u88 88),(R u38 Z251 38)⟩,⟨(R u90 Z1318 90),(R Z5214 u84 84),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2198 44),Z6106,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3085 44),Z6812,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4248 u84 84),Z7597,(R u90 Z491 90)⟩,⟨(R u90 Z1527 90),Z5461,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2386,Z6336,Z2386,Z2386⟩,⟨(R u63 Z3239 63),Z6960,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z718,Z4764,Z7727,Z718⟩,⟨Z1817,Z5739,Z1817,Z1817⟩,⟨(R Z2670 u36 36),Z6491,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3397,Z7080,Z3397,Z3397⟩⟩,⟨⟨Z987,(R Z5060 u84 84),Z987,Z987⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5966,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2886,Z6672,Z2886,Z2886⟩,⟨Z3642,Z7171,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7309 u88 88),(R u1 Z6 1)⟩,⟨Z1023,(R Z5067 u84 84),Z1023,Z1023⟩,⟨Z2104,Z5986,Z2104,Z2104⟩,⟨(R u104 Z2899 104),Z6699,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u86 Z281 86),Z3832,(R Z7501 u88 88),(R u86 Z281 86)⟩,⟨(R u90 Z1324 90),(R Z5221 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2238 u108 108),(R Z6115 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3099,Z6818,Z3099,Z3099⟩⟩,⟨⟨Z512,Z4344,Z7609,Z512⟩,⟨(R u86 Z1534 86),Z5487,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2396 u102 102),(R Z6350 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3249 127),Z6968,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z723,(R Z4771 u84 84),Z7732,Z723⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5745,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2679 100),Z6510,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3417,(R Z7085 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,Z7344,(R u1 Z42 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5125,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2133,Z6027,Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6721,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R Z7521 u88 88),(R u79 Z346 79)⟩,⟨Z1375,(R Z5261 u84 84),Z1375,Z1375⟩,⟨Z2317,Z6147,Z2317,Z2317⟩,⟨(R u127 Z3152 127),Z6844,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4524,Z7639,(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5596,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u104 Z2495 104),(R Z6378 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3265 63),Z6990,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4809,Z7766,(R u79 Z752 79)⟩,⟨Z1912,Z5825,Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z6540,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3510,Z7106,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3745,Z7412,Z141⟩,⟨(R Z1179 u88 88),Z5166,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2149 44),Z6055,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z2995 90),Z6746,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4028,(R Z7554 u88 88),(R u1 Z408 1)⟩,⟨(R u90 Z1421 90),(R Z5298 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2348,Z6248,Z2348,Z2348⟩,⟨Z3197,Z6882,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4652,Z7674,(R u79 Z656 79)⟩,⟨(R Z1657 u88 88),Z5660,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2542 49),Z6411,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z7013,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4855,Z7816,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1943 38),Z5846,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,Z6580,Z2806,Z2806⟩,⟨Z3561,Z7126,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3793,Z7465,(R u65 Z225 65)⟩,⟨(R Z1260 u26 26),Z5183,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2181,Z6087,Z2181,Z2181⟩,⟨(R u127 Z3050 127),(R Z6793 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z466,Z4184,Z7584,Z466⟩,⟨Z1495,Z5436,Z1495,Z1495⟩,⟨(R u38 Z2365 38),(R Z6294 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3223,Z6920,Z3223,Z3223⟩⟩,⟨⟨Z696,Z4716,Z7702,Z696⟩,⟨(R Z1787 u36 36),Z5728,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),Z6459,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3341,Z7066,Z3341,Z3341⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4891,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2010 104),Z5865,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2852 127),Z6623,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,Z7149,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R Z7317 u88 88),(R u1 Z15 1)⟩,⟨(R u86 Z1051 86),(R Z5071 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2109,Z5995,Z2109,Z2109⟩,⟨(R u49 Z2914 49),Z6704,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3847,(R Z7506 u88 88),(R u15 Z302 15)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5243 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u44 Z2245 44),Z6122,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3115,Z6826,Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4360,Z7620,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1538 90),Z5491,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2401,(R Z6359 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z6972,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4778 u84 84),Z7742,(R u15 Z739 15)⟩,⟨(R u100 Z1860 100),Z5749,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2700,Z6523,Z2700,Z2700⟩,⟨Z3452,(R Z7092 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,Z7360,(R u1 Z92 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5135,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2137 44),Z6032,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2971,Z6727,Z2971,Z2971⟩⟩,⟨⟨Z374,Z3882,(R Z7527 u88 88),Z374⟩,⟨Z1388,(R Z5265 u84 84),Z1388,Z1388⟩,⟨Z2327,Z6159,Z2327,Z2327⟩,⟨(R u127 Z3163 127),Z6854,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4540,Z7643,(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5605,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6391 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z6995,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4827,Z7774,(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),Z5830,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2756 38),Z6556,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3522,Z7110,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,Z7424,(R Z164 u36 36)⟩,⟨Z1189,Z5170,Z1189,Z1189⟩,⟨Z2153,Z6060,Z2153,Z2153⟩,⟨Z3003,Z6768,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z426 1),Z4044,(R Z7563 u88 88),(R u1 Z426 1)⟩,⟨(R u76 Z1430 76),(R Z5302 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,Z6260,Z2352,Z2352⟩,⟨Z3208,Z6888,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),Z4668,Z7683,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5689,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6427,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3316,Z7024,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z794 79),Z4877,Z7840,(R u79 Z794 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5850,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u63 Z2815 63),Z6592,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,Z7131,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3799,Z7486,(R u65 Z233 65)⟩,⟨(R u90 Z1267 90),Z5189,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2185 u108 108),Z6092,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6803 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4209 u84 84),Z7588,(R (R Z482 u12 12) u26 26)⟩,⟨Z1503,Z5447,Z1503,Z1503⟩,⟨Z2371,Z6306,Z2371,Z2371⟩,⟨Z3227,(R Z6949 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z706,Z4732,Z7708,Z706⟩,⟨(R u100 Z1796 100),Z5732,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2636 113),Z6470,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩,⟨⟨(R Z969 u81 81),Z4898,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5870,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2872,Z6659,Z2872,Z2872⟩,⟨Z3620,Z7160,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z7331,(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),Z5094,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2116,Z6007,Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z6711,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R Z7511 u88 88),(R u15 Z320 15)⟩,⟨(R u90 Z1333 90),(R Z5247 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6128,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R Z3121 u108 108),Z6831,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4448,Z7628,(R u79 Z551 79)⟩,⟨Z1542,Z5502,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6364 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z6980,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4782 u84 84),Z7747,(R u79 Z744 79)⟩,⟨(R u38 Z1873 38),Z5817,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2727 113),Z6530,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,Z7096,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3732,(R Z7399 u88 88),(R u65 Z117 65)⟩,⟨Z1141,Z5141,Z1141,Z1141⟩,⟨Z2141,Z6043,Z2141,Z2141⟩,⟨Z2986,(R Z6734 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z378 u40 40),Z3930,(R Z7537 u88 88),(R Z378 u40 40)⟩,⟨Z1393,(R Z5289 u84 84),Z1393,Z1393⟩,⟨Z2331,Z6164,Z2331,Z2331⟩,⟨Z3175,Z6862,Z3175,Z3175⟩⟩,⟨⟨Z618,Z4548,Z7649,Z618⟩,⟨Z1629,Z5636,Z1629,Z1629⟩,⟨(R u49 Z2524 49),(R Z6398 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z7000,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4842,Z7795,(R u15 Z762 15)⟩,⟨(R u38 Z1929 38),Z5834,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),Z6563,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3542,Z7116,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3763,Z7440,(R u76 Z172 76)⟩,⟨Z1199,Z5174,Z1199,Z1199⟩,⟨Z2167,Z6067,Z2167,Z2167⟩,⟨(R Z3012 u114 114),(R Z6779 u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u65 Z441 65),Z4148,Z7567,(R u65 Z441 65)⟩,⟨(R u76 Z1439 76),(R Z5306 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2357 38),Z6279,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3213,Z6892,Z3213,Z3213⟩⟩,⟨⟨Z683,Z4684,Z7688,Z683⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5698,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6442,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,Z7032,Z3320,Z3320⟩⟩,⟨⟨Z917,Z4883,Z7850,Z917⟩,⟨(R Z1998 u40 40),Z5854,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2834 127),Z6600,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3598,Z7136,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z244,Z3814,(R Z7490 u88 88),Z244⟩,⟨(R Z1287 u81 81),(R Z5209 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z6098,Z2189,Z2189⟩,⟨Z3071,Z6808,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z486 76),(R Z4232 u84 84),Z7594,(R u76 Z486 76)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5457,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2380,Z6316,Z2380,Z2380⟩,⟨(R u63 Z3234 63),(R Z6956 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,Z4757,Z7719,Z715⟩,⟨(R u100 Z1800 100),Z5736,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2665,Z6486,Z2665,Z2665⟩,⟨Z3392,Z7076,Z3392,Z3392⟩⟩,⟨⟨Z978,Z4902,Z978,Z978⟩,⟨(R u104 Z2066 104),Z5954,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2883 u40 40),Z6667,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3637,Z7168,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3682,Z7339,(R u1 Z36 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5100,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2125,Z6019,Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6716,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R Z7516 u88 88),(R u79 Z340 79)⟩,⟨Z1343,(R Z5255 u84 84),Z1343,Z1343⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6135,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u63 Z3127 63),Z6837,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4488,Z7632,(R u76 Z593 76)⟩,⟨(R u86 Z1546 86),Z5506,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6369 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),Z6984,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4805,Z7758,(R u79 Z748 79)⟩,⟨(R u38 Z1880 38),Z5821,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2738 113),Z6535,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,Z7101,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R Z7405 u88 88),(R u65 Z128 65)⟩,⟨Z1167,Z5145,Z1167,Z1167⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨(R Z2990 u26 26),Z6739,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u104 Z394 104),Z4000,(R Z7543 u88 88),(R u104 Z394 104)⟩,⟨Z1403,(R Z5294 u84 84),Z1403,Z1403⟩,⟨Z2343,(R Z6238 u88 88),Z2343,Z2343⟩,⟨Z3190,Z6878,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z645 79),Z4636,Z7657,(R u79 Z645 79)⟩,⟨(R Z1653 u88 88),Z5655,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2534 113),Z6405,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7007,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4851,Z7807,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1933 38),Z5842,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u86 Z2783 86),Z6568,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3555,Z7120,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3769,Z7451,(R u1 Z200 1)⟩,⟨(R Z1204 u22 22),Z5178,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2171,Z6072,Z2171,Z2171⟩,⟨(R u63 Z3031 63),Z6789,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4172,Z7578,(R u65 Z450 65)⟩,⟨Z1456,(R Z5310 u84 84),Z1456,Z1456⟩,⟨Z2361,Z6288,Z2361,Z2361⟩,⟨Z3219,Z6898,Z3219,Z3219⟩⟩,⟨⟨Z691,Z4700,Z7694,Z691⟩,⟨(R Z1736 u36 36),Z5707,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),Z6450,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,(R Z7054 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z941,Z4887,Z941,Z941⟩,⟨(R u104 Z2004 104),Z5859,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2846 127),Z6616,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3604,Z7143,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u38 Z260 38),Z3828,(R Z7497 u88 88),(R u38 Z260 38)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5215 u84 84),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2229,Z6108,Z2229,Z2229⟩,⟨Z3086,Z6814,Z3086,Z3086⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4249 u84 84),Z7599,(R u90 (R u76 Z497 76) 90)⟩,⟨(R u86 Z1528 86),Z5462,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2387,Z6342,Z2387,Z2387⟩,⟨(R u63 Z3241 63),Z6961,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,Z4765,Z7728,Z719⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5740,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2671 u36 36),Z6494,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3399,Z7081,Z3399,Z3399⟩⟩,⟨⟨Z988,(R Z5061 u84 84),Z988,Z988⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5974 u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2888 104),Z6691,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3644,Z7172,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36384 ok36384)
