import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s20408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264843990133075312664) (lf 57349) (lf 57349)) (node (lf 16376103090) (lf 909804096918732812) (lf 16376103090) (lf 16376103090)) (node (lf 778319) (lf 936830091722686484) (lf 778319) (lf 778319)) (lf 3473695)) (node (node (lf 1155085) (lf 7379517370382741323804) (lf 1155085) (lf 1155085)) (node (lf 581699) (lf 111063492804646) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1062963868517138468) (lf 7315742763) (lf 7315742763)) (lf 3293529)) (node (node (lf 1253401) (lf 1117012562409111598) (lf 1253401) (lf 1253401)) (node (lf 5033730061) (lf 1004413780866187334) (lf 5033730061) (lf 5033730061)) (node (lf 16980582645) (lf 1062957271447273528) (lf 16980582645) (lf 16980582645)) (lf 963877532842246168)) (node (node (lf 2214830097) (lf 8265105225299742343240) (lf 2214830097) (lf 2214830097)) (node (lf 16309248211) (lf 76972793561100) (lf 16309248211) (lf 16309248211)) (node (lf 1153060609606975724) (lf 909835983359918150) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 1008889885857349648))) (node (node (node (lf 1204363) (lf 8264961083723387158552) (lf 1204363) (lf 1204363)) (node (lf 66524816023607) (lf 1062972117002059788) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 9002902902068126203924) (lf 942181) (lf 942181)) (lf 3227955)) (node (node (lf 10035389081661512728588) (lf 9150485866255372320796) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 98530627489893313900199942) (lf 882810541734133802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 936856480001851430) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539297)) (node (node (lf 12550627467) (lf 8265042165009354391606) (lf 12550627467) (lf 12550627467)) (node (lf 44535523139655) (lf 111057654505546) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781943) (lf 1062964968028782648) (lf 16577781943) (lf 16577781943)) (lf 100066497314862)) (node (node (lf 417827) (lf 9150548944137946316878) (lf 417827) (lf 417827)) (node (lf 5839052823) (lf 76971988418572) (lf 5839052823) (lf 5839052823)) (node (lf 2105583) (lf 945870277937086544) (lf 2105583) (lf 2105583)) (lf 119852807602192))) (node (node (node (lf 13221666949) (lf 8265042148516679974936) (lf 13221666949) (lf 13221666949)) (node (lf 9224227823600260169882) (lf 122605479362580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 97862709297188) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 12013756563) (lf 1116992771199516718) (lf 12013756563) (lf 12013756563)) (node (lf 1646665) (lf 114362027737144) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323209296) (lf 1098976173398360114) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3178869)) (node (node (lf 86322065875085) (lf 9298059835337991585850) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712209) (lf 115461539561554) (lf 1712209) (lf 1712209)) (node (lf 16712122612) (lf 891816087292264508) (lf 16712122612) (lf 16712122612)) (lf 123158389325888)) (node (node (lf 15772115115) (lf 9298276023513268551766) (lf 15772115115) (lf 15772115115)) (node (lf 8120770585) (lf 8707745985290935238668) (lf 8120770585) (lf 8120770585)) (lf 8658067521) (lf 136347495432208))) (node (node (node (lf 109961364422788) (lf 9150593950447406153752) (lf 109961364422788) (lf 109961364422788)) (node (lf 2072765) (lf 14966030372) (lf 2072765) (lf 2072765)) (node (lf 134156258156740) (lf 1098981670956531748) (lf 134156258156740) (lf 134156258156740)) (lf 3342663)) (node (node (lf 10268876933) (lf 138546787123246) (lf 10268876933) (lf 10268876933)) (node (lf 99740291233317385788735498) (lf 909834883244310596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 1098976173398753330) (lf 16309182643) (lf 16309182643)) (lf 3473791)) (node (node (lf 86441664369572614215221262) (lf 981902372551442496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 134153237332072) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727732084797) (lf 9003074060844199149628) (lf 68727732084797) (lf 68727732084797)) (lf 1135026965952036954)) (node (node (lf 11289668611578869858322) (lf 105012756004876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956382669815962) (lf 1098955282677825548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293443) (lf 117655261069328)))) (node (node (node (node (lf 155655) (lf 819738698689396760) (lf 155655) (lf 155655)) (node (lf 1499191) (lf 1004417075508805644) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 1098959680723943444) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 10537246859) (lf 837755300114546716) (lf 10537246859) (lf 10537246859)) (node (lf 1630403) (lf 115461539381286) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 129749620686884) (lf 16040960235) (lf 16040960235)) (lf 3490139)) (node (node (lf 10268893333) (lf 1135030259721961518) (lf 10268893333) (lf 10268893333)) (node (lf 6241787973) (lf 122608834805830) (lf 6241787973) (lf 6241787973)) (node (lf 16980549861) (lf 1062958370958917688) (lf 16980549861) (lf 16980549861)) (lf 1135014318682636312)) (node (node (lf 4362346521) (lf 8265123239698251857992) (lf 4362346521) (lf 4362346521)) (node (lf 14161584277) (lf 882782497342275596) (lf 14161584277) (lf 14161584277)) (node (lf 1139548161054703804) (lf 945864779573641286) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 85764994203664))) (node (node (node (lf 1089541) (lf 8043618169236979400728) (lf 1089541) (lf 1089541)) (node (lf 1405189058732695606) (lf 81370236092436) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 106994141370981130044981282) (lf 936830093333495828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 1543675923) (lf 9150512887853136592924) (lf 1543675923) (lf 1543675923)) (node (lf 118211393167559) (lf 105014769811498) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 1098987168514752550) (lf 7584211023) (lf 7584211023)) (lf 3178857)) (node (node (lf 15944730714125) (lf 9150593966940080570422) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912858300615) (lf 1062972121162809418) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147509) (lf 129749620686904) (lf 8121147509) (lf 8121147509)) (lf 119857706909742)) (node (node (lf 160535408844834) (lf 9150566958536455831630) (lf 160535408844834) (lf 160535408844834)) (node (lf 1108007568553951382) (lf 7231970430594467725324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056431) (lf 1098992666073071696) (lf 2056431) (lf 2056431)) (lf 138546786975760))) (node (node (node (lf 4764917767) (lf 7896134288639582126104) (lf 4764917767) (lf 4764917767)) (node (lf 68723570860061) (lf 1098983322371915796) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 108856349229092) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 1220629) (lf 963872580610506798) (lf 1220629) (lf 1220629)) (node (lf 57729796874311) (lf 12818645048) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255348851) (lf 891810588928819250) (lf 8255348851) (lf 8255348851)) (lf 3342709)) (node (node (lf 6936696433977169445004) (lf 1135009369001164858) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436465169) (lf 6980075583) (lf 5436465169) (lf 5436465169)) (node (lf 8389615675) (lf 8707773033276978577468) (lf 8389615675) (lf 8389615675)) (lf 138549404860480)) (node (node (lf 1400973) (lf 1117015860944175200) (lf 1400973) (lf 1400973)) (node (lf 1794139) (lf 909804096717406220) (lf 1794139) (lf 1794139)) (lf 8657969249) (lf 981894675969933328))) (node (node (node (lf 5033271307) (lf 837755296490569756) (lf 5033271307) (lf 5033271307)) (node (lf 532543) (lf 129749620613156) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 107758314094628) (lf 6912794663) (lf 6912794663)) (lf 3490125)) (node (node (lf 1237015) (lf 1117002666804314158) (lf 1237015) (lf 1237015)) (node (lf 129207314768011) (lf 945863680263340100) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724936103172250681444) (lf 909830483788398648) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 89620666875920)) (node (node (lf 1564833) (lf 123152819290176) (lf 1564833) (lf 1564833)) (node (lf 14027440328) (lf 666609713080860684) (lf 14027440328) (lf 14027440328)) (node (lf 68727329366077) (lf 909834883042984004) (lf 68727329366077) (lf 68727329366077)) (lf 136352529055856)) (node (node (lf 12550856883) (lf 860285394758287372) (lf 12550856883) (lf 12550856883)) (node (lf 8389369947) (lf 936830091722522644) (lf 8389369947) (lf 8389369947)) (lf 3490065) (lf 119854284357648)))) (node (node (node (node (lf 1106053) (lf 981868287690653720) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407855638) (lf 105012756447244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321697) (lf 7674692292762348781588) (lf 6510321697) (lf 6510321697)) (lf 3162407)) (node (node (lf 3154255887) (lf 1008892084880932892) (lf 3154255887) (lf 3154255887)) (node (lf 11953940559313576148996) (lf 12818645030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 1098976173398310950) (lf 16040943787) (lf 16040943787)) (lf 3293533)) (node (node (lf 6107144219) (lf 837769590544482358) (lf 6107144219) (lf 6107144219)) (node (lf 6241787917) (lf 1062972120894373958) (lf 6241787917) (lf 6241787917)) (node (lf 8121147447) (lf 1062960569982206008) (lf 8121147447) (lf 8121147447)) (lf 900809546141335580)) (node (node (lf 6510092321) (lf 1008916275210747976) (lf 6510092321) (lf 6510092321)) (node (lf 14094467220) (lf 7674647252368028483596) (lf 14094467220) (lf 14094467220)) (node (lf 1056863) (lf 9003074066341757288518) (lf 1056863) (lf 1056863)) (lf 963856087935844368))) (node (node (node (lf 2483200005) (lf 927825091357048856) (lf 2483200005) (lf 2483200005)) (node (lf 33539064487979) (lf 882810540257738772) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1098959680724238356) (lf 1876163) (lf 1876163)) (lf 3277113)) (node (node (lf 5570256915) (lf 9150593952646429409308) (lf 5570256915) (lf 5570256915)) (node (lf 118210990497927) (lf 891810589130145842) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911055) (lf 134148204068902) (lf 16040911055) (lf 16040911055)) (lf 3342697)) (node (node (lf 33537050976269) (lf 900822184887844922) (lf 33537050976269) (lf 33537050976269)) (node (lf 131405532717255) (lf 114355585384528) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306077753) (lf 7674728343549600366652) (lf 66528306077753) (lf 66528306077753)) (lf 107214598045750)) (node (node (lf 30239724199943) (lf 1117005965339525198) (lf 30239724199943) (lf 30239724199943)) (node (lf 8120967255) (lf 846753701934104588) (lf 8120967255) (lf 8120967255)) (node (lf 2023615) (lf 1062964968028962898) (lf 2023615) (lf 2023615)) (lf 102258876825616))) (node (node (node (lf 1630343) (lf 8043744270026546003992) (lf 1630343) (lf 1630343)) (node (lf 1423205656064114716) (lf 107758515421220) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315693637) (lf 6979780644) (lf 7315693637) (lf 7315693637)) (lf 3260741)) (node (node (lf 1243008891927830532) (lf 1135009369000722478) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 7047094345) (lf 909830485197799484) (lf 7047094345) (lf 7047094345)) (node (lf 16577896691) (lf 7748569357542543196210) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 846763051944411276) (lf 109958679560256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6510223433) (lf 129755190755420) (lf 6510223433) (lf 6510223433)) (node (lf 16980599003) (lf 8707800054874742849596) (lf 16980599003) (lf 16980599003)) (lf 1008919577168183374)) (node (node (lf 1941645) (lf 14965792806) (lf 1941645) (lf 1941645)) (node (lf 104576584825608357357961242) (lf 936825694481678348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050849) (lf 1135017065582231568))) (node (node (node (lf 11476770955) (lf 963856087935991836) (lf 11476770955) (lf 11476770955)) (node (lf 1564859) (lf 12818251814) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 108858631045156) (lf 66528037642313) (lf 66528037642313)) (lf 3195219)) (node (node (lf 10268893319) (lf 1117005965339246638) (lf 10268893319) (lf 10268893319)) (node (lf 1053962173196812426) (lf 107764958167108) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1675407239156768868) (lf 1062952873400696888) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 10939662352)) (node (node (lf 1564827) (lf 138546787516480) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658419772) (lf 936856481612562500) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 83565970915344)) (node (node (lf 16308986035) (lf 846753702135431180) (lf 16308986035) (lf 16308986035)) (node (lf 6510321693) (lf 1098959680723795988) (lf 6510321693) (lf 6510321693)) (lf 3293461) (lf 138546787516432)))) (node (node (node (node (lf 1597573) (lf 1134990677302951960) (lf 1597573) (lf 1597573)) (node (lf 135252682399922) (lf 76972794044428) (lf 135252682399922) (lf 135252682399922)) (node (lf 140752589668512) (lf 7453367392674450538516) (lf 140752589668512) (lf 140752589668512)) (lf 3457327)) (node (node (lf 13892706439) (lf 7896107269240841109532) (lf 13892706439) (lf 13892706439)) (node (lf 1026930679425286276) (lf 129757338239014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 6979780646) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225)) (node (node (lf 12550643867) (lf 1008906378532094006) (lf 12550643867) (lf 12550643867)) (node (lf 7315431437) (lf 1004418179181199434) (lf 7315431437) (lf 7315431437)) (node (lf 16712130743) (lf 114356189265976) (lf 16712130743) (lf 16712130743)) (lf 89620667564060)) (node (node (lf 123156108116120) (lf 1135017065582559304) (lf 123156108116120) (lf 123156108116120)) (node (lf 1761367) (lf 891789696731381772) (lf 1761367) (lf 1761367)) (node (lf 909407) (lf 111057654480970) (lf 909407) (lf 909407)) (lf 102258474074128))) (node (node (node (lf 1220741) (lf 83570400428056) (lf 1220741) (lf 1220741)) (node (lf 7010609527555859234970) (lf 936830092729516052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 3758407716) (lf 1892515) (lf 1892515)) (lf 3244349)) (node (node (lf 12013707411) (lf 9298275991627431346204) (lf 12013707411) (lf 12013707411)) (node (lf 7896134315035445444742) (lf 1098983324385181746) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 111225898279995991999184976) (lf 93465468436522) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3457393)) (node (node (lf 85837127663781805736280084) (lf 102262098100282) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8191291231262545068174) (lf 1062963868517261392) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955258445950943288) (lf 8707746011679214305340) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 109964249595968)) (node (node (lf 10994520702000933650442) (lf 1008923971792142422) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8120885273) (lf 7453367388276404027404) (lf 8120885273) (lf 8120885273)) (node (lf 2105473) (lf 134148204068956) (lf 2105473) (lf 2105473)) (lf 113254932676624))) (node (node (node (lf 1646727) (lf 9298122867041077215256) (lf 1646727) (lf 1646727)) (node (lf 16980091067) (lf 114355585286180) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 909830483788398628) (lf 6778560549) (lf 6778560549)) (lf 3211591)) (node (node (lf 1220755) (lf 119852807749678) (lf 1220755) (lf 1220755)) (node (lf 14027399365) (lf 105015977771068) (lf 14027399365) (lf 14027399365)) (node (lf 16577880275) (lf 945853784457363506) (lf 16577880275) (lf 16577880275)) (lf 3506557)) (node (node (lf 778273) (lf 981897974504865856) (lf 778273) (lf 778273)) (node (lf 6510223377) (lf 134155384815708) (lf 6510223377) (lf 6510223377)) (node (lf 16846250203) (lf 1062952873400959036) (lf 16846250203) (lf 16846250203)) (lf 1117010368419266646)) (node (node (lf 61026049810471) (lf 666609717040283660) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126021967331868874) (lf 945832894541742092) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3187075) (lf 113257214492688))) (node (node (node (lf 11476885643) (lf 1116978477548290076) (lf 11476885643) (lf 11476885643)) (node (lf 96718788228421268288241696) (lf 107758515421222) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004680) (lf 1062960569982205988) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342675)) (node (node (lf 14429642899) (lf 1117010363385823278) (lf 14429642899) (lf 14429642899)) (node (lf 7315529803) (lf 1062972120760156228) (lf 7315529803) (lf 7315529803)) (node (lf 16980549875) (lf 936856480001851448) (lf 16980549875) (lf 16980549875)) (lf 89620398587928)) (node (node (lf 1826967) (lf 8265069196502723313736) (lf 1826967) (lf 1826967)) (node (lf 12470512453668770955282) (lf 882782497342259212) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 114852675792886373586534460) (lf 1062957271447470148) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 900803493189845008)) (node (node (lf 16443220147) (lf 891817738975625228) (lf 16443220147) (lf 16443220147)) (node (lf 1826911) (lf 846758097833099284) (lf 1826911) (lf 1826911)) (lf 3490077) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 90117) (lf 702645112269930520) (lf 90117) (lf 90117)) (node (lf 16376021140) (lf 1004413776973873164) (lf 16376021140) (lf 16376021140)) (node (lf 1843423) (lf 81370034929684) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 1140957189) (lf 9150404801462079504412) (lf 1140957189) (lf 1140957189)) (node (lf 614467) (lf 122609103093798) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 1098992666072973348) (lf 7449960491) (lf 7449960491)) (lf 3342681)) (node (node (lf 1677910037) (lf 1135026961187029038) (lf 1677910037) (lf 1677910037)) (node (lf 7315628107) (lf 936857580520210502) (lf 7315628107) (lf 7315628107)) (node (lf 16712114405) (lf 1098986069003108408) (lf 16712114405) (lf 16712114405)) (lf 1008913529116033048)) (node (node (lf 4362346525) (lf 963880278936961096) (lf 4362346525) (lf 4362346525)) (node (lf 14698569875) (lf 1062926485121433612) (lf 14698569875) (lf 14698569875)) (node (lf 9445872513900345131196) (lf 936857581124190278) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 83570400100368))) (node (node (node (lf 1335435) (lf 819738702581776408) (lf 1335435) (lf 1335435)) (node (lf 66524279136281) (lf 1098983321835044876) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 909808495569223700) (lf 876647) (lf 876647)) (lf 3277107)) (node (node (lf 1225023081257508878) (lf 9298059818845317169180) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 98531217785703672605851654) (lf 882798991828877354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484331) (lf 107758314094630) (lf 16980484331) (lf 16980484331)) (lf 3162467)) (node (node (lf 14698111115) (lf 900819988549009462) (lf 14698111115) (lf 14698111115)) (node (lf 61028197556295) (lf 122609103339594) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 6980075576) (lf 16577650871) (lf 16577650871)) (lf 102265520603182)) (node (node (lf 1400995) (lf 9298122896727891165262) (lf 1400995) (lf 1400995)) (node (lf 135804116066455) (lf 76972793724940) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105567) (lf 9002956978249003581520) (lf 2105567) (lf 2105567)) (lf 123151745138704))) (node (node (node (lf 1105927) (lf 900803495874592792) (lf 1105927) (lf 1105927)) (node (lf 1548349) (lf 81370840555540) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1098976173398310948) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 14161240211) (lf 102258876825646) (lf 14161240211) (lf 14161240211)) (node (lf 4899528773) (lf 114355585286200) (lf 4899528773) (lf 4899528773)) (node (lf 13577380161132188991568) (lf 7674728338052042227762) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3195253)) (node (node (lf 103914386186381) (lf 8265069188806141919290) (lf 103914386186381) (lf 103914386186381)) (node (lf 5436465225) (lf 115455701016658) (lf 5436465225) (lf 5436465225)) (node (lf 17181909238) (lf 8707755018878469062716) (lf 17181909238) (lf 17181909238)) (lf 10939662400)) (node (node (lf 15771984011) (lf 1008926170815397978) (lf 15771984011) (lf 15771984011)) (node (lf 1549304248956272712) (lf 891789698207891468) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 8658034801) (lf 138546787123216))) (node (node (node (lf 1138699) (lf 9298167903037351002136) (lf 1138699) (lf 1138699)) (node (lf 16980091037) (lf 12818645028) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 891820483057057828) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 1253525) (lf 981894675969933358) (lf 1253525) (lf 1253525)) (node (lf 129207314800843) (lf 1004413780731969604) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 9003074055346641010738) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)) (node (node (lf 1319067) (lf 1008923970718318656) (lf 1319067) (lf 1319067)) (node (lf 123709085573321) (lf 134148204068959) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926889558125) (lf 7674737355146901635140) (lf 70926889558125) (lf 70926889558125)) (lf 123156241973344)) (node (node (lf 11289920815357227327522) (lf 122604942049292) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510321755) (lf 9003074034455920082956) (lf 6510321755) (lf 6510321755)) (lf 3293453) (lf 1117010363385823248)))) (node (node (node (node (lf 155659) (lf 837753097467314200) (lf 155659) (lf 155659)) (node (lf 31339772796967) (lf 945860934504169484) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 7231970434992514236436) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 10537246853) (lf 9150422815860589019164) (lf 10537246853) (lf 10537246853)) (node (lf 1663171) (lf 122609640030246) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 134148204068900) (lf 16846266603) (lf 16846266603)) (lf 3178845)) (node (node (lf 10805780629) (lf 136347495825454) (lf 10805780629) (lf 10805780629)) (node (lf 7315529797) (lf 108864469794886) (lf 7315529797) (lf 7315529797)) (node (lf 2072821) (lf 936859778536783928) (lf 2072821) (lf 2072821)) (lf 89620667023388)) (node (node (lf 6509830169) (lf 981894677446475848) (lf 6509830169) (lf 6509830169)) (node (lf 16443400341) (lf 936825693676027916) (lf 16443400341) (lf 16443400341)) (node (lf 1153060609204256956) (lf 8707809067571555745862) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 837755296490422288))) (node (node (node (lf 1409392645) (lf 9150422813661565763608) (lf 1409392645) (lf 1409392645)) (node (lf 1405189058262908952) (lf 105013292875796) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892581) (lf 9002947938064399990804) (lf 1892581) (lf 1892581)) (lf 3506487)) (node (node (lf 1812111379) (lf 8043744272225569259548) (lf 1812111379) (lf 1812111379)) (node (lf 127007486189767) (lf 1062972119015325738) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 114356189265958) (lf 7584210991) (lf 7584210991)) (lf 3211625)) (node (node (lf 33537051025429) (lf 1116992771199991862) (lf 33537051025429) (lf 33537051025429)) (node (lf 131405666967755) (lf 1098989367538212938) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440295481) (lf 1099008059235991608) (lf 66528440295481) (lf 66528440295481)) (lf 10939662382)) (node (node (lf 1315106069256880132) (lf 9298140911126400680014) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1108007568553853078) (lf 7305757406889440149516) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056383) (lf 1062963868517335120) (lf 2056383) (lf 2056383)) (lf 100059853537296))) (node (node (node (lf 4765048839) (lf 8043708241229526974488) (lf 4765048839) (lf 4765048839)) (node (lf 68723839311901) (lf 12818104356) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 114354578456612) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 1243008891927830546) (lf 1008908577555300398) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 7047028807) (lf 134153237332024) (lf 7047028807) (lf 7047028807)) (node (lf 7852679251) (lf 9002902918560800620594) (lf 7852679251) (lf 7852679251)) (lf 3252619)) (node (node (lf 720662262378037388) (lf 9298276008120105762874) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 62128917192783) (lf 12818645084) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255135803) (lf 7748569363040101335100) (lf 8255135803) (lf 8255135803)) (lf 138551552344128)) (node (node (lf 1941675) (lf 1135030259722092640) (lf 1941675) (lf 1941675)) (node (lf 51133398278219) (lf 909804097522712588) (lf 51133398278219) (lf 51133398278219)) (lf 8657969217) (lf 1008916274136809488))) (node (node (node (lf 5033517067) (lf 85766202310684) (lf 5033517067) (lf 5033517067)) (node (lf 516155) (lf 134148203995172) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 107759119400996) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 3691192343) (lf 1135017065582231598) (lf 3691192343) (lf 3691192343)) (node (lf 1053962173398212802) (lf 107764958068804) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1675407239156768882) (lf 936852081955274808) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 102265520603152)) (node (node (lf 1826977) (lf 1117015860944044096) (lf 1826977) (lf 1826977)) (node (lf 15034097870) (lf 666609714423037964) (lf 15034097870) (lf 15034097870)) (node (lf 68727329235005) (lf 909834883848290372) (lf 68727329235005) (lf 68727329235005)) (lf 138549404860528)) (node (node (lf 12282388627) (lf 801717705861644300) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 1062930883167944724) (lf 6241869853) (lf 6241869853)) (lf 3522833) (lf 123152819290128)))) (node (node (node (node (lf 1138821) (lf 1008889885857529880) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123407757334) (lf 76972190040076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095471648) (lf 846758099980615700) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162411)) (node (node (lf 5301739535) (lf 85769423683612) (lf 5301739535) (lf 5301739535)) (node (lf 15369576645) (lf 6980100134) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 107756703383590) (lf 16846250187) (lf 16846250187)) (lf 3342685)) (node (node (lf 6107389979) (lf 7379535399074901999670) (lf 6107389979) (lf 6107389979)) (node (lf 7315529741) (lf 1098987168514957382) (lf 7315529741) (lf 7315529741)) (node (lf 16712130803) (lf 1098989367538040888) (lf 16712130803) (lf 16712130803)) (lf 963877533110681628)) (node (node (lf 10805813401) (lf 9150593976835685220424) (lf 10805813401) (lf 10805813401)) (node (lf 16376283284) (lf 9002812825677532119052) (lf 16376283284) (lf 16376283284)) (node (lf 1007727) (lf 936859779342139466) (lf 1007727) (lf 1007727)) (lf 1008892084880637968))) (node (node (node (lf 4630683653) (lf 963853888912883736) (lf 4630683653) (lf 4630683653)) (node (lf 94905178124558541550665754) (lf 882786897200971796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 1062930883168501780) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 5570453523) (lf 9298167905236374257692) (lf 5570453523) (lf 5570453523)) (node (lf 127008023109831) (lf 122607492628530) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407344877774) (lf 1099008059235991590) (lf 131407344877774) (lf 131407344877774)) (lf 3244397)) (node (node (lf 51129237020685) (lf 927843783054721082) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813078204559) (lf 122609505894480) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131065) (lf 7748515319844572790844) (lf 8121131065) (lf 8121131065)) (lf 1116999922186387510)) (node (node (lf 10847144907794593103878) (lf 981902374027870294) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510272537) (lf 846753702739410956) (lf 6510272537) (lf 6510272537)) (node (lf 1958111) (lf 1098993765584797778) (lf 1958111) (lf 1958111)) (lf 1116994970222805008))) (node (node (node (lf 13355835527) (lf 8265105198911463276568) (lf 13355835527) (lf 13355835527)) (node (lf 1423205656265465884) (lf 108858027065380) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7315693605) (lf 129749620293668) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 86321931657363) (lf 109955995140142) (lf 86321931657363) (lf 86321931657363)) (node (lf 114912455614661) (lf 936852082962071612) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846332147) (lf 936846585202606130) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 846764701413179532) (lf 1117002666804314176) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7583965257) (lf 129749620613212) (lf 7583965257) (lf 7583965257)) (node (lf 16980598971) (lf 9002947960054632546364) (lf 16980598971) (lf 16980598971)) (lf 1008919579315667022)) (node (node (lf 15906349197) (lf 107764958093380) (lf 15906349197) (lf 15906349197)) (node (lf 104576584825608357357895706) (lf 936825695286984716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018081) (lf 963883575726948368))) (node (node (node (lf 13624254603) (lf 981870486713909276) (lf 13624254603) (lf 13624254603)) (node (lf 1564855) (lf 14965735462) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 936859778536783908) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227987)) (node (node (lf 12282175639) (lf 1135020364117164078) (lf 12282175639) (lf 12282175639)) (node (lf 8634058124478159274122) (lf 107759119622212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028083) (lf 1098981670956531768) (lf 139104933028083) (lf 139104933028083)) (lf 136352529055760)) (node (node (lf 1826971) (lf 1135043453861691456) (lf 1826971) (lf 1826971)) (node (lf 12470512453668972421186) (lf 9002677717688710758412) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 114852675792889672658288700) (lf 8707800059272789360708) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 819738698689216528)) (node (node (lf 16308920467) (lf 882810539720867852) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057693) (lf 7231889370199221420052) (lf 68725987057693) (lf 68725987057693)) (lf 3326229) (lf 1135043453861691408)))) (node (node (node (node (lf 1138823) (lf 6863008534118911098904) (lf 1138823) (lf 1138823)) (node (lf 1107989974220161174) (lf 122604942589964) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153045214564843680) (lf 7674728321559367811092) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506479)) (node (node (lf 113259295359110) (lf 8043681221830785957916) (lf 113259295359110) (lf 113259295359110)) (node (lf 1630279) (lf 134153237332006) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 129749620293670) (lf 1941613) (lf 1941613)) (lf 3473761)) (node (node (lf 14698127515) (lf 100063074844726) (lf 14698127515) (lf 14698127515)) (node (lf 7315628045) (lf 111057050501194) (lf 7315628045) (lf 7315628045)) (node (lf 16577880279) (lf 1062963868517138488) (lf 16577880279) (lf 16577880279)) (lf 1116999920441557020)) (node (node (lf 303139) (lf 9298276015816687157320) (lf 303139) (lf 303139)) (node (lf 5839151175) (lf 909804095509299212) (lf 5839151175) (lf 5839151175)) (node (lf 115457138689183988937637950) (lf 1062960569982353482) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 4295344144))) (node (node (node (lf 1613957) (lf 1116976278525181976) (lf 1613957) (lf 1613957)) (node (lf 9224227824150620029098) (lf 945860935041040404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 103358119854116) (lf 1990891) (lf 1990891)) (lf 3277117)) (node (node (lf 14161191059) (lf 100059853537326) (lf 14161191059) (lf 14161191059)) (node (lf 8486430125394151096454) (lf 107764957872184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380161132323242088) (lf 9003074050948594499626) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 1116994970222854202) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8781650092566125297806) (lf 1062972121565462608) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140754200477940) (lf 7453376421863937851452) (lf 140754200477940) (lf 140754200477940)) (lf 113262784528448)) (node (node (lf 10994736874783047434250) (lf 9150593984532266614870) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120967241) (lf 7674728317161321299980) (lf 8120967241) (lf 8120967241)) (node (lf 8658067577) (lf 1099008059235991644) (lf 8658067577) (lf 8658067577)) (lf 117653516058640))) (node (node (node (lf 1253509) (lf 9150566928849641881624) (lf 1253509) (lf 1253509)) (node (lf 12685107357) (lf 115455096930340) (lf 12685107357) (lf 12685107357)) (node (lf 16443613413) (lf 936852081955274788) (lf 16443613413) (lf 16443613413)) (lf 3227975)) (node (node (lf 86321931657349) (lf 123151745286190) (lf 86321931657349) (lf 86321931657349)) (node (lf 114362699792580) (lf 1098981670956818492) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577880243) (lf 9002956961756329164850) (lf 16577880243) (lf 16577880243)) (lf 3539325)) (node (node (lf 221199) (lf 1008919572671742016) (lf 221199) (lf 221199)) (node (lf 7583965201) (lf 129755190755432) (lf 7583965201) (lf 7583965201)) (node (lf 16846250171) (lf 1098981670956793916) (lf 16846250171) (lf 16846250171)) (lf 1135024766928781398)) (node (node (lf 11142328850567594852366) (lf 1004384090159480844) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999919527894007962) (lf 76972794019852) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195139) (lf 1117005965339246608))) (node (node (node (lf 13624369291) (lf 1134992876326207516) (lf 13624369291) (lf 13624369291)) (node (lf 11806492703664705601568) (lf 122608700391462) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860028488) (lf 945870276460675108) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178841)) (node (node (lf 12282159239) (lf 1135024762163740718) (lf 12282159239) (lf 12282159239)) (node (lf 5436432397) (lf 1098986074036666436) (lf 5436432397) (lf 5436432397)) (node (lf 16980549875) (lf 945863679390810168) (lf 16980549875) (lf 16980549875)) (lf 878301993096364056)) (node (node (lf 1564815) (lf 927851481917931592) (lf 1564815) (lf 1564815)) (node (lf 14698602707) (lf 909804095509135372) (lf 14698602707) (lf 14698602707)) (node (lf 139105067245805) (lf 1062957271447568452) (lf 139105067245805) (lf 139105067245805)) (lf 927825091356721168)) (node (node (lf 16443138197) (lf 891789698409218060) (lf 16443138197) (lf 16443138197)) (node (lf 794719) (lf 882786895388934164) (lf 794719) (lf 794719)) (lf 3522845) (lf 702645109048705048))))) (node (node (node (node (node (lf 155653) (lf 9150287705672744402968) (lf 155653) (lf 155653)) (node (lf 134153036513428) (lf 936853735249412108) (lf 134153036513428) (lf 134153036513428)) (node (lf 1827035) (lf 81370840236052) (lf 1827035) (lf 1827035)) (lf 3178789)) (node (node (lf 1946296333) (lf 7379535384781250838556) (lf 1946296333) (lf 1946296333)) (node (lf 680003) (lf 114362027737126) (lf 680003) (lf 680003)) (node (lf 8255266859) (lf 6980075556) (lf 8255266859) (lf 8255266859)) (lf 3359067)) (node (node (lf 3825410069) (lf 123152819290158) (lf 3825410069) (lf 3825410069)) (node (lf 6241738765) (lf 945864779774967878) (lf 6241738765) (lf 6241738765)) (node (lf 16712114405) (lf 108857825738808) (lf 16712114405) (lf 16712114405)) (lf 107212585173016)) (node (node (lf 6509830173) (lf 9150548940839411433544) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 76969572352012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153060609606975676) (lf 8707800060372300988486) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1116976278524854288))) (node (node (node (lf 1597579) (lf 9297978751853001097240) (lf 1597579) (lf 1597579)) (node (lf 66524816023577) (lf 1098955282677751820) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 9002920916466635718676) (lf 942183) (lf 942183)) (lf 3326259)) (node (node (lf 1225023081257508876) (lf 7896134290838605381660) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 98531217821732469624815622) (lf 93464864456746) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 107759119400998) (lf 16980484325) (lf 16980484325)) (lf 3195235)) (node (node (lf 14698373275) (lf 9150485880549023481910) (lf 14698373275) (lf 14698373275)) (node (lf 43435743043599) (lf 1062960575552520266) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150697582724241866934) (lf 129749620588600) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 10939269166)) (node (node (lf 1466531) (lf 8265123242996786741326) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 1062926485121597452) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105535) (lf 114356189364304) (lf 2105535) (lf 2105535)) (lf 7516569616))) (node (node (node (lf 2617368583) (lf 9150485864056349065240) (lf 2617368583) (lf 2617368583)) (node (lf 35738222026781) (lf 1062954525352886292) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 103358120001572) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 14161436819) (lf 900822184887795758) (lf 14161436819) (lf 14161436819)) (node (lf 57729259987013) (lf 6174531640) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990771) (lf 882803389674061874) (lf 1990771) (lf 1990771)) (lf 3277173)) (node (node (lf 88521223348365) (lf 9298086856935755857978) (lf 88521223348365) (lf 88521223348365)) (node (lf 6510223439) (lf 1062972121699680338) (lf 6510223439) (lf 6510223439)) (node (lf 17181909236) (lf 7674755365147364638780) (lf 17181909236) (lf 17181909236)) (lf 13087146048)) (node (node (lf 1053944578863022218) (lf 9150593986731289870426) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1549291054145536024) (lf 891789699013197836) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 8658034785) (lf 927851479636181008))) (node (node (node (lf 1812045835) (lf 1116976278525575192) (lf 1812045835) (lf 1812045835)) (node (lf 16980091037) (lf 6980100132) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 909834881834975268) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 1286293) (lf 1008916274136809518) (lf 1286293) (lf 1286293)) (node (lf 120410416439435) (lf 936856481008582724) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 882808885621522488) (lf 2007157) (lf 2007157)) (lf 3539327)) (node (node (lf 1319063) (lf 1117010363385823296) (lf 1319063) (lf 1319063)) (node (lf 123159329751240) (lf 1099008059235991647) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926889558077) (lf 891820485338775620) (lf 70926889558077) (lf 70926889558077)) (lf 1117015865977405536)) (node (node (lf 11289920813158002606098) (lf 860280996711710732) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 882786895388770324) (lf 68725987057755) (lf 68725987057755)) (lf 3375377) (lf 1135024762163740688)))) (node (node (node (node (lf 286739) (lf 83567179055128) (lf 286739) (lf 286739)) (node (lf 31339772698647) (lf 945832893937762316) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321745) (lf 7305757411287486660628) (lf 6510321745) (lf 6510321745)) (lf 3309861)) (node (node (lf 85771370446980) (lf 900805692213428252) (lf 85771370446980) (lf 85771370446980)) (node (lf 1728707) (lf 12818546726) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1099008059235991588) (lf 15906726091) (lf 15906726091)) (lf 3244381)) (node (node (lf 87971199107220) (lf 138546787516462) (lf 87971199107220) (lf 87971199107220)) (node (lf 5436383245) (lf 108858631249990) (lf 5436383245) (lf 5436383245)) (node (lf 2007269) (lf 111056849027128) (lf 2007269) (lf 2007269)) (lf 89620667170844)) (node (node (lf 4362346513) (lf 9150566955237920948296) (lf 4362346513) (lf 4362346513)) (node (lf 16443285653) (lf 1062926485121449996) (lf 16443285653) (lf 16443285653)) (node (lf 1056891) (lf 1062958370959097926) (lf 1056891) (lf 1056891)) (lf 85766202163216))) (node (node (node (lf 2483134469) (lf 9297996766251510611992) (lf 2483134469) (lf 2483134469)) (node (lf 1405189058732695576) (lf 81370236256276) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1925349) (lf 81370840530964) (lf 1925349) (lf 1925349)) (lf 3522871)) (node (node (lf 3422724115) (lf 8265105201110486532124) (lf 3422724115) (lf 3422724115)) (node (lf 113812943986823) (lf 882810542271004722) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 1062963868517138470) (lf 7449731119) (lf 7449731119)) (lf 3260777)) (node (node (lf 18143888187405) (lf 1135007169977909302) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912858300559) (lf 1099000918181838922) (lf 114912858300559) (lf 114912858300559)) (node (lf 8658034805) (lf 7305793462074738245692) (lf 8658034805) (lf 8658034805)) (lf 136350381572142)) (node (node (lf 1315106069256880132) (lf 1008919573745631310) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9076798001593970114710) (lf 7674692288364302270476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 1098992666073170000) (lf 2023663) (lf 2023663)) (lf 900819985864507408))) (node (node (node (lf 1171591) (lf 8265069170114444247064) (lf 1171591) (lf 1171591)) (node (lf 1423172670715281436) (lf 14965588004) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7047258149) (lf 115454224302116) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 1243006692703223812) (lf 102262098051118) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 5436416069) (lf 882810542942093372) (lf 5436416069) (lf 5436416069)) (node (lf 7852679219) (lf 909824987438334002) (lf 7852679219) (lf 7852679219)) (lf 3449251)) (node (node (lf 846764701413228692) (lf 927851479636181056) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 53331750412305) (lf 6980100188) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599027) (lf 936852082760745020) (lf 16980599027) (lf 16980599027)) (lf 1008916278633300040)) (node (node (lf 1548429) (lf 9298276029010826690656) (lf 1548429) (lf 1548429)) (node (lf 67626206978123) (lf 8707773006888699510796) (lf 67626206978123) (lf 67626206978123)) (lf 8657838145) (lf 109958679560208))) (node (node (node (lf 9597722763) (lf 900805692213280796) (lf 9597722763) (lf 9597722763)) (node (lf 516151) (lf 105015306240038) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1062957271447273508) (lf 16577781959) (lf 16577781959)) (lf 3490127)) (node (node (lf 5838675991) (lf 981897974504865838) (lf 5838675991) (lf 5838675991)) (node (lf 981897982089117834) (lf 107758515617860) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1675405039932162148) (lf 103360267518008) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 10939269136)) (node (node (lf 1269911) (lf 1135030259721961536) (lf 1269911) (lf 1269911)) (node (lf 123159329751240) (lf 6936642381429482881036) (lf 123159329751240) (lf 123159329751240)) (node (lf 68726792364093) (lf 8707773037675025088580) (lf 68726792364093) (lf 68726792364093)) (lf 1135043458626453624)) (node (node (lf 16308953267) (lf 105012756152332) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605853) (lf 1098959680723779604) (lf 68725718605853) (lf 68725718605853)) (lf 3178773) (lf 1117015860944044048)))) (node (node (node (node (lf 1204357) (lf 83570400280600) (lf 1204357) (lf 1204357)) (node (lf 135801968418967) (lf 122604942491660) (lf 135801968418967) (lf 135801968418967)) (node (lf 140752589668560) (lf 846758100785922068) (lf 140752589668560) (lf 140752589668560)) (lf 3244331)) (node (node (lf 5301985295) (lf 1116978477548437532) (lf 5301985295) (lf 5301985295)) (node (lf 13490495621) (lf 129755190755366) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 114354578456614) (lf 16846250155) (lf 16846250155)) (lf 3318163)) (node (node (lf 10537361555) (lf 9150422830154240180278) (lf 10537361555) (lf 10537361555)) (node (lf 7315628101) (lf 936859779543466058) (lf 7315628101) (lf 7315628101)) (node (lf 16712130791) (lf 945870276460675128) (lf 16712130791) (lf 16712130791)) (lf 981891931620196380)) (node (node (lf 15100813469) (lf 9298167929425630068808) (lf 15100813469) (lf 15100813469)) (node (lf 134154513055892) (lf 846753699786588172) (lf 134154513055892) (lf 134154513055892)) (node (lf 1007711) (lf 936859780147445834) (lf 1007711) (lf 1007711)) (lf 1116978477548142608))) (node (node (node (lf 4630814725) (lf 981868287690801176) (lf 4630814725) (lf 4630814725)) (node (lf 103916399648939) (lf 891794096455729172) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 1098959680724336660) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 10134659219) (lf 1116978477548830748) (lf 10134659219) (lf 10134659219)) (node (lf 118211393151111) (lf 105015306682418) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129856946281) (lf 882798990016839722) (lf 62129856946281) (lf 62129856946281)) (lf 3285391)) (node (node (lf 51131384569877) (lf 981886979388473402) (lf 51131384569877) (lf 51131384569877)) (node (lf 131405532717199) (lf 114362027933776) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926621024313) (lf 882808887232200764) (lf 70926621024313) (lf 70926621024313)) (lf 107214866481210)) (node (node (lf 10847144912192639614982) (lf 9150566962934502342742) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8120885321) (lf 8707709956493916209164) (lf 8120885321) (lf 8120885321)) (node (lf 1958079) (lf 9003074072938827055186) (lf 1958079) (lf 1958079)) (lf 1135009369000722448))) (node (node (node (lf 13355901063) (lf 963853890657894424) (lf 13355901063) (lf 13355901063)) (node (lf 1548475) (lf 111057050353700) (lf 1548475) (lf 1548475)) (node (lf 7852564549) (lf 134148203675684) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 10268876947) (lf 113254932676654) (lf 10268876947) (lf 10268876947)) (node (lf 13490512069) (lf 103360469106748) (lf 13490512069) (lf 13490512069)) (node (lf 16443662547) (lf 936846586007912498) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 270363) (lf 1135017065582231616) (lf 270363) (lf 270363)) (node (lf 5436416017) (lf 129757338239068) (lf 5436416017) (lf 5436416017)) (node (lf 16846315739) (lf 945859282015502396) (lf 16846315739) (lf 16846315739)) (lf 1008923975214694486)) (node (node (lf 129754989936780) (lf 14966030399) (lf 129754989936780) (lf 129754989936780)) (node (lf 138003407855819) (lf 8707800028486463782924) (lf 138003407855819) (lf 138003407855819)) (lf 141304157634784) (lf 981897974504865808))) (node (node (node (lf 11476787339) (lf 1008892084880785436) (lf 11476787339) (lf 11476787339)) (node (lf 35738222010401) (lf 105015977410598) (lf 35738222010401) (lf 35738222010401)) (node (lf 13282196226605860044900) (lf 111056849027108) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277139)) (node (node (lf 14429659287) (lf 1008923970718318638) (lf 14429659287) (lf 14429659287)) (node (lf 5436432453) (lf 1062957277017636932) (lf 5436432453) (lf 5436432453)) (node (lf 16712114419) (lf 891820483057057848) (lf 16712114419) (lf 16712114419)) (lf 138549404860432)) (node (node (lf 1237135) (lf 7896134315027861192776) (lf 1237135) (lf 1237135)) (node (lf 12470404365078690807826) (lf 76969572335628) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 114852675792889672121417788) (lf 9002947964452679057476) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 837753097467133968)) (node (node (lf 8929061901273685835922) (lf 882782499154460684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369885) (lf 801722103706828820) (lf 8389369885) (lf 8389369885)) (lf 3424537) (lf 702645107840745496)))) (node (node (node (node (lf 1204359) (lf 819738699360550936) (lf 1204359) (lf 1204359)) (node (lf 135252682399894) (lf 1062954524816015372) (lf 135252682399894) (lf 135252682399894)) (node (lf 843877) (lf 882786897804951572) (lf 843877) (lf 843877)) (lf 3522863)) (node (node (lf 1224996691971784716) (lf 8265042150715703230492) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 47834057990151) (lf 134148203995174) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 891820483057057830) (lf 68727060930667) (lf 68727060930667)) (lf 3490145)) (node (node (lf 12550627475) (lf 1116992771199598646) (lf 12550627475) (lf 12550627475)) (node (lf 12249124504285802479684) (lf 122609103241290) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16577880247) (lf 1098992666072973368) (lf 16577880247) (lf 16577880247)) (lf 1134996726765027356)) (node (node (lf 319523) (lf 8265105228598277226574) (lf 319523) (lf 319523)) (node (lf 5839151127) (lf 936825693676175372) (lf 5839151127) (lf 5839151127)) (node (lf 2105595) (lf 1098989367538286666) (lf 2105595) (lf 2105595)) (lf 109955994992656))) (node (node (node (lf 10000375941) (lf 1134990677303099416) (lf 10000375941) (lf 10000375941)) (node (lf 9224227824150620029082) (lf 945837291984273428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 114354578309156) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 12013723795) (lf 900819985864507438) (lf 12013723795) (lf 12013723795)) (node (lf 8486466154191170060422) (lf 107758515421240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577312605488510992464) (lf 882803388063350834) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506545)) (node (node (lf 85837127663780156267462668) (lf 900822187572265018) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8781650092566125265038) (lf 1098992666073096272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140754200477940) (lf 7674737350748855124028) (lf 140754200477940) (lf 140754200477940)) (lf 117660831105088)) (node (node (lf 10994736881380117200906) (lf 9298167937122211463254) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510157849) (lf 882782498953134092) (lf 6510157849) (lf 6510157849)) (node (lf 8658067569) (lf 1099008059235991656) (lf 8658067569) (lf 8658067569)) (lf 123151745286160))) (node (node (node (lf 1646725) (lf 9298140881439586730008) (lf 1646725) (lf 1646725)) (node (lf 16980091067) (lf 12818546724) (lf 16980091067) (lf 16980091067)) (node (lf 15906676933) (lf 103360267517988) (lf 15906676933) (lf 15906676933)) (lf 3260743)) (node (node (lf 10537345173) (lf 7516717102) (lf 10537345173) (lf 10537345173)) (node (lf 1663051) (lf 891820484734795844) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 97863514947634) (lf 16846315731) (lf 16846315731)) (lf 3359103)) (node (node (lf 778267) (lf 113257214492736) (lf 778267) (lf 778267)) (node (lf 53331750363153) (lf 129749620686943) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846119099) (lf 1062952873401057340) (lf 16846119099) (lf 16846119099)) (lf 1008926174237950042)) (node (node (lf 11142328850567594819598) (lf 105012755988492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1126021967331868826) (lf 1062926485121892364) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3219847) (lf 981902372551442448))) (node (node (node (lf 13624500363) (lf 6863008536317934354460) (lf 13624500363) (lf 13624500363)) (node (lf 11806492703664705568800) (lf 108864469516326) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 114355383959588) (lf 1925227) (lf 1925227)) (lf 3211609)) (node (node (lf 14429642887) (lf 1008926169741606958) (lf 14429642887) (lf 14429642887)) (node (lf 6241738821) (lf 1098986069003329604) (lf 6241738821) (lf 6241738821)) (node (lf 2007283) (lf 107758314094648) (lf 2007283) (lf 2007283)) (lf 107212584779800)) (node (node (lf 8191210140627507527822) (lf 9150512912042392404040) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16309215443) (lf 936825693676011532) (lf 16309215443) (lf 16309215443)) (node (lf 141304224719085) (lf 1098986069003403332) (lf 141304224719085) (lf 141304224719085)) (lf 963853888912556048)) (node (node (lf 16443220117) (lf 1004411577950584844) (lf 16443220117) (lf 16443220117)) (node (lf 778331) (lf 891794094777892884) (lf 778331) (lf 778331)) (lf 3408159) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 286725) (lf 9297861658262689251352) (lf 286725) (lf 286725)) (node (lf 16376103060) (lf 936825694683004940) (lf 16376103060) (lf 16376103060)) (node (lf 1827031) (lf 1062930883168108564) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 9887580933094851559428) (lf 8264979100320919928860) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1614019) (lf 122609505796134) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 129749620588580) (lf 7181262891) (lf 7181262891)) (lf 3391835)) (node (node (lf 10330428900450345598996) (lf 1117015860944044078) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7315480589) (lf 108858027245638) (lf 7315480589) (lf 7315480589)) (node (lf 2040053) (lf 108858631045176) (lf 2040053) (lf 2040053)) (lf 1116999920173121560)) (node (node (lf 2214797329) (lf 9298122893429356281928) (lf 2214797329) (lf 2214797329)) (node (lf 16443400389) (lf 846753699786440716) (lf 16443400389) (lf 16443400389)) (node (lf 1153060609606910140) (lf 9002947965552190685254) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1134990677302771728))) (node (node (node (lf 7158066364012550996100) (lf 837753097870065688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1405158271937331224) (lf 1099000914021089292) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942187) (lf 936830092528189460) (lf 942187) (lf 942187)) (lf 3359031)) (node (node (lf 1204243) (lf 8043708243428550230044) (lf 1204243) (lf 1204243)) (node (lf 98531217821735768159698950) (lf 122606955757610) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 138554371817700) (lf 1062957271447273510) (lf 138554371817700) (lf 138554371817700)) (lf 3342691)) (node (node (lf 1286173) (lf 9298059833138968330294) (lf 1286173) (lf 1286173)) (node (lf 100949364644900102929465358) (lf 1062960569982378058) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2039929) (lf 134148203970616) (lf 2039929) (lf 2039929)) (lf 13086752814)) (node (node (lf 160531180961796) (lf 981897975981359182) (lf 160531180961796) (lf 160531180961796)) (node (lf 999917328870719638) (lf 1098955282677432332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056439) (lf 1062963868517236816) (lf 2056439) (lf 2056439)) (lf 136347495284752))) (node (node (node (lf 4764852231) (lf 9298059816646293913624) (lf 4764852231) (lf 4764852231)) (node (lf 68723839311931) (lf 1062972117538930708) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 107756703383588) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 927843783054671918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5436416071) (lf 12818546744) (lf 5436416071) (lf 5436416071)) (node (lf 7986913395) (lf 9002893911361545863218) (lf 7986913395) (lf 7986913395)) (lf 3309941)) (node (node (lf 103914654638221) (lf 9298167921729048674362) (lf 103914654638221) (lf 103914654638221)) (node (lf 7583965263) (lf 1098993770618060882) (lf 7583965263) (lf 7583965263)) (node (lf 8389615707) (lf 909830485801779260) (lf 8389615707) (lf 8389615707)) (lf 136352529055808)) (node (node (lf 1548459) (lf 9298276025712291807322) (lf 1548459) (lf 1548459)) (node (lf 1549304248956157976) (lf 7674755338759085572108) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 8658034753) (lf 963880277192015888))) (node (node (node (lf 2885787659) (lf 9298275989428408090648) (lf 2885787659) (lf 2885787659)) (node (lf 1564735) (lf 129755190755364) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 936856480001851428) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 1220741) (lf 109958679560238) (lf 1220741) (lf 1220741)) (node (lf 129206509461643) (lf 945863686705791044) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250681444) (lf 891816085010481208) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212584452112)) (node (node (lf 1319055) (lf 1135026961187029056) (lf 1319055) (lf 1319055)) (node (lf 123159329751240) (lf 1099008066416705644) (lf 123159329751240) (lf 123159329751240)) (node (lf 68727329366109) (lf 7674755369545411149892) (lf 68727329366109) (lf 68727329366109)) (lf 1135030264486920288)) (node (node (lf 11289920815357025861650) (lf 765688908842614796) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 909808493555646484) (lf 53332555816989) (lf 53332555816989)) (lf 3457297) (lf 1008926169741606928)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912736280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 65424767508519) (lf 1004418175020449804) (lf 65424767508519) (lf 65424767508519)) (node (lf 8657838173) (lf 7453331363877431509012) (lf 8657838173) (lf 8657838173)) (lf 3326245)) (node (node (lf 1171471) (lf 927827290380304412) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 14966030374) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 936846584397053990) (lf 16040943819) (lf 16040943819)) (lf 3277149)) (node (node (lf 3959660571) (lf 1135043453861691438) (lf 3959660571) (lf 3959660571)) (node (lf 7315628113) (lf 1062958370959122502) (lf 7315628113) (lf 7315628113)) (node (lf 2023543) (lf 111057654333496) (lf 2023543) (lf 2023543)) (lf 107212853215260)) (node (node (lf 6509830161) (lf 9298140907827865796680) (lf 6509830161) (lf 6509830161)) (node (lf 16376283332) (lf 801717703244398604) (lf 16376283332) (lf 16376283332)) (node (lf 1056879) (lf 1098987168515031110) (lf 1056879) (lf 1056879)) (lf 900805692213133328))) (node (node (node (lf 4630618117) (lf 900803493190172696) (lf 4630618117) (lf 4630618117)) (node (lf 1531963) (lf 860290892853379092) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1062930883168403476) (lf 1990885) (lf 1990885)) (lf 3211577)) (node (node (lf 5570207763) (lf 9150548916650155622428) (lf 5570207763) (lf 5570207763)) (node (lf 127008023060679) (lf 882803389875388466) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943823) (lf 1098992666072973350) (lf 16040943823) (lf 16040943823)) (lf 3309929)) (node (node (lf 33537319477261) (lf 9298276005921082507318) (lf 33537319477261) (lf 33537319477261)) (node (lf 114912858267791) (lf 945870277333106768) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131113) (lf 7453367414664683094076) (lf 8121131113) (lf 8121131113)) (lf 138549404860462)) (node (node (lf 1315106069256880132) (lf 9150593980134220103758) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510272585) (lf 7748479264659274694668) (lf 6510272585) (lf 6510272585)) (node (lf 2023647) (lf 9003074071839315427408) (lf 2023647) (lf 2023647)) (lf 1116992771199516688))) (node (node (node (lf 1237127) (lf 927825093638864920) (lf 1237127) (lf 1237127)) (node (lf 1423205656265465914) (lf 107764957872164) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852630117) (lf 6174474276) (lf 7852630117) (lf 7852630117)) (lf 3195205)) (node (node (lf 1243008891726479364) (lf 1116994970222805038) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7047028805) (lf 882808887433527356) (lf 7047028805) (lf 7047028805)) (node (lf 7718199347) (lf 9002920932959310135346) (lf 7718199347) (lf 7718199347)) (lf 3539321)) (node (node (lf 846764701413228684) (lf 1008916274136809536) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 62127843434513) (lf 14966128732) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980599019) (lf 936852083566051388) (lf 16980599019) (lf 16980599019)) (lf 963883580894396494)) (node (node (lf 1941693) (lf 1135043453861691504) (lf 1941693) (lf 1941693)) (node (lf 51133398212635) (lf 7748569336651822268428) (lf 51133398212635) (lf 51133398212635)) (lf 17249050873) (lf 1117002666804314128))) (node (node (node (lf 10403029131) (lf 927827290380156956) (lf 10403029131) (lf 10403029131)) (node (lf 516143) (lf 122607492284454) (lf 516143) (lf 516143)) (node (lf 135255904018630) (lf 936857579513495588) (lf 135255904018630) (lf 135255904018630)) (lf 3162451)) (node (node (lf 10268893331) (lf 1008919572671741998) (lf 10268893331) (lf 10268893331)) (node (lf 1053955576127045770) (lf 122608700588100) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1675407238955417700) (lf 103361072824376) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 13086752784)) (node (node (lf 1269903) (lf 136347495825472) (lf 1269903) (lf 1269903)) (node (lf 15034097864) (lf 7674512144379207122956) (lf 15034097864) (lf 15034097864)) (node (lf 114852675792889672658419804) (lf 936856480807256132) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 702645106632753168)) (node (node (lf 12550824083) (lf 860290892316508172) (lf 12550824083) (lf 12550824083)) (node (lf 8389402717) (lf 882786895388786708) (lf 8389402717) (lf 8389402717)) (lf 3277077) (lf 136347495825424)))) (node (node (node (node (lf 1335429) (lf 1116976278525034520) (lf 1335429) (lf 1335429)) (node (lf 104465887019158) (lf 105012756545548) (lf 104465887019158) (lf 104465887019158)) (node (lf 123709957996704) (lf 8707709960891962720276) (lf 123709957996704) (lf 123709957996704)) (lf 3359023)) (node (node (lf 13892706443) (lf 7600959364060951412764) (lf 13892706443) (lf 13892706443)) (node (lf 15369543813) (lf 129749620613158) (lf 15369543813) (lf 15369543813)) (node (lf 15772246187) (lf 6174474278) (lf 15772246187) (lf 15772246187)) (lf 3375457)) (node (node (lf 10537361547) (lf 900819985864589366) (lf 10537361547) (lf 10537361547)) (node (lf 6241689613) (lf 1004417079669555274) (lf 6241689613) (lf 6241689613)) (node (lf 16712130775) (lf 114355383959608) (lf 16712130775) (lf 16712130775)) (lf 1008913529384468508)) (node (node (lf 15100813465) (lf 1117002666804641864) (lf 15100813465) (lf 15100813465)) (node (lf 16376168596) (lf 882782497342423052) (lf 16376168596) (lf 16376168596)) (node (lf 974943) (lf 8707800062571324244042) (lf 974943) (lf 974943)) (lf 1134992876326060048))) (node (node (node (lf 1155205) (lf 1008889885857677336) (lf 1155205) (lf 1155205)) (node (lf 103916399648923) (lf 1004413777510744084) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 9003074038853966594068) (lf 1892547) (lf 1892547)) (lf 3178813)) (node (node (lf 10403094675) (lf 1134992876326748188) (lf 10403094675) (lf 10403094675)) (node (lf 8486466157489772093634) (lf 1062972119552196658) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722695761) (lf 7674728333653995716650) (lf 62129722695761) (lf 62129722695761)) (lf 3375473)) (node (node (lf 51131384569869) (lf 1008908577555349562) (lf 51131384569869) (lf 51131384569869)) (node (lf 8781650092566125297862) (lf 114356189388880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121032761) (lf 882808888037507132) (lf 8121032761) (lf 8121032761)) (lf 102265521045562)) (node (node (lf 1400875) (lf 9298140915524447191126) (lf 1400875) (lf 1400875)) (node (lf 5839069209) (lf 9002857861673805905932) (lf 5839069209) (lf 5839069209)) (node (lf 9445859000902036996286) (lf 129749620686940) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 109955995140112))) (node (node (node (lf 1253511) (lf 9150548914451132366872) (lf 1253511) (lf 1253511)) (node (lf 12685107357) (lf 114362027737124) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 882808885621522468) (lf 7852564517) (lf 7852564517)) (lf 3162439)) (node (node (lf 10537312403) (lf 117653516058670) (lf 10537312403) (lf 10537312403)) (node (lf 14027399367) (lf 122608163717180) (lf 14027399367) (lf 14027399367)) (node (lf 16443662515) (lf 9002947954557074407474) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 270351) (lf 963883575726948416) (lf 270351) (lf 270351)) (node (lf 7584096337) (lf 134148203995228) (lf 7584096337) (lf 7584096337)) (node (lf 16846315707) (lf 103361073086524) (lf 16846315707) (lf 16846315707)) (lf 117658683834454)) (node (node (lf 25841409253391) (lf 860268902083624972) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410684874907) (lf 9002947933666353479692) (lf 120410684874907) (lf 120410684874907)) (lf 3162371) (lf 1008919572671741968))) (node (node (node (lf 13624270987) (lf 85769423536156) (lf 13624270987) (lf 13624270987)) (node (lf 70922862567481) (lf 107764957872166) (lf 70922862567481) (lf 70922862567481)) (node (lf 13282160193960349040712) (lf 111057654333476) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293523)) (node (node (lf 12282159251) (lf 117655261069358) (lf 12282159251) (lf 12282159251)) (node (lf 6241787979) (lf 1062957271447494724) (lf 6241787979) (lf 6241787979)) (node (lf 16712114419) (lf 909834881834975288) (lf 16712114419) (lf 16712114419)) (lf 878287699444989976)) (node (node (lf 1564823) (lf 8043708267617806041160) (lf 1564823) (lf 1564823)) (node (lf 12470512451469747699730) (lf 846753699786424332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 114852565098911132447113276) (lf 107759119597636) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 83567178874896)) (node (node (lf 12685041813) (lf 1004410478438940684) (lf 12685041813) (lf 12685041813)) (node (lf 12839492374438441861148) (lf 9002812830075578630164) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3391773) (lf 6715317487938654404632)))) (node (node (node (node (lf 1335431) (lf 7379517368183718068248) (lf 1335431) (lf 1335431)) (node (lf 35737953558553) (lf 1062926485121916940) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 9002893894868871446548) (lf 876645) (lf 876645)) (lf 3162419)) (node (node (lf 1225023080250851340) (lf 900805694897848348) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 98531217821735768226848834) (lf 134155384815654) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389533805) (lf 909834881834975270) (lf 8389533805) (lf 8389533805)) (lf 3514795)) (node (node (lf 14698111123) (lf 1135007169977516086) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 111063493050442) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 115454895603768) (lf 16577781975) (lf 16577781975)) (lf 1135014318951071772)) (node (node (lf 352291) (lf 963883577471844430) (lf 352291) (lf 352291)) (node (lf 7986667591) (lf 945832893065134092) (lf 7986667591) (lf 7986667591)) (node (lf 2105591) (lf 9003074068540780544074) (lf 2105591) (lf 2105591)) (lf 117653515911184))) (node (node (node (lf 13221601413) (lf 7896107267041817853976) (lf 13221601413) (lf 13221601413)) (node (lf 9224227824150619963546) (lf 81370236551188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 936846584397053988) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 14161207443) (lf 100063074762798) (lf 14161207443) (lf 14161207443)) (node (lf 8486466157489704943750) (lf 108858027065400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242064) (lf 936846584397103154) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539313)) (node (node (lf 85837127663781805736230924) (lf 9150485882748046737466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8781650092016033906830) (lf 122609640112210) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140754200477940) (lf 891816086486958140) (lf 140754200477940) (lf 140754200477940)) (lf 119859854393408)) (node (node (lf 12550758539) (lf 1117010363386036310) (lf 12550758539) (lf 12550758539)) (node (lf 8120967193) (lf 882782499758440460) (lf 8120967193) (lf 8120967193)) (lf 8658067553) (lf 7516717072))) (node (node (node (lf 1646745) (lf 1008889886931681304) (lf 1646745) (lf 1646745)) (node (lf 1548445) (lf 6376095780) (lf 1548445) (lf 1548445)) (node (lf 16443547845) (lf 1062952873400696868) (lf 16443547845) (lf 16443547845)) (lf 3293511)) (node (node (lf 10537345173) (lf 136347495432238) (lf 10537345173) (lf 10537345173)) (node (lf 6107553867) (lf 909834889686761540) (lf 6107553867) (lf 6107553867)) (node (lf 16846315699) (lf 1098976173398655026) (lf 16846315699) (lf 16846315699)) (lf 3383707)) (node (node (lf 188431) (lf 1135020364117164096) (lf 188431) (lf 188431)) (node (lf 62127843385361) (lf 129757338239080) (lf 62127843385361) (lf 62127843385361)) (node (lf 2072701) (lf 1098981670956892220) (lf 2072701) (lf 2072701)) (lf 1008926176385433690)) (node (node (lf 1466419) (lf 76972189581324) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 1062926485121990668) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3285391) (lf 1008923970718318608))) (node (node (node (lf 7453250302387237781643) (lf 819740898383806492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 565315) (lf 122608834625574) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 114356189265956) (lf 7315742795) (lf 7315742795)) (lf 3277145)) (node (node (lf 14429905047) (lf 119854284357678) (lf 14429905047) (lf 14429905047)) (node (lf 7315480645) (lf 909835982755938374) (lf 7315480645) (lf 7315480645)) (node (lf 16980582645) (lf 107759119401016) (lf 16980582645) (lf 16980582645)) (lf 963859940656201752)) (node (node (lf 2214830105) (lf 8043744296414825070664) (lf 2214830105) (lf 2214830105)) (node (lf 14430134419) (lf 76971988254732) (lf 14430134419) (lf 14430134419)) (node (lf 139104664527037) (lf 9003074065242245660740) (lf 139104664527037) (lf 139104664527037)) (lf 981868287690473488)) (node (node (lf 12617924756) (lf 909832137485139980) (lf 12617924756) (lf 12617924756)) (node (lf 778327) (lf 909808493555810324) (lf 778327) (lf 778327)) (lf 3440927) (lf 7895909108658213191704))))))
set_option maxRecDepth 524288 in
private def p20408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ae33585e49c07177c3284e018a8e0f426ffc5750d8a1a626f6ce1f1ba2028a6f4c0271bbf03540864dd3809a013c0be4c8586c2374c70f46e582c21a92371c0a1097e17ae2f586be8dc30aa41d546df8126028a36ec6b9097d151622a854489e7116c27946d7889e37b236ac4571bd11b4e1348dfe8da3380c70046cb860e38aa35dc26f1c791a7e1348e208377121c0dd469585023212344c0311bbd078622b81aa835b066c0d641538b9e054a0d0c1a103c1069e0cd81a684fb09a413e41db84de076a0dec19f03790b8614182e08c9706346e4441387f6104a14fc281053d0a9614082a4842709b410941b5833a06d20d9c19d0365077613781dc8373067c0dc41e78342079a0f1c1a103c509e6134827886ef0a141bb42a185020a82151c28105450a9e14082a686e70a141b94375850a0dd21e9c3fd07a50c9e20083268c93192c324462d8c9618b230ec64b0c3917ae32585ea82c31a7c0b045f98d3e17e2334c69f0cd119b634f866c8c7b1a7c34445e98d3e17a2307c63d0c1d189631e8624801f1a5400746918d2a1a42340c6950d01178e34a85e28cef1a5433b46b98d761ae230cc6bb0c311b1636b86d48d0f1b5c34346678dae199a31ac6d70c691a8e36f86a28d0b1b7c342466b8dbe19aa319c6df0c65189e36f86268d6b1ad4362468f8d6a1a3a33fc6b50cfd18ee35a863a8c631ad4318468d8d961a32332c6cb0cc918e636586388cfb1b4c33e462f8da618ba301c6d10c05175e36885d68cdf1b44337459b8dc2166a353c6e50b351a96371859a8d471b742cd44298d4a10a2301c6a308511806353842882c3180c0b045ff8c0205822f0c5ff02c1003e2f0800e8bb7176c00745d78bae003a119c26b04650f461fe83d086f30a141bc441b880a106a724c2711c9138fe2018e3e9c5b101c7164dd584e2375270fc18f1c3d37ee2e68dfa9c53121c7144e158516385270bc28b1c2d38662708e189c130a2c7044e5588a606ba707c1951bf137be0288dee9c0f0a2c7074df5850237d26fbc2871bed162e143858a9b8b1014703433f88120cfa14cc28705310f6620283d885e70a2c17942ed85160bb2175c28b05d50ce62048338866f102419b433d88120cf210cc27304310876139821c848309c4120423b84e208ea11cc27104710e161468384857b0a2415e43ad880e0eb21d5c40707550ea620383a8842f09cc10b421b84e6086a0fac1a503e907160d181c4857f0a2415f42bb85120aea15bc289056d0ae614482b885df0a2c17742f185160bc21d2c40707490e9e20383a687c310141f043dd880a0f721edc40507b50f7e20283de8d9b0a2c6e244178806105a20ac403082917d636685f48bfb17f40b04e5380660a42712c0cf1c4a0a42314c6cd0c51394608c81489c9f13b414886530d8d106e091841a8a9b06942a9854d03e90a4613f82909b8304846e04e4d83060914725c10f027117ee32585fa9c93154c11d4e4784fe00cc0668e250521391608b80890291390e203851f055e0eaa720c0850f09106620181970ba2106211ec271047938fe0cb841883cb06840f24dd58aa608f230bcdd50c2d38f604881dc847f09c411f4e3b889611e271cc19f00ce06f271bc3c1130138d61dc83b3076e264a719ce331c6a2ef417f8bdc9c6b38cc71a82fd178138d61818e33979a2f2418a8bb89c630c4418682fb1ad138be2de85729c5b03d41d44e2b860a0c046bc4e29833e01ac0de46538d2a194a713cdd9019917c634a85f09c4b19542f9c63d0be5388e255826f0122076a710c5c104f1387e1fd85c906c2104a70ec6130c09386e1448409080e0afa0ddc06b0375187e368861e89e7110c27984a69c3303141c2421184da08426fdc2691bf5385e03982ec9c2b046c08b82ec9c271b7c30b4e118d3217de36b85f68a9f153c2a684429c1f01cc1774e0b9c1e35cc7058d669c1f383c18082ff17a9383e6cb8319178d38360ad80a09c170c1c17f8bba9c1301cc1784e078aaa0e041ee4e0584ca1622701ce031ae60c5c5ea4e03862a0c6c5dd4e0197a2369c18c8d6e9bff0fec0c88dfb082637f6323869d8d3e1a726fdc19104f937e620184189bef010414c415389fe16120a8c15102c6054a0d6c44d035937d6234804b054937ce01b808c8a8b193414845418a8a167c2a04df18bb219326f7c43108560b5c15d4ded8ace13ba0d4c19b035106be0cd802d035d37ae0c9810c8d671b2c3594de98ad213ba6f3c60d035537960378de48cc7198c36886049bcb006c009806d00c2378e085810902f9378605780ce9bbf115c0d74ddd850a132c05783789bb7033c6ecc60b0bdf1ad42f7458b807e0a6220dc55107b902de201841a800f001c0028dd8816b02dc05a817c8b1316242ce858a9bb313340f2433b88120cea32fc6950cbd375e2cd84c10dba375636f86b68caf1b4433145d98bb2195a309c6d10c2519d607a817c8bbf177c33a4c8588ca0a8a355c4790bbb177435546238bbe188a32cc5dd0cb1188663b83031909184636886108c2b188436586149ba702946e8c69b0bcf1aec2f340fd81f203f40134dcf81f603dc0134dcd81e203bc0134dcb8aa2046c1ee4dc98122028a13dc26904f5371e6e38cfd060234326e3c305062e33da6e2c11702360bc26e1c315176106ae0cd81aa9b8316942ce81bf047d36fe4c883590f99) (ReplayFast.packedGroup 6 0x2bd24f7c0351df207dc78c84c503f62d6c51189ef09de15ac5084b5b83ee3c640fd8b6116b62b62404c221044a20225adc4c50daa07445ad46e3893e1b8a798c53109d93cbe30781ac948b07445224f2994fa3ca2796c015003a0182795c01500420232794c1a91e222b9c14289f303a6119c0ce827104e6181430685f103a22bd40e48abb1542120430184c51e3207d451880a700623c1a793c60f03510b2623284b7059211da565c53708f127964f28acb13fd3c9623284769e47245c1118952968f02bc13882731e2207d426b8b4680cf019c0348aa115962b7a790c5d91e3f193414846298c5211342258a4e8c532bc422c8a628bc318a42f04f1d886a129a78dc20704023c6613882731e2f02e40fa46179cea185c35d4e9f891a381a533c31f0d292976533831514b92b2e1388a9b892e01f40e24a95886a0bba525c44914952a462ef865c951b113474f81ac950b216c1f188609503112423c86ad0d6a139c1f783e9138926ee1cd89bb07c626d253bc3b9077e1f7a53ac7e30f0a0ecc3f645db8cb2176a3b9c77304421dda525c4cd1e0528ae1bc86770c1927864f085370a662d824f0cac90a5e2b2a30ac48d1c11074e2d5817103a628ac5468a7514ee1854542830f06220bdc54a89e1150201cc24682f107120f7230aca911496113478b860b0d6a29d453b81d314560e3454d86151e053c5e5258f1713c200b40d68a909e2f074c5158a7514ee3c5602082d901c60394789c0611bcf006c0464a75951a0c5418b8a749513113453ec035059e3a1c0d54a7188ca0a7a2f6c0510579074e5468a4b0336074c54d868903a62a6c30a8a4b1e2600c4306860b0be21ad478a41d3949600c42f68a7708b2379c5258f13006217c4067831503a62a522f6cf13149600c40bb85a502d216c422f850b070e37e454483a90bda074c54a845314e217be08285ee8bdb00ec7898a4b0062033c2f6866f05320b5416c8a7d150a0e6c206837507d226f278ac6d7152a074c0674f038a5e13b253ac9e103a22a52536cf03035122ee45d82231019074e099813514ea074c4f04615899a18545364f13815e02b45448a6d1e2309c41398f0f818a13840fa4f0d891a129a4b7c03b05311ace0e682068c2b09c413984c5099607d40628a8889431acc25041e7800600140de861503cd246e4b7822312353c2e01885ee9c6f00d471b4f09899e02cc1bb4f07820a0332782c5a50b6214fa781c4ed1e031ad430545ef819a17bc30581aa9dff13342764efd88ae133477dc4ed1df31b2430781aa9ceb12ac25f44df8b96063473a44db89be136a2bac5490ae93bde01881a69deb117c2c54ef39bf2167c1d544ad82da0f8204ac095095938ee1678e3a9de304942ae83dc9ddf174c29f4eed8ba6383a775ce5f04f908ce087854904653ba62e98df89dcf0fcc09d4ee587ea17ea300c60f0c0138de22c82908bf709242fd49c1877e0ecc4e048579b9e009c0f5821a8427088c07585110425214e4298d290a6636f2429c52f0a6e34aa420c85710c221041da885290af38d471b89ba907f20fc1de88569dc703fc1d6483f9ad226141df883e9ad30ec41d9884490af0eec1d78856818738cc3658d690632366a05fc0c3017e05f24d7c37b07490d362e0854707d23a321a5c34b13921fbc1a689b086970d2c1b0834f135d0d2e3f6834b0fb539c631a86409cbb064472e454b8a9639c2770cee10fda0d5c3f74ee186b20d6c4e44edf830216f40428eb29d5b1a8c7564e0d830217a42fc8e0c9ba302140c083591d2203866e880a081ab035407080269dbb0dec1d448b187de0fd44584edb8072018276cc0ff075537fe2df8dfe9daf0dec2d383dc9dab0a3414583da9da70ecc4da4ed1823205326f4c05700b637346f44ecf8b3a1684766c3df1d9705bc19d45fb821e15242fd813a8dbb1a6c2c986dc9d9305bc1ef4ec78bba193a762c195082d3b0e2ad81c1047d3a861388ea09d8300e46e980269d7f11b415e4ebd8ba210521cec63d0222151c0b0839d07a13aee079810c9d730e342c44eb78236053a75ac27b027617e43234e879d0e0a42759c49f1d293ac62e88e689d5f045408b80269d5b1adc25f4eab8326037c0864ea98b3e0872753c11501ae0532752c1c503a93a8e28d85b6895b12b41934ea18aae08f426dc4db0b6d3a7e23c8e9d8bba181a24ac49503893a6e2ad823e9d3318140d54e978ba237e274ac09109561b8a735c24b1cd539fe1248e7e9d2702440504e9187e616fc20945878aa617442c34e7d849639f233ac4070ce93a3e2e08e8d84f615d406dc6c50c81034e06d80d3004d37f60c88dfc9d170d0420a4e8982b639d2743c60f0ca93a1670985e49d07152c16f83d29cfb060c1f98e7c9d0315741f04e7f821e0fcc0c286990bee021409d4e7d86c237f273dc0f30435396e2548e5a9cf3024473a4e77807a023273ac27b1cbe0282739c4ab1cc6395c25f45fb8aea17ec36d4e7182260f4a737c0f3043939b615584429bff37fc2094e0d9c1a04ea735c5c104f539a60ca80b69ccf046c1ef4e6582220fb42c7c54707a5130e31e86d8897b130c2c784bc9cc7060c730c5cb04f5397e2f486469b97101c1bd8dca9cbb173413d4dfd8b9a09ec6fe84129cb7024c1934e11827638442094e598aa20f7a72bc6490d7d38f62098e2b8d3a1af2710c5eb0145)) (q (ReplayFast.packedGroup 6 0xb2c14d8403080e10144e8897f07c626024e8c4110596112c064828f0536100c203840507362a2c1468e1914de0e5c0568e470a0e38d2207c03514990f2e0008290853710441e5829b1eae0b6a1e5ca8f079629cc54143cb951e0f2c53d8b4f062e278a1e5ca8f169e278c18882d9150d0c8e20882cb0192168c201840702d605cc2d78405151e0c8c5418b4f13c6052c0998899113a226c1d883e5081e228c27f853a8647104416589d10192101c0b58173151e0c8c54f83cb070e278c0a58a8b02660e6c44c43238596168c2d784e50a5e14ec19143cb969e2a0c2038405151e29cc1c38a8b07360f2c4bf4a7385b20bdc54341bb83361a2470e81ba936b14bc54f465f8cbe1832208c41114fd216e0188f348823293450d8a8914f50f3601881aa873f02bc78340cd806203320bcc46708222a2c5398179136a276c0cf89e3083a109453e839f169e0f341c68a9f15021b04364866f0c1e06ac002837907963da2208c179136a276c2338a730a6e1074212838b07122a7c1cf8035082105e60bc816b019204342338a73020a16bc2d185430a6e100c430840510b60f8c7b44a81883a10947984a3788ba162a4edc19f13b628dc0e88a46946f067c4ed8a41169e0c0c51b449d831e32121e7c3e3138d067e1e78f4d033e35a418d8a6088e71274239419f8ae2291c0cf844b0892393c57c419f8ae20f3c5238f63168a3d845558e991532101420482eb08fa2a0457c802f1e3e067c55b4a81880a15c474c8a990b46100c2d7838d16ce2d5429d84cb0a5e2a02727c38d16cd380e26584ec9ad30f3c2b88d691c06291c54c8e4f1ec62d1254cc4671531393e2028409033611347278ab708fa0baa55bc2850c06133c2658ab703f62d9a74cc2c11eb60b2c5884e4f805a113474c4e039eae0c6c1898b329ad33d341e74b2d86422c8a58ccec705212c0630f81e295c70e6c4c249bb805a06b24dac467149910461678e4e879f0f3c7b3440f91420f9c4c943cf936a380c1e783050ae22cb4208852f081d10462d185af0a75103e2b883891632103c20886ab0596286c58046ab8806101c202898d132626146b483e701be2282208c403080e101416989bb1601103e1888b16879f2b8c4da43cd88ce2a0a1d0c42708463cfa1cfc46714f50c9635586c28647100c20383f9080a10244be8993131a261419283230822103c1e783cd07420e7c37249b59c062c747ac857116b2168c2d78389167e14ec29789b50736286c58449b5880e101420489b505be26827b4c467151d380e7018f6794820c1451b4e03871a380c58e8f5986022bba701c38d15c70c1418b8ae294bb380c52e4b5f806e01825a7c4050812385a591c04b08d20a8a2b8c57116be2c8c1818b4e9437101c2048f668ae33d642b88a1a9ecf014416a82b89eb33d645a74f6585b225ba7accb5f1eb13d8e203840508120bb4175802108760e125afc40508122d7c70b8a1a9ec3101420482f380fa125c1794b5f9ec23d345af4f6186362d3a7afc357109d15c60e88b5e81b7036c2b84f5d880e10147a74f5b880e101420482b7057210d400d82f29eb30c145914f57880610241b54f55878a3d4e33e864e9ea3036c2b94f4f851a38627a6c40508123d2e24682ea9e93014415c4eb58ba2383a744c3f506b602140c085bd04963a2475a4f478aba049411f4f45849609244134e8d8b82151c7464f4384b23752565c2cf08962b2a53bc371072529d653b8a749e07112478146778be219dc06683b906ed3d0622981aa9bb7376c72a4f3f86ee00241524f3d8a5e0f0a79dc1311bc13ce62a883d89e6b04c4799cddb03553ca624682ee9e27139c2ebc49f08e502c624b82f080cb0a1405880650bad3c4624081ab1c3a38e2713ce271ca93b8e2d3859f0a12160a505c5231dc527e6216842b06520aec31cc01b05dd188e02882be8bdf06ac12886390c11079e0df81210471002e0f3842103521814309861f0015079e0f181e70c46182c0d343658b4a05a44f48a111bf20d941c58a0a86cb116401a89d70166133c302860d0cde194c52e837705220f2c1cd8309058227fc4fc8a0506520d92005c1e30342109c00581bc872b00740ff83950daa007422c8035039a17ba4ebc459006a06aa2f7c9e913ae27b405685ee872b1b5400e8395039a27ca1caca311dee2b345568a31015a00c41ca4b6188ae13340d581e516b7187c3024b4785fe28725a0c1831d69297605984cf06f12916105822a8d9f192436749ef8b8e09f200ec01d0dab293c4ee81d114b9007600e845908ae2bec0fc81fb159a28c40188b471dee0e5630685f116b6033a00ecf1104e209cc79489ef1e6600d436a8a0b13ae02bc1ca801d14450e564f783948dab3c4436a8b41148a00d479a4a459e222d04057803504e209cc5b0801d89ae07d400a801d035618342f88653019a0a4408082c100c128ee12f8206945f00dc78946d59e2228ec01a81cd145e06ac30586b51e72292426586d514893ce6138827309ae07d40108015011a05a40b8814c968f029c5a3439589ca3c441ca4f3787fe0dda79acf3503553cce4f789f31e6628c279ac4cb015e1814306860b0cde17c435a8377019a0ee42764f339e6607345664f3380623c4457381ab0c1a17c46f08b5b826a2baa4f7cf2903f63c6426281f713de27cc0d4860b0d6a2b3457d81d10daa) (q (ReplayFast.packedGroup 6 0x18f433683d3064f056c193488f911e24cc124895e916f091c45b4887910e24da7c6ccf9059e3462708c1bf1f1925b622c8e108b8b17144b64f7f830e3dfa540c22315010df628d837c97cf14745f346098a4618221cec3fd073919de05786769d670d6c7594e0b8a16081a6b6ce0b1ada0c2c18982f917713e6e7cd8f9d06160c4c5cb4f9d973a0c6467c4f9b9a3634041868ba49f330be467b4f97862e0c245ce4d6d9f2e0bec1868d6c9f2f2f0417a8bcc9b07360c6b182cb1ae1360e16782c31b053e5616182cf059a360a541c2a915053e4e0d48f0109e13e462d485ad075a3e3e0b683dc978f0bf45e34f8d82423de27c5c033006a2fa27c4ce3d125f24bc4b54e3d8b9238f425f4f878a163dae1308e4e9d0f3a1c4a34f4383d23922730ce611d0f395c494441b88363ca2719c9d708b200d47434e2b889a36f2708c451089632224b1c44d08a611646bd494b99020bfc639488388ce2a32430c4cb09dd1d8e122888286a30d441a987628a131424230480190022182491c9970442248a441c10f16811fde3fb888291170624112894690c33dac7a147f7844a1fda410c47109811cce430888b044a208237dc6fb0e65251e2e5827c925f258c1dc88368e630eac41f46fb8df6089439849298b9612fa459ce2b097922c607282068977172c25d8e571cc120067b5818903062002443c8b1048e092c44348b1928e0914459411387d2044a1e8c54702220fb41e848839106087c40246678cce1a62445c86112511f0e415821f12291cce39987068f5f1ebc123824b11151ebe45c824512951b2e3d782068b67219c10f892e89231e2c3e141c58b6a16cc24881c5116201d40be44c3831e3842061ce3301861b2c18d83171ad9044e2e082470226130c2ba4e11810a0fc47084f8585be2f1a3d8c04b03691e3607281508f171e2c3c682490f613e0e24f85749f0305946fc496d8b8e25b23c5c24704961e2a4d6c34913593dfe0c4817f0f193df668c852f1a393dee24484a69ef3095411f4f77894a110a798c6c50add3ade06482028f5f0954798469f8d3e02da3d5c04b1d6d1dce3d78773044a088c3d547af8f821e1410f87ae9053151c2a488289eeb058c05b4f73893e23827acc5ad1eb2276a47cc3b311f13dc61df83b911e929d60808a749edf02ec1c74023802e008c0464de78022379a74ec1650439209e74e81a88fef1fec11087f69037209c110881a8df71cc411086fa92db16ec4b647338e8e087c3994e9984aa07a40f344fb89f607b41004dff837e01fa4b8cd2917460c6467f48b180f225c21e7c3cf116109e62e38278926f224449b824912d925161228944916322c44e643cf91620f3a442c2471109215674c8dff10aa217a6ffc3bf077226e242ac3b110a924ae24f8dfe9047208c1108838923724ac48d4f6d92a2265c11288429ed706440c2818b0ff53da654c885692e312440e24939950620fa259c42b096521064b88893049224e241fc83f10813d0e41b817f112125a62e385cb132d256e4b48357068e256a259c42d096526fe037806d02f9045e08b89bf075e265a08bc3bb0762260a08ac19301ba053402d8057022a045c01381a503fd086e0f48f4302da086a7b3c28d050e0e3a398c6fd04461cc2311c62305b5007e00f82ba9ddf141c7774f618232095c0f4823c9eb7069410c4f5985520df24edc4b113b53cfe0f8823c89ef13dc7774f3b851a0a241d24be783da39ea5f2cbe517ce0bfc5f5437d86fa0e9279ac1850f193cce05783229e6307d41014f1f80a20ce2783c16307b924ae112821f12552a060758a809dcf11945464edf85263b6628684609d8f15b42b48d269d6f11a4153460981fe0872250c4a10c111a7e0b283aa8d0f060c0aac24b0d3d04fe3438640827b04f40aa813e9d33272443283b3137d3a4e4a88923043e210a748c03b00c13a0e6368b83060231e271ace3518da0c345c1496992d20d144ae4e79862a2de23f5c7d9068a1faa739c37b071d39ae18383269c4f004c7134e4f81c6081a723ce4718ca0c1c5bc4e4786320bfc5bd4e3586160c4c5bc4e27803601822a2c051057509fe13f85449bb700b46ed4e1d805a389a70cc4491e610d9600e83648c2f12ac30b4d69830a3b9a642c35b1dbd2d9e2e58e729593063473c49d1831e274209dc3e702751aae22586aa956f119c5654aab80563cea164c4470591044e0898e82953f06347494a9981f60872119c24904652a3e0c18e6a9517065475b4a87830a3a42344c19b0d112a0e2918ed8950314441084a7f86f629f608d83dc94f7015415c4a7382da05940a54a6f86a20d541a987ea949b02b419141b388ce06ca380c1d315922aa455a82310416002a1b2c36513e51bfe37f87010885278e0c1818d03121dba4edc4af08852746048836101c2387a369c5cd0da526d61f18e1e92eb141c2a0413b8222061409d48618442087c43048ad899a0792355c2c51ca516be7b28b328b47100c203840511560f8c4564411806a0a42207c4d507090e860578f0a864700c4799429b88220b2c14d83a114f60c8c20384050812067c4ed89e307122d3c5458a83073625d416f897e87430a6c20882cb02f2168c2d7844b081e27444ed8a4d03360e84545838b151e14ec4da86aa87430a041cd82910c9a176433783a10c06132c2678a9f03f629ba4e8ca8f0822) (ReplayFast.packedGroup 6 0x1d5c3c8c45b07011d5e3aa8341067a0aa41be82e305163a2c1fd82e108851d5674586c387fe0fec36146e188b6129a367c55508860b8c1ef467d89a6135453e4539824a157411e44bb8db6192413d43d784fa1b3c29c43ad8f960d6c4c8433382f605d41fc83410b6e0eb414482b306660aa41fd82e102ba15521d6c3ad07aa0cda1c0c3811f8e2bb21c0c3091fa50df625882b306790ab6145845b1fb90576062845b08be0e0459382f515ed03161a080c5082a0ab4062815d0682167c1be438185f20c2c570437d89763b72198c5a10b3e1b82156c40107fe0ab44cf835b0fa50ab615680c502ba272c1a08ebd1ece105476284171d9e058c0b382e31e1a371419e83ff06620d541ad89830eae39b2198c3ff0fca1f843c8849f07ea2d4a156c0c50682168420a40c5855a03141c742ad818a0df40ae89cb07f20ffc1fd8341051a0ab41bd875507060e044ed8337067a0b941eb816702f63b041cb42ad851a0df4198815d13960ffc1fd834105520aac3aa85550702276c22182e31d9903161be833102ba272c1ff83fb06820a1c062867d05520ab43aa838307020a5401389db05ca025c19d467d850e0ffc1fd837b0eaa0e0c1c0829513b62ac419e82e51fc9031619880c51f820b041ff82d5161a2d0c7e686710cb237d454946158b420cda1bec33102ba272c20083ff07f626743a8875306fa18541bd829505d20abc2aa83d88c2b0df420083fb0ea61d441ff899d066205744e5837b052a0ba415882af0aaa0f7403d83e1823e009a1bec15d07f610041ff8e7313390ba61bd837d135e0e9c2d3851f02da03f422182e907c112b64b7851a86630fec200833112f2272c4b787e886630574198837b0959146e16382cd15b912b61ff83fb13020ffc1fd861486630ffc1fd867d02ba0d043ee851b0b5a16a419884ad0751146e0ae83410a3605d419d82e501f21f7415a8289018a272c7e08b431f9a177c328896f018a3f041fd87e915e61d3422a82910052009a28dc3410fba0acc144815d13960fec1d485a70a361f9c19d82e30886005c14c87e90e991f9e0b7833307c11f761d383a502ea1f562d6833c8b330ffc1fe89b306b61f7225dc165082d05761fe83ff06821f9c0ae84bb1d7a26da25dc3410fce0ffc1fe815d12c203147e0859902b226cc76288ab04961f542b384ba8fab03145a6415d93860d043f38e81055210041fe815d1d7a26aa0aec40113860d043f38e8105520ff476288a712b2092c3ea815d0b2202141fa8b409d0310041fe8ec51cb202dc74b859f0b420eac0ba833d12b2229c3ea89a71d1226aa72cc1650756167c20a47e9818a39623e4c7e90f92262a3f4c35506a61fa272cc2cd15e5270e1fe89c306a61f261ad87c893870ff44c583550fd11f9e1fd83fd0fce0d6c4e14b05866e0ce42d6817507592ac619b83390b523b221edc3d907b616a47654a4b824a3a023efc5d11eea39622aac5550ab2110a361c7df06b626e233ec9810c2b0d543ef447b938626241af87e686a316b419883ac85c30d443a640c5818a12dc1688fc10a5e112479e867f0d5a11ea062c2d105c23f6c7f08fc1139625bc16a8fdf00760a1c1a0852f1e7a19ec33e85d9160a1b0c53889fb14962ac40d280c509c23f9c4d0837b0c2a0bdc57f4fe793b60cdc19e80731fcb026401349a188020ffc1fd89a1133a3f8e2e984149fc30b4417089cb1f8225bc16a83111fbd2c162ec866f14e23f345824fdf960e29c47e28f3c9fbb12342214fdb85c20b444e58fc107fe0fec29783c30cf617645388b0f05aa25ba170c2e11fb60c245a94fdb861a0c240e88a129fb307444ef4f538aa238162e8858485c30b8457b4ad5805a0782170c1d113ea0c44576406b88020ff4035848705c1272e7a9845d13962b541688b5c95ab0b447ec4a97807e02324e5cfc11ea63f6c7ee8a9708ba12dc1a0830f05f22c6c01f83fb00e602340e68e051d8a2b542b489ca952f1174222852f1e7a19fc356847908ce2a5a7eecfdd08ba287c1878a129fbb1174189831116a53f6e7a9845d16ba3f661878b4c9faf14cc26e4f3d87fe0fec79e4fd3861e2bda7a9cf5315da0c3c57b831103a227d27a9cfc11fa63f44222830914be00d41ff83fb0a5e3d4c148427f94e2176413f4f539ea60f0a7eac1d116b93f4e1848b4c9fa30b341688af29f9f00dc7df4fcd89960ff41ff83729f9719e430786889f9301cc0134fc786162d4a7e2c67f0cb929c620083ff14e12b6e0e68ada9f870ff41ff80af06e902ee05d80269f833f0c7e08a249f870c445ab4fc183a22d5c1878b649f7f01cc0464fbd83a22d927ddc4cf03c93ee62e98e3e9603172420940b18416069c0058605084e2c0203ec07d01613ede0cb84169f6b168419e4efb8a3e0eaa26ec4571df5136626e84d90b6d3ece22e82989f63134c26885b69f5f145428984429eef128c7bb4fab831a3eaa7d6c5170a751b8615486e102ea0cf27d5ceeb01453ea61128dfa9f4f11b42db4fa5831a3982207c397081e0e427d1c18d04f5037612f80dd02a120862e1882088733bac050405380a60cda00fc439003d3e8606f814c9f3f135c0fa4053857a014c19d4f9d84ca24da4afc261126f142c2c449338102075225cc2610b110a6e14d857081a3065c2e980b68197034400280ca87a70b7c25485bd093e0fa42a384b90d7a)))) (q (q (ReplayFast.packedGroup 6 0xeb62658465089e0e6c29783770ce219bc2ee86c11e250e0e189831b075a337c22f8382875b0c6c2278c4119ba1a24232860b0c0e1ad42ee82cb0a5e0eb21f0c3130636334a14bc297085a0c4c18d8382852f0c4c18d829707073d9466942978636117c66f8287052e10cc1c1802700860a4c18983070636334c62086890c0a17646668cdd07b60bbc1658a6687b733344fc8cc88707117c183831b014e0e0c183831b199a310466f8cd905e2132c34483c914550e0e1c182f119990f5e1698cc8875b175c27843818a3239ba1b6c0eb0bc22a021b2c181010a3a521a2c2451cc50cd679386c88667101c75142c989b607d214ec5bd0dc50a6e21784a6846f0d3c7304157846e07d205dc91b10c9029601c80ba813f027c0ab80a4850b0a1442f834710990a161a28f5e847b05b411e42778b8204441f68b4084cf155c79f424f86b2130a126c5bd1f0508d61b088b31c3d084e280854083d70c441878bc083b302cc5ad8fba83af11340d441b989663dea0d8c1b1061a0c646d541b19af60c4c6b841a1891a0bc20cec5a7047905e61b289dc80d30c2c034412f88b2113467f40b1861a0c646404087887e10cc2534067887a10c4253406588560af2007c1eb042d002e0058acd039a073c14d89f2801709c411a8a4f04e209cc0058231155a3c3c00e8ae7005a003c57d81fb157628c40d3860d0be20e7a007c00b04622ab400e8a4f005a09cc1388f0f15ce078430685f1155628c40bc8aba801709cc138800b155a3c3c5738285149e0074016806703a606744e982671576069c302860d0c16184c2f1863b037206f40ec81d7090a02c40d8820f041a003c03280a703ea135c57d8087025e058435282770aca093a043c251010e09342b2818d0dc902c600e8abb04e2169413985b115e202c40fd821281630204121827102d205c41398a31029204c443e400b949e074c0588abb041606a420f800a8163293c0e986050c3e2aec10580b1000a068214dcaf506362baa11acaa11536072c0e48adf15ea0c1c4f9421395f614f4298891482f307ec78c8afb098a3f5a034c28f0da20c341848bdc809306240c68780808f29842b8844d008e012416081791eae2ccc25b81d116a90126023806915de2d3c58e8403081228dc5aa82f9009105e60348aef02f211dc35486b10bb2183c0d580010062290450d838916122cfc1cd82a480d3011c201840900d20dac5994069880a102417a8e171639011e50a840508120eb45778a1b1612011c58e8f4d16aa395430385dd05d615c421682c90b5d011e023844d0ae1011e50a8069075a2bbc50d8b09005a066c0d5819f0536011c5ac404986da2cca023c335005a06ac30586b50c1a17c4302866f0c2601a4140819b13aa100c1fc84090666003c42d8f0b019e13bc26e804b0092011c56b817f025217f40b086350c560efc1098b61156608cc7ae8e29167e2a9c1bb8235053a250a14dc60d14362c2414083810666003c025829a875b28541808b1d06323d345aa4381871a29021bec4571df22182199c0af015a0cca19ac4cd09960cce5598f5d167d0ba61ab8b0084f31174786411f832e043206dc11b032a0532062c50309ea110a00bc11f018a0d0406d801702b3105c0b1838705d1036e06d80178802005c1fe8341023e256406284e50b2a05642c88fb71d8a105442588a70ba617444d489a704f226aa06dc0c50f220d0408f8ec51fa2005c20083ff066a105c1998165032e036c4528e43112d036e1bd8341023e3af400b80c509ca165420081590b220ffc4ab89a31092092c4d0822501b6267a19ac341023e031419a84d309aa3c1c20b43358682047c00b840107fe0ccc19a837b0e9d0cd61a080c5023e0ccc146841702c60cd41c04333882e058c174c3dd0b3a10520aec37b1f1e3b7208fc15d002e10041fe83fb134a1d4c3a883ff133a0ba419982af0aaa0ac41bd811f052a0f74091c12307c1047e1ff83fb0802005c4ce833307fa26941bd82e905621d4c3a8837d0246047c013803907210df61ff83fb0802005c4ce833307fa26941bd815d0ea61d4417482af0aaa0f721a8c0371f910ba60ae840107f6005c17484ad12f10ba61fd8017080205743a9875107fe26741fe89a506a20a54174435186820b6a19ac555055a0f7a170c5d9053d0576062845f0f21005e00b82e106820cc40ae833387f629bc1d642e182ba1b0a13cc2250496036e17080db04f105760ae80170ba2167406283411d9e105c17181630dc20f741c3838082bb05742cc42e1818a13942cb81590b2212dc1eb415d802e0ff41a083310f91005e3aa8e8b07fa0fec00b82e10eaa03141a0815d09aa1f720aec34107fa3a2c1fd80170ebe1d743aa833313b60cf40ba815d018a1f7477d8387055a0e02199c0c507fa0fec1a0845f0a360b6c4c4415d9d160fec1fe80170eba1d7c3aa80c5068205741998b05066e13544ed433387f6005c74583fd0eaa0b86154847a802f1d541a0801706f60f6a00bc7551d16005c0b783351dae0cca00bc2e30eaa3a2c06283fb06820df400b85a909a60cf415482e10516031422182ad08be0e0200bc3410eaa005c154833d06f63e4200bc3f9018a1d541a8834106fa0b8c14580170886117c3ab4017802e10cc14c875686a313541ee816d02e20d447d847578eaa03141fc837b07ba05b40b883511f62) (q (ReplayFast.packedGroup 6 0x1cb60398a96801f03dc007472b84b23d0a1ebc4af07ad004616980108e53005c51c4727802e2b92392c017166d1c8e00b8b308e43005c5614713802e2962385c017140d1be600b8b388db7005c58a45e3802e2cba2cbc0171679144e00b8b0289ef144c27b436589360d92011c023034a142c100443f8b823e8c54786e8804706940ff80e5004510ce0d285968863005c56940e186b203820d1c49b03a9008e219843f0346129c01181d486430fcc6fe429d831a251a11bc18d046d09061ad829c82ab055419081a504c208020aac72f0e4a10c4385824b03060c840d286db02aa191c2fc8713040a032437c872304821ca41f685e28df31be439247138e5e10c438586db0642095439187250306055432385f9034a080c06486f987ea393236dc3210e4a069410180e30df2089410f86db0e5910c619081a504be1c4a190c7250a161cbc218824b048e1c2c1908722886310c4385871b84be069407281fe8db7165c39044318a161cbc272872508621ca436d871a88631c94395850b0e5e13942e582410e4615241fa84308db71b6c3248a8e8e370fb42b94321834a068c12d83208e2b0fc46fe471381ca0812120c12504811c3e0d281a304b239222c6c5c71f5515e60ca814a8aef15e42c685768e130e341c48db48e0b01cc73b46ff88ce113423c453b8b5a168429d46fb8a2a11ba37bc3f30da51bce5d68d4d02663042373c185030606043de4241834a068c2ae82408dc70d6c1a3877a88ab1154148462f8c5e181a315c5a90b0917f628c8eee8bc3371c5d0458f8b4e1612220cd77177e0c146b5443d8956375a21bc189128d10c67a88a8e864f09540f481fe851b19b431e834705be0c9c2c7428b84ae3b42144c2491c950a1e798869880330a1c144828b051a00645058f3b074e17f42f0859f0b4e05946fc83d90dc60e3c39a850b0c561bec67e8e33189d006600c8287051a038c1c84237895208da00cc7350dce006421e84370862110437f828705160a34389838f07221c543ac850b03fa08943ad824b19ca33a417e8cec8dcf1c5439a8287051a1b9c285838e8dcf006437383b90eda1c6c3b48e890de51b9e00c87090dee1c1474486e684ef092c13b4707867e0daa381c16d02191bf62e08faa8ddf0b446b246e38bfa1b8c1de83c10ec91b8e2f085fd0e060eec38346018bd6192a1b2c35b06c90e76134839d0c011b0e04289d08c03191c54745e38306044409c45738a8e17042b945af9ce208ca2cbc519043111a630880248643046411c423d8336114c23f86010355019e0f48219042e169c11e402588d21ec200cc0670e960c843a08597004a006475a808c8b2f165c033874b06421d0437780851d6a1c3a2cbc59706421d04033874b0d861cfc2e883eb1c1e1c3a2cbc3210e821d14377828705122f0c5de85af06b62f441b182c30e710c86033874b050e0a3437e838f09fe1d1a033c5970642019c3a086e30e1e0f942f1459780ce1d0437783610e890c86190849b00ce1d042df87270e9e02042cb86ee86430c843a245978122063c070c0e108250c8603387410dc61c3c2cb873f07ca0c822ebc4ab1c790c8639384ab0dde063c1b08e3c80cf157c190874500ce127c3a7808106821c9c3a286ef0b7a175c1d643218dc61c3c2cb873f07d206542af8289051602dc2d0874500ce0cdc24f8d8d0e76369c1908d9a8e3f0d047db46fd87620efc39e85e10df91b8e3a28727190a1bba315c62b0dc61c7a3a7c2870516030a34dc5e70d36104a39ac287051a03941c8471785fe364a371c6e30ecd1c56143828d0a0e0e3a371c3e70ec11b0e145828d1e711a9673f8a868c5718ac1f683f30ebd18ae38b83e50e2917f628b8f3a8bf707a410045af8dde1cec012801905160a3431585fd0b5e3ad4387808d0bf63ce439f45fb8dde021414582df07d62f222d7c73b0e8a1d2c03385bd093e1a94377802500320a2c146870f011a0fd404285fb179a1cd416f85ae8d4b1d1424f873b0516165c39f82df07d2366a31ac2fd1b4d18ae377873b0e8a0d3c143828906d21ce4315874b00ce127c6c28d73058a36aa315c6ef004a00641458eb10fbe1c3c046873f010a3e122fec18700be1bf22f1c5970e7d1786144828d01ea0e9a2ebc6bd0bd2027a2bac2490ae916be525873e8b3305b40b2814c8b2f046c76a459583263e822c8c357093e38f22b2ce471d05155e28285408a370ca4794450384b63942280c21d08da148c2f644f5824237fa273c2470ae9137618c83011649136e23685170bd9134e244848b0b6d130e6a68d31062e2eb2256c841095a22241258948895b091445b4485890a31b417a8c78890b0c2c17c8c6488f7097c102447385fe342a214c5d31cd1101e2d685a10a850f5e04b83d687f3258c4b68c6d088e31aa1f0c313171106c60d88bdf03622f4c0d8830b177d0f6e0cb80b6825731442978c54820704ac05580ce8153040c05480cc87af0b9c19d43d3868e0f4a1d6c35b1ce90a5e18c8297063633121c1c32914f50a5e18d8cdd07060a5c18d8bf50596111c1c6838919be3364006c39b08ca0a0429784cb075a003400482a50cba176432c86b50d5210a423984e687070c4c183831b07060f5c1f04383999a3324669801193f20ca414c801100262a5415d429786360c1c189829700260e0c1fc829907b6334a1fcc3d719a5) (ReplayFast.packedGroup 6 0x10fe26b843e93b70d3c72d49cb85b2229a4cec05d00b20554013439d87da0e721b6c26d06d91cfe7ad873e909b0d241ac834b109a0ee44ce447393960c2c23949cb9a220bd468d466793b627da03cc07500f21c6a209c31d0cce104a199c9cb05ef0bdc19949db93b60c241878d009407085c10e81a5129927f64cd8847044a25524edcd1b19f20c5468b4825936e276c1888b968e670894110882482e7313c67e8d0502e6348a1d1c733074527e617f8d0c93ef349467e830b1a2d0306060817c93e727cc18a8317143927ce5a88319142127761838d0c93b726dc67e49d583de08e24e5cd931ade0c045e840fd81fa0ea21c8c245128102fe1c880bf081d25b6440824b122d0a1e2df828708250cce4e58e3112d90bb6199832480f701ec17649d3974e0c6c69344a1894206aa11ec2830479272e6b78e311779270e0b6807f0db105e60bc839485ef0c4417b8309177126fe0f48e7a857f006c15f46ef9b063e5416386ee93570b341678b3481f303e44d549b79f2e345c1868ba0816b151c01380b5021926ce22f8298924b0fc436948078aea201a40fc925108a207c110882e924b3c8c10f8225124926ae1bf83a69353204c7b88906934f01cc19f48bd844222f249ac1111269036606c80268933169c24c49a599f214c46ba49a396960bf458f47318b6205dc39849a1973a342c1828d1692db0bd45e44499893225324b2cb7d1c662eea4b1c0b50e310cce199851f0885258663382d118d5246648c8c63059631aa48cc2cf058631c248ac91512e50e8e48c83a312d5062e0c5877692b32e945cd83031741253e2978ba2929b148428e84428dd329d437445558aaa048c1ef494986ae2522249c493064925261ac87ea928704145b443a3844620da02ac0550745246e48d85370a66357a460c8c1043e205a48fc91f175924864908d37059634b2490c2c3059e350248fcd4d060a351248dccf30a5e33ba48ac91f044620f2444c889176522de2e78582829b05bc0b3814c8a7b169c2ce853c91670bfc62c48ab83de009a453c45d12dd22262988bb6910b1d3c0be487d809a3c7a42fc27103de1c7401348238a8e37aa3d6c7ad0f9e08843db4469841211a205dc91b104602ea42dc56d0ad636ba206c40d1139215e1c68d1c89db13b427884cb1b12159c6c548519de22a6a425c94f04422482424c0fd074d21067e283c28ff319fc1e147e980f601dc38d47e7929a0d3c4a847df876e26f2090c1210f93047401343a387463afa069c03d0212042c38e80d3011a05042db47b180f60bc23b6ce59082d1dae67c810518351d2e1d883bf10a1034e0aa871d007a034c0464749832e1d0e07a810c895f05bc70a86cd095e0cf239ec14102f91cde03c817c85df0bbc176849307b911ae22981a8808f011c23544d3808e134a164c04705911c7602389be89b3011c26c471b808e378a05fc047017d1c66023873c8e1b011c75045b7808e374a29fc0471bc902d602380b4864b011c2db417d808e05f20b5c74b0a7d04a6224832509d902ae0558129019d011e0b580468deb112c14846f1877e2592006c2cb08920032376c6070bba3c922d1c2cb0b451ba63c0877d07621e122d1c39b08122a447844571932a067c4234409873637d2202c3bb0762261a201c6e91145067e1d983bd130d05ce1628e3282d705cc0b58571060a0bdc7ab819e82e705cc0b5c40508123d340b582ea82e7100c204836b02e515c6201840906d605cc58b831103a2280a0cfc1d1141105ce0b9830f06062c5a0b9cb2905ee2cea0b5c42d086a10142048f631c2e0bb4376801300360a6470d82c102d605cc18d89fd144e283c227800d0ae105ce510819f01920e4a0b5c6ed02d605cc1c6814b0de2291c5a28a2116220e6c09985a28de30c3c18d8f6514111bb63768af9063627da376c315062e2882375c3ef0da51ba6442888c8aeb3d143fc82470ff510fe0fa81f91e8d05560118155087e098437a443f82aa008c12f8261087e1c743b6876a887f008c130874882ab008c12181550de216f4376825f04aa1ba421f86eb0c821b1424f83f50ae90556011815506b6097c12a87190e861cdc04283f50b821d8a0aac02304860554386825f0e321d0c04285c115911c3638d81550956008c1218c85093e3e94386479186b20fbc6fe43ad8b7a127c1d6476d8b96008c121815506b61da60428ac88ecf0c6c62747659f5a167453f475581221d52343c3ed0d0d1d860b380b68d870fc4361475f86f60e9a3aec0851c191d6e1f782e881330264013425984b200640e08ee308851d6608d85948eaf022c04480fc8d0f0444700813f0d0d1d561b0818f1bd90cd622b83351c310de605783788ea737e40b28edc8b230fbc2c84751830e3884410446b88d63e9a00cc0191eed029600c80a4818b0064062435180320d42367c0190d9d155600c855482470064091474f80323aba3a5c0191f5d1d1e00c8f588e8b00647b44115803204523a0c01913b51cfe00c885681a7006406940d58032035239ec0191d811cee00c8de889e70064279454f8032153a36cc0191b9d151e00c8dcc81fb006407e40278032009a221c01908850a361f484a9093e16f42a3828d0db215ba39cc0311df91cd62de8eb284fb063413e44e78b82139a034c34100d116062a8858082af03040ab472f889a0f32024c1910091))) (q (ReplayFast.packedGroup 6 0x72c14d8207040202e416081f51e8e017c24e8a1b079e1afc6274019846e081c10080b902aa020c02083890b1e18ac07181d1082613ec00c82d508dd104e315858f093615342c285b90826126c0aa82d905aa0e9457284b10bc2106c5ce83051a15104e400828f07461dcc3fb83590f6a0fc45e8841305ba1f5a041c4a5094608dc10082070582126c0aa805f03960744073895704e613ec4a68609043a00644e1862b071e11bc7a783d50556011c16b85e10b72259455983b110aa1ba418b8abb0c2e020c6ba8d71110614cc67c4957840e039c0e58201017205542a6838f1e1e016445544b1949e12c224ec3a30ee61fdc05d87b507e212723e0c08510d51e5e10c82170dbf167c7c04237846e081a35fce3315ce33fa11bc05f0f2e0a6c52c82c10936055402e8059040202e406c81cb03a21f040fa86090fd60e3c7a786bf12362ab411b86de8d7f12443688575095a3dfc35f47eb85b209e420a89c31d511afe1c78f4f0d7e1b7e20a862305ca3b3a35fc34106c61fac40786bd0d7e17a432483b90dbe222c4ab47c19b823d1c6fc841502ce0d8c7a584f4846f0d041b187c1010a08da573cb9714ce324a569c9c3042d2aae693852f1a451ed63b980850fed1e5e10082070172174474b858502ca169c10e854c892312443c587b5048a1e5a3e0c7950fde1e9c5b387c08963200442a83b109562aac7c4433b86760ce425882bc93630534046499f812e1d0419d468786e21a1a3f0c65f16591f4e3e983b90fb71f6c1ad834913611f6e3f783470fb51f4e3e9835b0692267a3e9c7e1068e1f4a4b3c3eb07ea259a269c4d3094d22a6454802b00622df2454cbe9005a2dba44aca6f15a51bce57386f2846f1e5444a88b5046e22a23ebc15505a61f5c1b5440388060e42575c15505363c343e485e087b717441ed47d99a7e355c1628d3486870d4c1a183550fb12b9604b833c935306fc0f7899c91f30b3c1618b0a8b1b02442c648a5812e0d4419c44f98afa13e21c2c38f15ca0e123f2c575095a1b4445283b9069e1f921d8c9a911f20ec440b48f993523dc447c41c595360712573c135026e2dba572cf6f072d2b7e0058e330da92b5e2c98e3c95a736fc1ad83570f95203e2e184be87630ec41df880e851b14bc1464a4b8536296422d82ad1ef60cfa507c0891293022c01345e1929217823ffc3c1076a1ffa3bec3c1076a1df2201c57507821b421c8c4030722283c11782490805223e4a889990496227a3f5c4a90956223c525824b11e51f5e04b833e8bc317843eb83470fd5051e0a384ac959b0fcc3f940998b8a16fc2e489ce812f025c04c4ac39e0213aa55dcc67062e2df2559cd6f156338cc63e462b8b4218aa556cb771c662ea22c7c59f0b1d2aae4f18e868837106c7a5454f804612942a78584954f1f441ad8998952f31747198d3487230e444aa47e58f161f924a3ca97128d2a86042809e848312a4120434d848e0d3254bce57097907ae0f5896089f313e42bd804700312a560178b7c9523169c2d685b105d926ae4d5800a8f6312343d8494f83d226fc2d3823a922308944e3484b9096264a443c4cb0251220618582f91a5d1cde440822111411c36299853717c118e638688870c7101d603a87368c731c344a742238446244215bc2b7057210d431c42bf87ae0afa53ecec71a5615ac6924a6192aa211c10f8926934f34c46a282ff1aa121fe03689a68fef1fdc43f87fb0446225213ec27d1cbe2a7a4e1c175138501de03b817c937b26f4530831706323492530cba5062a2e824fcca7d14c20c544fc4a7d9a02349417e8d1094f706043c04a7590b2218c1d8886691573844455823a94c333f41818cf6939b1c7404649bd9a0233f418d8b96936f07047bc48878382110a416c2011e2e081a403c3031a2d11ce2398d011f3233e23d7c8870aea0efc36845758aea201c41e824510591b463d786d08c5f08b431781aa935b38cc67240558432015410b494f9d36110a426c94d0431114622584511a5102f605e81f48ff3194429787f889e327341dc89bc89d713c421084ea81b3039c06c4833929e2e9a412c825136e33e23e4c741066d0b2616481f5085e3dea368c833127609244b942399d321f2411c41eb859e31fa034c6d100d207aa2f0c35b13590cce42686e883d707ac6bc831317790bde17b83330bc22982533c02d110501ee091807a928b115c6de48a5911e1ebc4a28807077222924a2c24b1289292e25584a910dd02c671a80b090671ebc44a44d38baa134a2f0c317178d05b641983b1107505260b68148828f0d5c4434143828e050c0be44998b5a1262060c0331c4902f605e80c089e7371c2f08a4b05fa2e6a247c48f05e102c663380b116f9124e2798540891f123c2494a6197760c146b341c586720cdc0b38175038929662158f1c949f1ba41ad88549497371c5cb4a47948e33fc1618d06948f0b2c1678cf494830fc44514a39993e328c1828b889463168419f4a2b86522a542a24a278b9e1612510cd4d17a204c46134a1b825638cc67f852f1a05285603e85391535284619e84e38b5a16a42718740941f092c4984a0b8e820cf2504cce719de0b146724a078b4e16a4237443b8b3e383a14dc43b053527de4fb8a0718d20c145bc4a0785fa0c045bf49f796f6319418b8c74829305940a442f786820bda055c02b0155) (q (ReplayFast.packedGroup 6 0x1d5a219c4330a311c3e185871681a705c4069453f82e214fa2c0c5d10b01151616b85448de700ec4e8451f8a3e0aca08ec11d13a90126379840b009106160c2870e8e7b05140b8873c846f064411b423984aa08e241fc0371149021e0438a4a8c73008c31c4757804622aa2a7c54f0b1116ee3ab8a72824b04942ae8f788b370d6c1a4897a8a970c1c2a545198a321d12127c15b049d09b613685bb0a22166a3a7c0df10450c26185830905ea366a258c5c30b7a266a0bfc17f0302060c3bb446f896211bc5d0813118050aee1d483a708da0aea366c03b1f6e01820bec143183e05f461b831518611516194854482fb30d40a18c1f17da11640e88c0916e606bc30385dd156e2fc20a1ca49107e2dcc4d188f906de0da42c5842d02aa28dc61b803b02863cb45af8a2f012e013c0ca8c3102fa1b341818c24828720fc5b989a30b1610b451b8c370076050c618467582aa00ec028806513a20cbc07a81970cea1d3c4e648f9985620fc5b989a3146e23e24d1c2d91856155447ccc37061e30c244ecec50bc120fe618883f062230aa41fcbed186a272c16c8c371caa18142ec883f18420da418f82cb16462fc20a1c15514920c0c1878c25185601cc3968e071c120cb42a381430eb100660e78019114d20fe008830718491d2e1948e9e8b57073c10345038a060fd41f7889c8a0729044ca43dd973a04cc60043a381f6085a0b8c1cd010205c400e8503040109ce2d28169016d05c62818f050a0605dc2d585a502d205c42d8808107120ea41ee8df901c609cc41f82d913c21d2c77083a31581140e040838d0016140c16789ab11f2268c4b1c0730a99140e1c68ade88ef29f46798ced0ace33c2126c0df04990a8e0c980df021a09360c9815504b6140c722808b0a8d08160fb821882eb0fd4126409b82ce05d4086400199c2081466b82d11886270c0168b930002074467140019886270c0168b9300622fdc01a8cc7000200a40aa8c9119c2119c226820519ae2ae425b84770d5217644e489d119962cb41518ccf063e01cc396809b095e05144b149d180a20b5403049c99386310c0168b9300622fdc55c80d2938733046488ce108ce310c14bc537151908164e48ce3040a331c18a8cde840b08146658011199e2724671830319bd081667089c30c0a176410289d117ed0816064829717260734102429793920a5c67149d199220e2466d82cb081127264e589c903a22e4a4e4ccc7062e337a4e1cce103ae310a376c44d0dda0f324dccdd9019526de1788d0c935b008c3ab8148934b3e744cfc1d104ca1e323a5c8550dd20ec44e883e30e963b4c542409d831a0272250c453094112a6254899e934312a425588f0825704ac29b853319151a7e16b836e86631a7c19847e78fce1eda3b0c369082d0b7e16f89da89a7024425584d286630d8c15483310ec20cf24cfc093030e0d1c112888b1d0e191c2f4866d1cd6028234fc363055216842d6869e87c332841f08ca692cb141c78245af8b5e2a3a26ec4dd168e27fa4abc9ed062e2b1a4a6cd731ace0c0c6b74717862a1c5a3a9c37b0ea637e42d38f068137013404d42b385660eaa457c3b7115d252e41788a2818f05bc063426984da09a448b49458cde0dd2417c3f507d2226a3fec7fd049620ba48fc4ab1cc1019603282989183254444f898b04ee266245bc8a111320ee43fe488388ce06d22c1c5a10b52160a42fc0ef1bbd20de02382bc904f252c633449588a61eba1ecc49507b120062a988b68ff7266c4aa8221124d1fae3f58bbf17be0c545ed47eb8fd635ec18b8db68fd70c6c18c8d768fcb151c06a810c8faf3aec08680ef0d951ef66918c0502662e8a3d8cf490a8a147c71647af889232242278c8a88931134224844719191d460d58f411289062e4c889b9076a2722024c04903151bce02486f3030e1ef2063c175018e025a3a0cacd0fd91c3e0bf8a7a8de7012441b818b831e062a2b7c9e30ff515560e78018888316ec2b741f3831a3bac04e407980f203520ccc4ad06b6124200cc44108ba07440e5815500b20b5416c803b00be25d400c838d0a1613f40ff815104f21b840f9848b115606642aa81f51342029c07c87e519de2fe42378c45089a0c8a0ccc27900320e340a8803b05b20b5422e81550fd606622aac1510ee602ec3fb835b094d0666575819888831554285855508b63c340e882c113ee13cc719844114721afe29b861788ce16e6226882708f115562a080188a9b0b5c515409988160262292c55b136d06960d2885e89a70d7c3a842598e1e09621cec183073907ce3e4833903e6025a259c8c111bd12c62378137026a2daa253c6f3144111be5fc8ced02662e5220dcb971c662dd203bc7b100ee0682209c3a306b21dca00cc20701ca00621eac3411d890f3e2cf8a90864b3df429985371b590aae4a684430e820aac2374237831e3cd210ac9ad1889048e4d28d7081073c3417b4019846e081c10080b902aa006452c829b1e36072c0e8808308ba010413c8389094e3dec26980e309161f5c4cf85e1024607a40ccc7af123d048e0fa85251c2222ac1588848810708dc00c85d503a2072c14d8f1b040e080405c81550106017c0cc80e700b22674304838f1e9e048c1e783250b4e085403b83de864b08744e183d506490f3e52c8f0d0aa90c9617284b30649020e11b801903a2) (ReplayFast.packedGroup 6 0x1a7e34f83190daa1a7c36f831b16351b7e387869f00220c6c58381430cc62d321d2c3a70dbe0e92387c69f0e030c6c57646d5860e1a7a35fc40107fe1eaa34fc01702861a7c5878b5d0cc70ffc1fd82cb0cc51a7e00b869f15ee00445938017060a2d4a34fc0170d230c5c5a94677835e2942331c52f108229c2253caa300d62b820d0c3ff07f6068213fc2c504fd11566f88a7083430b3c3fc84548053115c33b4017839e072c2aa81d10286005c0d0845d053200a425389e71fb2198c50044a7894e297c1828a54894f050c35f814307fa0fec1828ad103c215ac09b84318c1a09e634883f68343072c0d08a5113ea00b434f41a1839e068413c8431026e0bf450041a194260c0458d4017839e15540e88143002e06841b483290daa297c57684a7160d1b560e78279086204dc4fa8fd913f6129e1618e3284f309e4218cacf062e27c213cc3fd07f615ac1fb86930c1e09e44ef831714a109e656a89d713e906863858723062e1c9a00bc1d10286005c1fe83fb08ba0a646fb8029034210c425387230ad60fdc38981e10c1e1a4a0d0c45d0532004c0d0836f1ea609e235fcb1b0cc62a9234fcaa315c2198e33181e08b2f0b1453841438d3e28942cb814316ca1afc59589cb06022bf235fca6b0d7e050c5b2859713962bf43a58b63144a26ec3068653059e38da35fca6b16c62c4c0a18b650b2e272c57e82c514e217643268e368d3f050c7de46638cc601aa0a1ca6b0286289434f831915f91a7e0a18a25005a114c2cb8b630d3e2cac0088b13153a197e232840107fe012c0d5865f054d1a7e0a183071449050e34f8afd0b2e3c540a18adb0062114c1fe83fb035618343488b570ada04d41fb469f862a2d5a26ec72d1eca0b6478a842d1c120f8606d836e817b02f41f04485890a209a21cc18d0871103e0aa805b00ae1372032c15503263b1470780df0e8603742ce85a1021a00dc07880ef0fca0d44733840f05b21d84032887e8ceb09845f3894f04b226fa31bc5bd1dc9168e5c78ba3173e2e642d18b848c6b1ffc45b4629835a1d42186c8af100902f605e830d063232b205ecb8d06162e2a005c00b0179188600586748bdf002c3f445b7801620da03cc00b00f101de005807689f3002c27c42c980160b22247c00b091d02fe00580be85db002c17640b5801602d2023c00b008d16d6005871c89b3002c26c45b180161c6a2d2c00b0e31166600585b68adf15540ea452d830e028a277c1951c8a3a9c4a4815080eb002c03a80b489bb002c0c988848943002c02d80b488f3065c39d441f84be1e321d5c5171ddd0ade19482b6872b155451b43338a5e2b8a001c6370c76184c30581a9034e107c00181bc84e708c4229856d0902094431b863b0c26182c0de8003035508f601885ee83c725340e9c70f0c6a365a0bfcc1503a6302c0f182d91eca10b422f817d047a3034165852f02fa074c605817f182e304c2c4856713360c6c1818b6d181e1cb470485991dda1d7c3ac8570847b074c60581e31eca10ac16c86f30bda1d2434f41e3982205fc60b830f1825074e0bf8c17062a304a0bfc555114e302c0e88b6d062e304a0bdc507116105e601f8c8882ef015c02d812082d300fc6bd400b801605dc0b4802f81c60432005c965005e002c2d281691bf21bcc39841719c82032a017c17f03c605c40bc802f001605dc2da817b0b4a05a42d882d50a86043419e83ab0666295a0bfc02f0582002c0e985b502f60b5419e817f15821afc59a41e3805e078c502802f166a0b040e98a57158214dc53341e380160b540bd85b5005e0cf40bfc5e102f309cc017c2d90015009e0bf8f7f0add007602b805b004d002e00e81cf003a07344f9800a803b08f40e5800b003a07444ab401d8c52002c0178ad914c600d40d586050c3e05e400e8317169505e655481d3156a1c041058231084e078a017c629001600bc00e8179040100be0e9802f04e32adc1678b18847b002c11e827102f311e40bc423d8016074c250801d0daa0e5401a8171142e27a450e8a2303aa119c26681b7047a2792250c00b04e309c404089331536137223fc53309d511e60b88394879f025c19c40fd879e03f2098cbbb026234c221ec18313dd1036099840c83bb12ac0ee43779bee081a0ddc465059611e2067cb81019e2f4c1878bda819f00fc0678b7100222f140dd838d17c2114c1c48bdb17b2159c26588610d821b24337860f06ee00140d541bb87360e245ec40cf8dae2f84344860b0d6a2f6c2b384eb0a662e8a01fc0cf06060be46d282ff1aee0c1c5ed8f15019e0c0c17f8d7705f2369401f86d71b7100fe0678303185a00fc0828d22807f033c1818c2d019e0c0c31082f9060e2f6c3ab82ff1aee00fc229803116922d3423f81ab0c1a182c2f886b5019613bc27581270992131c296808d00e232e4250843d03751d5e067830706062f6c2b481cd1aad033e0678bcb06363662067c0cf1ad60c546cc40cf8eae36540678f151845033e63b87571b2a22946cc8127019e367436bc45f1ec9033e01885670d121814306860b0bb217c435a80cf01961b5c2758009020210941e083b9054a1bcc6c048a598ee1d5c6ca8df31eca0b64713845f02023674344860d0c1617c435a80cb1b320fd427585331a1d1d5e1878d988e2f3f2c6ee46778c161ad43068031099619dc701451984aa))))) (q (q (q (ReplayFast.packedGroup 6 0x37820d0c1d908d505b61ee8d16829b05342074161925e05b41d986f0800b0014136415d800a1b920a1c0051d590506002836c822b00142ff40b3800a0582038c0050d4d01ae00286a2809f098c08a401f809e3b6a00bc2bb05710016038871300e2007c035827902022994002801700660ffc1fd82cf1eaa0b12038c06b003e01c4039854d000a005c39282cf02860414390407180d6014400f8037002e01c439286db059e0bfc0a186f9020215540304071803e01ac00b82790202050c1678b2105fe3f52035c06b00e2005c1678b0c80e301ac002801714a6050c0828abe802f01ac00b807115ba1b5c28940a58a6e08b2038c0a50e4e007c0aa8279006e00140648a5115e61cbc302865700e2208c6f940a585aa0572002c06b003e005c00280a50e5228cc51a845f05a6162a052c005002e0e3400b838b15d207ec5578abd0166133c0d086790c4a07941058a78800b005c002838b14860b3c00f872900d628d413c8101028628a2002c06b003e0ff41ff83fb014a1ca451e8a3504f2040452182cf02820f1400289450cf509e616b805116bd0296052806b161a1c9416b827884ff055406a4279803e051629f80d31be609fc76d414387fe0fec7aa8e3682830ffc1fd83c507fa0ffc33d867f0cde19441b984210521029600f803d00d62a24529871305ae0144052853f02aa042c3f240a580d6294c16b814480d7050400b80a500d62d0c1c58a4280d701ac2cb85d90c9a0b0c0a081431c6e296a0a1c06b0586165c2ec864d014a005c1c58e3714510296035814314ca01ac0a182c31c6e19342ec86bf152501ae0358af3059629c432d8665003e01c40a08ae902aa37cc13c8a3304fe029213cc06b15e629e4528844d0062197a035c06b02bb005c22f858b003d01ae00b814105b201aa0a0c14102ba19c432c86bf14f2005c22f8f65002e117c0ae86710cb2007c2c582c114e21c920aec14108020ff41ff8fc303420dd41b98009084a0a9c32e867f04f20b2c0ae8a4284f30ffc1fd83c302ba290c29b8a2c82bb005c1c681fb155d050620083fd07fe0b0c0ae837506e600140a0415d88020ffc33885df0cb2194414f82a1083a0f2a0a0c00908423c84150401f82ba007c0a08301062e2c6a0aec27902b9052e3a9859f029509e600b848d0dc2142c00b415d803e050418c8690828b014476d401f802e051422f801f058225ba0a2caf3003e05040a28af715da1c9c16082cb15ba0e4c24683290a8a0adc1b382eb08da1d4c0a5c59d02b90516576831b0281046e26d8542803f05040a2837b003e05041fe83ff07f6052c4bf89810f8e021444c811b0af1052e00f8145146609e40a0801708020ff41ff814b15da04cc44b889b0e220c1418d8ae115ee0b8c22d8f0d0afa1544176414b828a09e40a0840107f62bb417e814b07ee25e20a5c14515da09e400f814108020ff40ca814b023625dc1fbc32907270c1457042fd828a2bb400f8141002e10041fe82fd1d6a06540a5816f023625dc043839285fb051456e801f14e6050400b840107fa0fec4c489790e9a19f408d83f708b60bf21fbc51f0d9d05160a28279803e1c9c39487250e2609e4302872e84f3005c3378fc300d70e1c2f1401f802e09e40a08017071a2bb41fb8393002e116c035838d15da0c1457083291e1a007c27c43f782820b5c035439386362bda1bdc5550e022bda035c01700d60e3456e4279871a1c9a035c27900d60bf617e8af680d709e45798a710cba1a3c035837b15c101ae32d866500d50dee00b845b07fa0fec786855f0afe2bb4567813707ed0bb61b783691d6a0cac176889885fb2bcc53886610c1e111c33b406b80d60c1c55181cb15ed09e61c680168283005c0a089d904f20e344fa42798282276400b83fd04f2283417e81fb13be27ac52e8e3685fb0b3c50c4279828227641c580168343133c0598f36828306844fa8a1302820c5450f4141943209e4500848d05fa19343378fc3141a06844fa870b059e05044fd83290a360bac00d82d706f60ae217ec1a113ea00cc50c82c5859e1bd213cca1303420bf44fa41a18e16051636b801682870b140a0c4550d55005e34f8145002e287c0a086730286284c1818a01002227ec3318a18828b050c0a286630a5e09e40d081410ce60b4c2c5842b07fa0fec6f785ed0a8218841bd89c484f3005c0a183fd07f62c1c587856706062bfc7e784eb024e09e43634145828a005c0a183fd07f62d745218b4d0ace0c0c5908fcf14ca049c218868883430e4c0a2c6731e2a05060aa869f002e050c1fe83fb034227d457b8aed0ace0c0c5708fcf024e05041fb8a330d26183c346414187fa0fec0938141028a0fdc2cc868b0cae19bc0388fcd014a2ba213fc04f009a1cf20d0c4a702aa005c0d08b5304fe28fc17f8b1b00e61c140a0814501ae169213fc01716a619cc0a1803305fe2c6c039854d160e09fc5a641a1802e050c18a8a69006a06845ae44a78d3e005c50f8315142501c60398071094d1a363448a508ce7005c37c87230ce60c5439346738e46005c37c81430d3e1c2c339872907fa1a34215842d05261c9438983030e2e1b6c2f18e0906f6198c2f685128d1b162c39282d50cc6144a339c69f0e161c8c00b86f90286159c1fe83fb0712178c7e683030ce61b6c346807307ee049c73b469f8d3e005c37c831b0e45) (ReplayFast.packedGroup 6 0x1f6428807c86133b1444a42f385e626fa0e9c30903a50ce628a854286670d542cd41598ab60562186c5cb061908e61a0889c831707a411c4117822e062a17ec2fd154d09660f482168437086c39585210a3a0962179c5210ce909e61f7892a84e30d8c762426d8c2a39a211dc3871a29034e24f863680f33f3c0e88079007e34a203cc07903a227e203cc26d00f209c411d407980f2034c16a8a37028a00ac1688d1a81a701e416a8ef5146e051469582b705d501e613683951a120b2c6f9806d089a326c13c838d1e2a034c1c48541067201e468d427980560bac68d87e1079909b613683951a2109b61368d0b04e33c54015426d861e343211dc2f9100d0846225827083b332840128d62834706dc0d1407780ee01f40ea41c1916a08944014083810601a20acc1c1047504260848035005a2eea084ca9518cd007e084801e825326cc2a040d78aaa0da206ac5c1097615ca00dc0d500361b5c2a040d581ae006c7f185e10036035c2a0838701aa0b541d740d5803615041c6812902fd006e06b8159071a246c00d82d905aa0b041c480e300f234f46a98d4b1a9e1194443407983b20e942f0401b8036056400c80791db5006e0ac80e5028a035c011803b02b20e24028801b109200641c6891b00f2075406a8ef115360f6206ac1d505e60f1418083330b120354165897d130a254c3e7899b04da263206acd43060634ea03cc02300ae035403c853f03a9056606b803b02b20b540288207070e1ec40304159807605640f8c279053105660bf80d705820b6402f821106f904a669e8d4f05960df206bc12900be035c0ac8507040d05660f8812905b23b1406b82d5052600ec0118207074205647e7807d0add07c609480d702fe008c01d82d905aa0a4c0e282c1149e0df20e2c7dd0e8e0dfc57240d782520b6416a80230076035c1c682930712025c5088a0b072603940f88fcf038a15ba06bc023007604a416c82d505260e341c4839301ae02e47958a150add0e4e19b83cf0172138a094c12901c625bc13cc45f040d04a64b7842d02520f0c1c98f1516be28bc713827907c20bc21c9c96f08be04a400c8207071225bc216803b00c2389c13c82f11de23a92094c3c302523d92199cd5b1a7e0e4c1998d54878b35745d983071a8d04a61e1832b08be081c22f853b0b4216b400c803b1e2a0dbc71f8e0f00c22a6409487b519e233b41818ce887870f0c1e28145040d0f1677a83c282cf059c7da43c380320f0c1e28d5906262ec21e2c30f06222ed21e1cd511a9a0c6c5d6437980ae0de21d7c7b10de50e863e4833909aa135c063437d86fa353c62d8d3d00623b9a1c9c2cb1a7d04a60948ba91b862ed2094cbb3172a2ddc2268129071a0e1c0bf8baf020a0e82094cbb717662ddc5ca8a8917521394103888907262e1c233812909960e245d7439d866a10942dc439389ca081c01c8bb305820b2c5d580511c9e01821c7c61f0c22082c4568009110509e60288278870b12ac0488dc91d0a076a1becceb0a6e353a1bdc1051e150de62f780d486eb12f42f58aa086db08dc373889086cf3e3416682d119fd0d7e1c682ea86a700fc619432f82aa16ea190c859075e218a186c5c70b82273a180c635061a22da17fc1cf06ed005e1978016819f0c4c06742fd86aa0d4c3f842ed80da26c2169c2d307d6252a169c82f131d088e11182d2842317843b681d98fa606d6371884f06921e0a096c499043102ae3b980bb06be207a054c5671a99025604880a30cd60252022c24b064100ae015804516ea0b64054404585b20114054cef50d65011602282eb00562e845cf81d90dae0bb2022c2eb00560e1c17683870062115c0228689139602a45d1803f039a1372054c60b0d6a14bc275856708ee07345d0404585b20e1c4e58ba51a52162c0d686070bba214c0dd8d091bde18841b7402b85d60bf41c382ed05fe115c04089cb00561a24302860d0c16181c30885f10d6a17740558301026604b43de8ac5192e2aac2338f030e7213ac23a80a90992131c2b184b502ba01c4022862d042206d2180c5f101960c6c0808d2315561bcc0dd8d04805700ac6948d25035a0adc099860d059617c468480cb02021bca17fc9cb05fd0bf64e582eb1eca117c17682fd05ff1d9c62942fd93960bfc17e8d2085ff3d9421682d90636347c26580af0d1238746ed8605020204cc3378e2706f20c1c1e489b685fb34940ec8c5285db272c69589d305fa0b6417684dd1a250bf64e58d2b039a274a176cd2705da28dc1818d2a85db349c1828ba685d70bfc17682eb16d50bb60e88c0305da2fec18a8c0685db0bb45ff8c0303a20c0c60342ed85fa30041768e09085a3d92176c2fd180200445fe8c0518060c0477a8a3702fa301c2b38541059614bc4cd858105d90c0617e82d918010bf61808b6b03a20bf460343018622300a17fc555114e2fec0e88b6b062e300a175c2eb180d0bf61878c0285db0dbc44a8c0085d70c6c60142239036089411142d38f8624ea161cda70ad236a215dc4b3101222ea15cc1630e050ade29780310d122a3430584250d6a3c0a153c7cd07821e0a150c0ef141d0a7e3a78df285230e3c26c838484af095c3c64279809a0cfa136c0930739004e009801b0bde0182131c77d0f0a0edc3f141e5862a0c2c63e41d980621a2430685f10c0a19bc1be8ddd07da)) (q (ReplayFast.packedGroup 6 0x38c08f415d912a048638f8121044a210c38f8121044a0f62090c7cf0e3e21141ad839281c3019c1c8408f81020482027c15d103e023c027873701c21eb40c0892310961b0c1064181903e023c027840102ba1cdc3d6892312d21d8c105820d06ca0dc2070c08f02ba207c070804f0e6d0386047881f07e21064425408f8ff6023c40f80e10301023e3d6815d041a024404783c30e6d083645e88e881c3057404787370f5a39f4491408f903e037440f805702aa023c150840e811f207c032884b011e03820c0c71f10950576469815d12a103863d6818f010203820aec81f033a207c3d6888d02ba24c412a8253190a1fea0aec269103e1eb448b89530a22170c2558181111a043c0ae85491f0e25520aec09100e2057430e820d0d75094e0aa8177083a37520c0c181031a22320ebc46508ce32720d3c9d7034e075c0168bbe84a3155444a412980be00ec094423188ae0e92059c10f0165082e498893f0442244a09bcb7d026e32020f0cad7050d076612e8800837b129428441a1990e2dfc18c8c6882e729d44e084f08153321c5c1831718d9011e0988007000615540b9838d008e02a46a941739aa20e340234131800e000c1c681311bee1174023801a826301047d9838d0b1204c419285411b5a266c1658d8701c61bca098c38d0b1204c41c683250a8236944cd84eb0712038c07286c11b42219c45c866f09960edc1f5837282630e342978541139e1fcc4b9890f0c9612ac04885e51c26076c0db814503a9011e42d82c2800f000c1c68007195e30f464a81f7191e133419a8caa800f0e3400381cf03ee011c6d78c831a3a000410583890342368a023c32503ee11240238173099613340984173864a29b2023cc4b008e30fa09bc31b18f904c61c48cd0800f0e3463f8dad08ae346419281f719aa3bfc10586c10d92187c307800703c1048e2238c808007000c65b81c900d2008e00181cb196d000e0018d730046073c6984047871e1b0477f402398ce008c6ba80470abe35c40918ac303ad011e0018d73008e07445dd404798ce008c6ba845700062b54302860b0c0e184c35a85dd008e38e47148423084e120c6b8812309d211d42de856b097e1af4334831c808f319c0118d75000635cc67c8123045e2b5430586310d6a090c14d882d041208a412384ea8047000c6b98c67037a2eec01180471ae2075c30286131c7211f4370404798ce35c40eb860b0c76157c12881371add008e0de810918ce000c6b98cf91ae2075c305863b0c0a184422d8243004608c466184d703f6306c09882f701060ab42af857d0af6011c1298173044207620dec00303a235ca001cc6709020c4420d8d31065635c40eb80030c0a184c0de80631ade15b412881271be50cae1888c6708a60caa20dc31118ce114c0e6832b97760424788432984121b2a188c31117760ca4359832b065235d4633846b0c161ad40fb8d310ad233e423f8d7486530cac0fd8c1b06222eec194841b026a35ba20dc32b03f6306c6b88c670e5e18342f8876b01950cae1888bbb198608c4194c1cd1a610c4624d808100d105ce6b18d710dde3b9a0b3c41502ce105a0a8c15106260c446924151974a0c3c5d0410b87ea0fac488885c81af26f441280d7137a2094279848d0aaa0dbc194832b02aa291c0e7810b0df6124a085c32906820544009810b05e2015c545814b042a0c0420d813702e505460a8846f0f1e2234450858d10d9042e0858eda883b07bc2a98e1100390cb61ad87728217042c01c81550bde0cb405a44018f5a021439b888c87ff0c5462743fd801e104a11ac49f07de08d21fdcd170606342a1fbc47300e63e6a1f0c415082e167c74e43dd84be07520f1c36f03c50f661ad8778879f09241228914818f031c50543cb876a1eea1e4c7db036a0d1c1ad82250f710dc612e858686430dc470040e18b7e0fbc070419f8ae20c840cf87de84cb13fc29e8265144d01867968e2702aa01843a2809700a21f521e2c0910787060454783af8c8e17a4051428392a6092c45041b3877e265208ac0a30bce04520abc1d713ae3bdc60e4075821e15240ae401788ce11946544009878636f40d982cb1b221bcc080800917c632346dd801702fa1cbc09989b8802f0f0c6de81b30596364442982d11b5e1bcc2a08155075e007c06f80170b6201d40bb8d610b121b4200bc0510712005a03ac3af078636f40d982d11b5e0b2c6c8801f0a021bcc0858cb308ce214c69580111b3e0a0c080815500a200245f18c8d074a00ec0cd85b100ea32ec4dd84870c0a182c3018631098a29140ab8000836732340048be31b7a214c5338cb2801336f41d78cb308ce32341d2814502fa00c46958853078a1cbc082837b05a218bc302860d0c0e002410386110be217740d9824301962d9c23a43c5806236f44298a8c878732346bf8a891b790ebe646805f1b7a0ebc6bf80351a56084465943af85821bcc4298d911b7a0e940dd86a90d621764307872f02fa32cc2048708874b114c71541c18382224a1cac02309f10e4e4cb822512a10dfe1fa875c86fb1a6c55043558a16381217ac9a71102352417a8d38853f039412f80da849f155425c413f951e04fc73241a38b7e093c6e8419d82aa037401b8089053d048625586190d72388c0d18928807b09540f483271d320e8c01e8121033a1cfa15fc435057d) (q (ReplayFast.packedGroup 6 0x12e29781bb09d900366288c5518920034626402d803200ac0048f150305002600c811f1a22002401583070059002600c8d1b1a520b4408f8d1118a6012c03180510de601ec17582b70012117c366858b1a4a03742068ba480c7006464d80631a1101ee009827e80c70064694844d035a117c1c683870b160bac6908d25174a02bc09983228097016400c82d51a12346c69482d1023e3444629803b193606b41c682eb0062012c18f8b231e5e1982025cc5305d600c46848c9b00960a0468d8d2905a2066c1c3807b1a420bbc20480af00c6176a0d6c0191a3634a4168844d0012214c15b81bb05d61aa42ec84090481047e00c8c53023e0c1400c8d29023e346c1688c53035a1bcc1658009056e038c17542cb807626ca0d6c0191936346c69482d118a6342459686610bb2183c35486ff10a60b2c0d64305803234a464d8d1b05a2113416a8d09165a19842ec860f0d521bfc42981ab059700c41af42418712348208fc01900563c545d283051a4900b600c8d291936119c015838d10a6314c78a8ba5005a1bcc68482cb151903ce079811e8127024c120433388e20dd2195c4ff0b9e14f42c24321864201444904321858216dc49042c381360b0a133c25504cd04fe1f5813e81ab1df406a431d895e1cb2134c0df04d10c4624d849485933af401142c380ae0b0a13cc35704f10946762872c83cb127c41c41b98dce08dc188836c82d70d0c0f2809c819b074406b408388b6020a011c0230a8205ac12880cd0aaa0dbc01185ab037216a418e41b982d6008c2aa836f039e072c2d58039003e175410080b9064216b40dc821d059204947088519091e21f2190c16b0aaa09441b780230b56033418ec31d01c63b6a18ec325009a014402b86ef067a012404e8117132626842c843178e1a20ca17fcaab0a6e14cc6dc416b8046128c25282ff0b9e05aa17fc1d10aaa129401181cf040e128c066801f01c6280c4cf849d01ad033622e80230aaa0bfa011c55503a2229c18e855506de22540148023019a1bbc18b431d8aaa0dbc22d81d10032020a18bc31715610a161a5822505090c6600d8c5684cf099c29281f2862b139406486b2862306343c941e586660d1c3e2415583ca3202038c62d00e1031e0aa80c682bf05540af40b582aa02d200ec155003900f60aa803c860f05541bc42fb82aa0e820b5c15502d504b60aa812c85ef055450742f382aa13ba161c15509410ab60aa847882ef05540bb40fd82aa03f2155c15505550a860aa884c85370554569427d82aa20fa04bc155012d03660aa80d8831705540c5427782aa282a03dc15500f509ae0aa849884d3055441140c582aa0312132c15506a109760aa874484af055436c422b82aa151a0f9c1550885071668784b71a2106ce7b988dc816709ac059418392b20c6c4ee415f855207120a9c38d005504f60198210822f266c0d98846820f154c1aa40d58ef20ee43e3409d820e254406a8991013a262c4cc83e5022e04fc44f411792a2266408b87cd01aa26441218790822f03544c8809d13160f943e68951027a045c1ac86d2827b03544c887cd0f22254208bc95102aa091c49e8119083e165401e8e92820f254406a8895132202744c583e31bfa090c1b787cd134a227c0428bd103a224da06ac0d51332174420a811712a2041c44f899701aa266420c8f6d087a191c2f483410f9a021454f88e681ab2544083889f030602744c583ed027a092c547884301aa191c272863d07a2038c53b41078f9a045c4cb895100ca210c0c48f6d13de191c31e85e90c8617d475a8999013a262c1dc89831c1e3b142cf83410dfa027c0ad815f0102041c0648a7307d20c841d4413f830609dc09f824b060e3a3208bceed1f72210c4a88213027a266204ec1531332084c08b809d1086052c134898282a7027408b814b1306054c77682691085054e04e8843027a254204ec1171f72019404e8950822f25443e6899106b2173408b824302a6266444782470eb224f42ae82571ec2239c0408e9304f9054e08b8243132215440a98997077e210c3ac809c822f1f344c88359045626640f98dcb04ca045a115c7cd0f2226420f9c715113d04f644f813d031217042af888f04f6191c1bf87cc827b06242e0855f111e09ec32385f9113e0974115899107e635a409e815b020a07cc3e6422b84ba157c11588c084d30ee44cb425d831217042af888f04f6191c31e889f04ba262c17d8e6484bb2254115c34104563f8c4cb422b8772052c4c1409d813a227a106c01b1a6e355c18a83171aba07445d9412382aa00dc0e488aa816b016c0cb8057016904861c6800282131134091402980522df422c828f02122e740d586070bba2e2c5e98ab7005103360e78394805309a45b7825d04d22dbc0908bd716fa1a240148bcf0c1a17c406680ad17221384053860b0c622e742998329045504865be826916de0484106426997760e345eb8047177604c42aa8bd5089e2df40d4860b0d6a21841c48bce824304845dd420d841a09760828b9c841b3c2c2268bd2824302bc1c38bce813b049c04e8991112a1c541f88245111e1b4c49e82f3009d02764b487cd010a049c04e8121048a223c49e82f3009e10e404888e6824302744b487cd010a2b24473409d932e1f340428183024227bc32388e70bd2024404e420b831a02441d7827a8303) (ReplayFast.packedGroup 6 0x3543c3802f0ede1ddc54786410d8a092c0ba878281ab0284041402f805e26943c3402f805e033e0728507147500be3c1849f0f0a16f407280d50f0200bc06783570db9035612f80e50f06127c3bb819501b602b4145877f0eea044c3bd827101a9033e3c1849f0eee1e04024802f06ae0fbc13c86a1050e091c32484e50eea11ec0f487731bf502b64d6819505e63bcc76282b1056a0da2017c7830f0201243ad4015802a0084796822b005d029e0ff8f2b1bce3aec09181f48143142c05040a383420c6c73c402b80560c02050cebd09721744130855506d202847a9854f0b1e18ac6fc829102ca0aca050c4a50aaa09841bb408d8b6a37ca041c02312bd01be2aa83631b4d01ae05d84ab0ee60244137806f0bca17a470986bd03ba1304035820f0a562472037c773012214b2002c7f7004e02ec255877301220f1441d881d000a179c0514047922a1ccc2d9404381760aec3b9804f0156010c75a8195008e12ac048861b1c2617a435b852d10420eb443340478232095405d82bb09561dcc04881db036e04740a7859905ed010e3fb80270156095405d82bb09561dcc04887b5190a02842f285e91c261af40ed81b7145e075424d8929020e2452014cec50fee1dcc75e8293052a03c43da8029011a01bc15d8c850122245426f83cf05aa088c7088a0704cd005e1cb8001025615543d7854102820b6416a801717d231bc63f8047020a06ec014805f0d5e17c40b84017800204ac2aa8541002e322435980ce802f05042aa82c1002e2fac0828ee108161acc1e38b830d0617cc0658133190d005e1038141096e0c4c0e6805f12862192000c141002e14dc160855500860b542998d8f022e00c4118837b0c52029c05780ad0c0a36cc000861109c232c41948024808714cc29b8e331af9005e00b817d02820b041ce804305b2005c1038555186630a40e680ce8087005c160808305822a2430b8bee802f050408280310aaa08c42a082c1072e0b6416a80170356183430585f10d021ad406583c708163b846d6862f008a13aa00bc043056e005a0a0c011058238cc00883ff002215541608e3318a504d629b81b0825f07cc090c2e706d6188a08fc01108a2394c175411785d614cc0be410f86360c5a084cd651646329207cc1b50fb608941e4895d06921efa078c32d017503b62aa80231d7a006401181cf1f6e3f8c20b8ec5082a058c2ce81d1039608fc20184c281d703ac023812101da03be0a280eb987a31fc62580eb1f160842075c00318fe03ac29b800881d7074464080eb18fa0c0c63940eb83a20424023845f00e6162c16082d5070e31bc18e8c7b05de11940dd839b063e0b843544047808e03aa076c55502a9011e0e881551906000c023813103a20b543d78c7f18de14bc0dd86ad0d6a13aa075cc83062a2fa2070c28512b502ce119828903be3ada047c08f108e03bc4ca8fb901de2654047884712aa02cc075809d0b9601943e8804f11d6082c12180e081d70d04068815c816703bc4ca808f108e1c7c4aa87d1013a0a7432385e901de2654047884700ca2a84451408f811e0404077899513fa17f4530408f81de26543e8809d12aa0a7432386450bd202cc07588eb07aa023c54f40eb91461f4404e8955053a191c2f4808505fa2a7c47540b38fa202744aa829d0c8e061c12f8255114625044758091016603ac07689270c12261a077c0ef021e2984077840b0c12067a077c7d1013a03bc3aa88ea81df102c28180f90816008c3e8809d06c23aac06e812901de03c413281e281f3102c4cd811f080a045c07f80f91d56228a08fc04f021f23ac04e85c90fa20d840c784ab01222554369843906363a1a07cc7d1013a1b0c47540cd9f9e075205cc091030e0502041ce33183901ee0ca8ed080c7079441e404b84ae085a021c031052d00b6087893480570214131401387e20df2008c009001b311c006812700f2035a006c009001a00445cb81cd19ca072465a80cd1a02311c0978cfd0ada09cc65e8c9313f2258c0398cf500260bac11e8f33079a08bc67d860508d23c3a009c0b9133a0512008c0090102035a006c009001a000c44a800906ce00240088cff1926119c0068003188e04bc04e84b71a02004c021805119ea00ac30286070bb2177434a82a50dfe0d3c1cc80d4805706bc0e88b968027002467f800d013a00446238b5f1db60bac00184b71a020adc68182c901050046006800319fe015c02d819700ca0d9c04e84b71a02072c0e783db016e33942ce8519072100362aa8666801300ec004800d0022004c293802b005a3f3c03982690de60c24128899d01f2293a015c30f05f23432009c009001a0be400c80130056071468782d1062602745cd82d50096101c19b8fe30bc1012e16a80790fb609b4770402b805600b600c815080570024006801308a600ec7e78073047209a418f86f3005612dc68382c719322c8c793866080573f3c01d807304d21bcc187802b04a23b82015c54108520e345378d051a461bb41754013861e313a008c3fb1a32111c0088d1d1a2e004c01682eb1896293465f802b03f2006a016c1270e5a05b2015c1351e6608ea009c857002334642238c4b0a5e345c2b38f92801b002416c8153062200ac78a8019005a00440098f65071210b41788ef11d4a07dc2d1800d035e182c30386b50bba274c025831b1a45)))) (q (q (ReplayFast.packedGroup 6 0x1bcc0fa8433127100de011808304c206f44d28123006e07245178f2b1f7e094c08b826b1cdd020e0418123006e0734045808904560532045c03706de225400180231f7e074a041c36f0092004c091808116be0144377809d011e12ac39a85910f9501be13780910229011604c83250c5e09ec323869d0bd2192c08e40138026011440680e30105011600980c511a61e6c46e804501422384045886b07ea04640c3835b036601bc04988d4818b004c3cd88dd008a0284045886b12ea237c1ad81b30665022e0098045014206cc04588e101ca0a7c20f88d907d20744617408b8192004c46e804501422384041880d12ea237c1e088d30116031446b814b0662236414688d4818b004c0648083101a25d41dc88de8117004c0648083101a25d446f808b0772235a045c0130192020c406897511be0f0446980450142238446e814b066223641e988d48107004c02280831f72237a041c013008a017c46983b50e92235a022c045010625d4045408380260354470404591b6004e4ba8013010601147c380dc808b004c4ba80ff0106037c3d18045018a3a2443a40c5833a020e009808312ea03d440940138106011405080c5005e20640c681390fea0654072829f051620440098829093e0fa41238e8e8273020c062802f014201140938138818b0314050805f00ca038c3a4813f0276023c1da88fa827f21b41da887082770314071874900be04ec3ce83b50f3d04ee7448044818b020c4ba881700ca053a041c0c5010602843d4804512ea243c1e088eb095223cc19883b911f5020e4ba80c501060372062c97501ea03143d1804501fe222c32286b90c821b141e088e5044a06241ad8e890952127c43a88ef0772251c407825f11ea164c15480e5135a1d7c47e852f07d21102062c045018a3a2409f8045031225d409d83c110f2039412f807b093e0d34009413b808a03140c48975027621e4474841f04e2020404988f0827704fc02280c511161904362813b01ca097c03d81508277011443684a9077204ea09fc0c502a604fc0aa814b053e0ee44384155808a0f0443988e304e212a44764153808a3a24062413f92ea21e414f8900818b25d43d38225008a10dc32086c5018a054c09f878882a701140ca829f01ca1e84145815187d2127c2738012818b0ee4062414f814225d402287a710f23a2448740ff81ea241a06ec0dd121103d606a80dc8167152405940cf8ba60ce42ab826702c63ba2062c79f02961e82022c04501aa2432022c0cf10ee097c0228815019e21dc0628eed1216039405680fe818b241406788770abe031412d817b0115033e02288150f4a033c45f821f01ea24141ac86f681ff0ee447b40f5808a205407a83c1076e242c1d588f681eb011440a80cf117e087c0a0809c819f092c3d280cf03462412067c0cf0bfa242a067c045102a08941dc88f7029603fc29183a90d0e23fa022c05f0abe027402280dd121624140c080f5076a23da022c09d1f72157c06788770f4a24141ae8044819f0a8c0328905018b037400980cf11c2054c43d814f019e004c470815310f624343d480dd1cba191c34e8155011e017c40c81510a2e26d448189af14fe1d9415785590189055606788e10026054c43d83bd033a20620a9c90d0f520d841228714819f004c06781530f4a21dc1ac86a482a708dc009854902aa0d840a9886b04920fcc54386970d3218cc2fb86c5016702cc2728e2e82a715240a94155846e004c2a4878b04f1054e1238278819f033c06e414f848605ea06ec0dd029d05461d988fa8027004c46780d501ba232c0a8886900ca202c466879911860f0446284a9118e0cc41dc88c882a31e6446680d511a23a2446140138026084c468401382a2232c3cc8013019e21a20a8c0a111a20544776886882a3230c4668e890f31053e045890e820f02840118eb881bf037c7b580dc81bf142c06ec08b077e20641dd805f011d022e083808b03221e6a045c1070f4a1d6c350864901161e240838a8f0f35022e08387a70f4a1d6c35086490d321b1424f83ef04be1e6c27387991f5200bc0c980df01ba093402b81ff01160692083c14f033a041c46f890b06c2063c2058817077a0ec447485910dd6268454182ba820f054408383bf1029041e0a8810706c2063c1f7849f046a1bac29881e082a306740a7c01310f2053c1dd886c829f0efc02f87f480270d642df8012827721c4198886e8273206474487f4826720ec40288670b5e20aa035c041149e057c2f0400580d6001204cc5c5061a02644b5412585560daa091c02306de01a208bc117040d04763f787950fda1d0458040fb906a20e416f883081ef03dc07d82f7029104663e0879a8027063c00941179f3e07fa089c3691e921bba083c8df077e2032017c777022e1e1c017876f0232061408987830f020ba4350864906ae04744928345020e127410d8774823b1e0c08c878106ae00bc3b781850226175c3b84107822e1e1c017876f0232061408987830f020ba434c85f70d2e1a1401181070efe0cac27f81d904861dd42a5813a823302843c38117820e1dfc017876f027e1dda089c1070efe00bc3b783e707da1e040508786820f03543c3802f0ede1ddc54786410d8a18fc70986470bf2092c01387830ee212ac0838775024a09540db81db02b6127c1fa8577027213940648206820f) (q (ReplayFast.packedGroup 6 0x17ec3684007863222cc62f4005838e07340a0824304c20f7412a805f002e00e40fb81fd0a82004c0038461003a0014304820500960a6c1508521024100760fb83dd04aa09843cb8068800f05040fe854104860a3c16c8007004200143048a4e802f25d4014801703f2017c12a81c7039a0f7413081410486007402e8013000a1824025829b04321344290850d025d00760a0803b05b2117c009800500960a841eb801c805325d40e680210002028c054402586de006644a8018803f2a6c2b2401d8bc200660008136802b0c641858c5e800b104c002400381560012000c00101c60004001838d0a8200940108009871a150414780090de6006476d81451c4e007c4b780e5085a00541a0801d074609640fb8ea4802b04c40b3816a800700542aa814100b20b04000800305ae00b406c8e3300e600a40b4402d802a000c16b855502820b0471987eb005314dc022400392ea00542aa83f90352181c2ee814100b20b0401280a1000200e401481c9039a3b147df8e3305ea000c0cc818b01e100560008edb00a2013400f8145004a069c30285d912ea00541a08369063e00c40168011148e38ca016c02f1c6600b2018c25f032a2a2c6fc8077146100be00980a1003a0e8c54c860904b207dc2cf85a701260c8200ac00112ea3b6c02880390dde38cc0088015026100960128001051e00bc16c838d0a82002400980e5052612741278609051e00bc0358036805f0dbc44a8130805304d40d886ff01790096012814100b20b0401183f9035218142ec800101b203944ba8ed91c66127401482d706d60c7c01640298c120b6c00182bf0bc20a840f682aa804b000476d836f112a01443778e33026100560ae804f00c21f9a000c015006200044ba802185b23edc0a083e1005202ea000c01500be055c3068653002a15541fc803101420504160801300020d0416b841102ae1814308802f0a6e35ec6b28ca50042009411080628003005416d89750aaa050400082c11dbe13f4719800301e21824007899d057e0aac07c402f82ae182c31886050bb200b4022816900420b74017822d031a0252018c01500be0054000805d006213f4285838712ea0b5416c8141002600d407080370c120e9c197849c806f1ba442a816102e618041d64035870e117c17d80c704ee01f40fc82ed0add00c6018836b063e005416b81570c1a194c30285d90aaa0fe40a082c1082200b60168537021100c600a897500020b6c2aa814105823b7c27e8e330006178407883fd05520aac15f899c805b01140844021820a307200ac015007600dc010819712de26cc21787d6804300dc00a8009007600640508f2d1c4e004c4ba896f13661114217820714761acc0d486cb04860954013860b0412182412e86310a1e0f841a08021005a0bfc0878852805b08a418683010ed2098a010c26f013a023c25884ab093e247c0a185491261007600980a1009e010c0488004802b00dc016807b010603cc10381ff09ae1d240cb80650202055c30385dd0c1a17c4050805b00ae004c00a834106d200740e881c91f7e01e46f98f2b00da023421f804f022e029c0748f4f045e16a419f82bd08c60084018803515960d4c01f839f1b6100c60ab860b0c6218342f886050c2605a402980cb00620292029cc191c522fca018c275049600c41108471125900c63f989c7022201ba010c20d02fe00c4167839f1a65007602d81ff040e0194050802102ee07bc761801d012e1b8427a81bf019900860108116802b00b402b805b006e01ec04180f30e92019400a80791be63efc036804f0676044a00ac037014200b43a4807b040e014c079801480f700dc01680f3039a071c0e7807b00430084156407b805a016c01b801506d2025c00e8749032e0ae403f82e5017d00560cb801501a200741fb81b1009e0b3c168800280d3009c3da80470fee088c06980ba805b00dc016806900f600dc01680691e5a045c03ac0f708760872034c03712ea28bc03a8a2f00d20da40168207002600dc0ab89751e5a182c31880a1022e082430480850dc2116c7868a59091617b4043816f07be022c049c39101231b4424884ad09a615d2045c08b14120852045c3410142024404582d3152d022e10684710fb207040858966810b075454d80c280d300b401b8f2d00d2021403d8116810b065407b821d0b3e02da034c02d040e00dc4ba80a1145e01a403ac3270086035a034ca2f1c4e3cb408b860900a6075475284971ad9014e07686e114b205ac244848d00a500b6009803702ae183432989750c1618c40e7825504be07340348341048602840168609000a00444b882cf023d00b676c83690682009c12180a101ae1fac061808b04120e5c0fc82170542086407482e30a1e024403a853503820a9c042806f159200b2048c0270452024c186810b04161e5203ac0270132089c03a83cb0f6d01d625585c304de134c048808f111a01d449840998b860894105802e812708a4186827b0c8e18fc32085f90bd218cc362864b0fde1fcc3d980b30f29022e07880048107065c10385d30702141415c885f080e045c19c8638800b02ec02382230ee616f42a4820b000901160eb85b8806f00dc01d89b30d6622541b788a9006e25bc222803b136628ec10381b904c209541218203085e002444a836f0026020c08081290089020e01d8f2d1c4e) (ReplayFast.packedGroup 5 0x26000800f0142000c04780130016009c1c887fd064e25b454080b90c4e1edc31f89ee800b001c1038003001e0004283804f064e000402780a1000a01d41c840078002000c00581cd039e00244de81f7000e013c00bc3a31db500260e781cd137a25d40008003009e003c1cb81f90f2d000e00b80030002003c005803b0012005600081f080070004009800f002e25d4050800b0486073412a825f003201040fb8e27002a012c0014019848625d40508e91002a000c1d181df03f200fc09980370142005400186090055005e00780130016000400c80168043033c416401781423cb400a803900a200845af8edb002e00140ff81e90a0205240484019801e004c005800104aa097c00c40218ba6046a00cc03900a23b6c00a8243014225d4001805503f20e5a00bc043022d002e071800b001f0004007836f112a011a007c02300020092005c00f040e026c0ff84d7032e02d475d800b1b8238fa007c975001e00041b781cd039e000400c4015806a0b3c008400f832e1d240e681c7039e000404d82b90586217c0868ebb00b601fc007801500720e0c02282cd0079005602789bc801f000414c842f08be1b2a003c1fd0a8100160bf820d002e04f4010400192ea0014003814100be0164007804900020ff417b400f800e3b14002c007009202240a080130aaa017c4d28005133a003c00a40498aaa00143c680078aaa001a000c00101d5011e00080ee808b00040f5403f800204aa01ec00112c100e60008918806f00044a1403580023142018c001189d00be0008c44805b00046264029800230e2010c0011875007e0008c54803b0004630401780020c6200ac34101761dcc02380150102027c2f486bd075900563b980bb068215bc0db802d1c4601240c681870c360d8c545866d01f5001e00080590282004c02f8005002e0074007800701d6099424280f90de609f2003c001000a005c0038e0b020e02c2003c00500be004c0a08017003a003c4ce856f0386019c54d80151dbe0a840fd8006802b0004002805f0026050400b801d00ce07fc0ef801f07c2051c00a401f800231fc0148be8803b000401380f101d600b40db856e802f017c00282d70042007c0e48705003a003c4ce8edf00da04b40fd80070142160c38340078002005c003401d8282004c00e80a10939007e16c8341004e0504009856f036e007c0508509005a003c27d899d03860492016c0bb070a1dca00fc00100260074033801e8043004c02f800503fe0084705800100ba3efc0ef82d90282007401e8be502f200a608285370265008600081ff05b215bc4d4801e803b02ec3b987f7190a011a00bc0010256))) (q (ReplayFast.packedGroup 3 0x13a003c25f04aa000400780a10006023c1018541007e077c006400580260004001809d0956003c050826f0016001c0028009002e03940178001011e0e443fe82830772039c00c81fb071614340f3853902b203f4018830107da25fa00cc02f013a16f410085fb003e077c4b685610a5201c45404017800a039400080030012013c0028007001e0284005801903f6005a00cc04f011e08042fd81df07220074299800d92a624fc2d788a08013141c00785fd09ee001c0104005800e001400682eb005e00cc01a82c50caa17cc081864f0bba112c0ff81df0006003c01484671c76002409380db018202bc01680ad1e9d) (q (ReplayFast.packedGroup 1 0x6c004838d007e0394141400980760052003c001000a25d4001800b000e07dc0044007800200144ba80030016001c0fc8009851e389c01d80110096) (ReplayFast.packedGroup 0 0x400780a10006023c0028975000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20408 : (runProg 6 (evenMask 217) (s20408,get4 s20408 0) p20408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h68 h82 h84 h86 h88 h90 h106 h108 h110
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4917,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z6071,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7111 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3464⟩,⟨⟨Z247,Z5117,Z247,Z247⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6262 u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7276 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3730⟩,⟨⟨Z565,(R Z5501 u87 87),Z565,Z565⟩,⟨(R u38 Z1931 38),Z6572,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u90 Z3004 90),(R Z7650 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4100⟩,⟨⟨(R u15 Z760 15),Z5775,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2115 106),(R (R Z6914 u82 82) u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3224 u110 110),(R Z7773 u116 116),(R Z3224 u110 110),(R Z3224 u110 110)⟩,(R Z4747 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4987,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1401,Z6096,Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z7144,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3557⟩,⟨⟨(R Z377 u24 24),Z5155,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1787,Z6310,Z1787,Z1787⟩,⟨(R Z2775 u22 22),(R Z7355 u83 83),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3764⟩,⟨⟨(R u79 Z658 79),Z5613,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1978,(R Z6619 u116 116),Z1978,Z1978⟩,⟨(R u127 Z3062 127),(R Z7676 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4318 u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5826,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2198 44),(R (R Z6978 u92 92) u110 110),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3250 127),(R Z7820 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4808 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5017,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1499,(R Z6156 u110 110),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R Z7223 u82 82) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩,⟨⟨(R u65 Z449 65),(R Z5441 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1818,(R Z6466 u92 92),Z1818,Z1818⟩,⟨(R Z2884 u24 24),(R Z7577 u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3842⟩,⟨⟨Z702,Z5671,Z702,Z702⟩,⟨Z2030,(R Z6662 u116 116),Z2030,Z2030⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z7702 u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,(R Z4540 u96 96)⟩,⟨⟨(R u86 Z1058 86),Z5862,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2262 44),Z6999,(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u63 Z3268 63),(R (R Z4857 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z5052,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z6220 u82 82) u110 110),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7247 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3651⟩,⟨⟨(R u106 Z500 106),(R (R Z5463 u87 87) u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1897,Z6539,Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z7631 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3884⟩,⟨⟨(R u15 Z741 15),(R Z5738 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,(R Z6706 u116 116),Z2050,Z2050⟩,⟨Z3184,Z7732,Z3184,Z3184⟩,Z4708⟩,⟨⟨(R Z1256 u26 26),(R Z6038 u83 83),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2347,(R Z7035 u116 116),Z2347,Z2347⟩,Z3325,(R (R Z4891 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4953 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1341,Z6076,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7117 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3491⟩,⟨⟨(R u86 Z281 86),(R Z5135 u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6270 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7290 u82 82) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3739⟩,⟨⟨(R u68 Z593 68),(R Z5505 u87 87),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u38 Z1935 38),(R Z6588 u110 110),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u90 Z3009 90),(R Z7658 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4120⟩,⟨⟨(R u15 Z764 15),Z5779,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2171 106),(R Z6922 u83 83),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3228 u110 110),(R Z7783 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩,(R (R Z4753 u72 72) u87 87)⟩⟩,⟨⟨⟨Z35,Z4997,Z35,Z35⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z6103 u82 82),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2524 49),(R Z7155 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R u1 Z408 1),Z5170,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1796,(R Z6338 u116 116),Z1796,Z1796⟩,⟨(R u63 Z2814 63),(R Z7369 u83 83),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩,⟨⟨Z676,Z5648,Z676,Z676⟩,⟨Z2004,Z6624,Z2004,Z2004⟩,⟨(R u44 Z3074 44),(R (R Z7685 u92 92) u116 116),(R u44 Z3074 44),(R u44 Z3074 44)⟩,(R Z4350 u87 87)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5830,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2238 u108 108),Z6982,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7829 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4812 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5030,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1510,Z6166,Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3619⟩,⟨⟨Z459,(R Z5448 u87 87),Z459,Z459⟩,⟨Z1824,(R (R Z6482 u92 92) u116 116),Z1824,Z1824⟩,⟨(R u49 Z2917 49),(R Z7601 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3849⟩,⟨⟨Z718,(R Z5706 u120 120),Z718,Z718⟩,⟨(R u38 Z2034 38),(R (R Z6689 u110 110) u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3128 63),Z7710,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4550 u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z5869 u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2295,(R Z7012 u110 110),Z2295,Z2295⟩,(R u63 Z3272 63),(R Z4863 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5090 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6227 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z7253 u82 82) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3677⟩,⟨⟨Z512,(R Z5471 u87 87),Z512,Z512⟩,⟨Z1917,Z6547,Z1917,Z1917⟩,⟨(R Z2987 u26 26),(R Z7635 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u79 Z745 79),(R (R Z5747 u96 96) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z6884 u82 82),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3195,(R Z7744 u110 110),Z3195,Z3195⟩,(R Z4724 u120 120)⟩,⟨⟨(R u90 Z1262 90),Z6050,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u38 Z2356 38),(R Z7046 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3397,(R (R Z4895 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4961 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1364,(R Z6086 u110 110),Z1364,Z1364⟩,⟨(R u44 Z2467 44),Z7121,(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3498⟩,⟨⟨(R u15 Z308 15),(R Z5144 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1736 u42 42),(R (R Z6282 u83 83) u116 116),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2739 113),(R Z7331 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3747⟩,⟨⟨(R u15 Z622 15),(R Z5587 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1939 38),Z6596,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z3025 63),(R Z7665 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4150⟩,⟨⟨(R u15 Z768 15),(R Z5783 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6964,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3235 63),Z7796,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5004 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1452,Z6130,Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z7169 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3585⟩,⟨⟨(R u1 Z424 1),Z5188,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1800,Z6415,Z1800,Z1800⟩,⟨(R u127 Z2849 127),(R (R Z7396 u83 83) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3800⟩,⟨⟨Z688,(R Z5653 u96 96),Z688,Z688⟩,⟨Z2015,(R Z6639 u110 110),Z2015,Z2015⟩,⟨Z3086,Z7690,Z3086,Z3086⟩,(R Z4428 u96 96)⟩,⟨⟨Z934,(R Z5835 u120 120),Z934,Z934⟩,⟨(R u44 Z2248 44),(R Z6988 u110 110),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3259 127),(R Z7840 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5042,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6195 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2547 49),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3637⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5453 u87 87),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u44 Z1835 44),Z6503,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2940 113),Z7612,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨(R Z722 u110 110),(R (R Z5714 u96 96) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u38 Z2041 38),(R Z6694 u110 110),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3153 127),Z7716,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4634⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z5890 u83 83),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2318,(R Z7018 u110 110),Z2318,Z2318⟩,(R u127 Z3293 127),(R Z4867 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5096 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6246 u83 83) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2664,(R (R Z7262 u82 82) u116 116),Z2664,Z2664⟩,Z3699⟩,⟨⟨(R u79 Z543 79),(R Z5486 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1922 u102 102),(R Z6558 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7641 u92 92),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z749 79),(R (R Z5751 u96 96) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z6898 u116 116),Z2083,Z2083⟩,⟨Z3199,(R Z7751 u116 116),Z3199,Z3199⟩,(R (R Z4736 u72 72) u87 87)⟩,⟨⟨(R u90 Z1268 90),Z6059,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u38 Z2363 38),(R Z7067 u83 83),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3418,(R (R Z4902 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4965 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z6091 u116 116),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7129,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3540⟩,⟨⟨(R u79 Z344 79),Z5151,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1761 u102 102),(R Z6288 u83 83),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2750,(R (R (R Z7340 u83 83) u92 92) u116 116),Z2750,Z2750⟩,Z3759⟩,⟨⟨(R u79 Z647 79),(R Z5604 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1943 38),Z6608,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3051 127),(R (R Z7670 u92 92) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4178 u120 120)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5787 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2189,(R Z6973 u92 92),Z2189,Z2189⟩,⟨(R u63 Z3244 63),(R (R Z7812 u110 110) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R (R Z4801 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5009 u96 96) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1494,Z6143,Z1494,Z1494⟩,⟨(R u113 Z2533 113),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3601⟩,⟨⟨(R u65 Z440 65),Z5192,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1813,Z6446,Z1813,Z1813⟩,⟨Z2880,(R (R Z7483 u110 110) u116 116),Z2880,Z2880⟩,Z3829⟩,⟨⟨Z694,(R (R Z5660 u96 96) u120 120),Z694,Z694⟩,⟨Z2025,Z6647,Z2025,Z2025⟩,⟨Z3093,Z7695,Z3093,Z3093⟩,(R Z4516 u96 96)⟩,⟨⟨(R Z1044 u22 22),(R Z5857 u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2252 44),Z6993,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3264,(R (R Z7850 u110 110) u116 116),Z3264,Z3264⟩,(R (R Z4851 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z5046,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u90 Z1533 90),(R Z6207 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2551 49),(R Z7240 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3644⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z5459 u87 87) u96 96),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u68 Z1857 68),(R Z6522 u116 116),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2952 113),(R Z7619 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3878⟩,⟨⟨(R u15 Z730 15),(R Z5727 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z2045 38),(R Z6700 u110 110),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3164 127),(R Z7728 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4688⟩,⟨⟨Z1142,Z6031,Z1142,Z1142⟩,⟨(R Z2342 u110 110),(R Z7024 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3318,(R (R Z4880 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5100 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1629,(R Z6255 u83 83),Z1629,Z1629⟩,⟨(R Z2671 u20 20),(R Z7270 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3706⟩,⟨⟨(R u79 Z551 79),(R Z5497 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u38 Z1927 38),Z6564,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u106 Z2997 106),(R Z7645 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4062 u87 87)⟩,⟨⟨(R u79 Z753 79),Z5764,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2108 u42 42),(R Z6907 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3203,(R Z7764 u110 110),Z3203,Z3203⟩,(R Z4741 u72 72)⟩,⟨⟨(R u90 Z1321 90),Z6066,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2401,(R Z7107 u92 92),Z2401,Z2401⟩,Z3456,Z4909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4918 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6072,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7114 u92 92) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3465⟩,⟨⟨(R u38 Z260 38),Z5125,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6264 u83 83),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2713 49),(R Z7277 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3732⟩,⟨⟨(R u44 Z569 44),(R Z5502 u87 87),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u38 Z1932 38),Z6575,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u106 Z3005 106),(R Z7651 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4108⟩,⟨⟨(R u15 Z761 15),(R Z5776 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z2116 106),(R Z6915 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3225,(R Z7779 u116 116),Z3225,Z3225⟩,(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4988 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1404,Z6098,Z1404,Z1404⟩,⟨(R u49 Z2514 49),(R Z7149 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3559⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z5156,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1788,Z6311,Z1788,Z1788⟩,⟨(R u86 Z2788 86),(R (R Z7358 u83 83) u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3765⟩,⟨⟨(R u79 Z659 79),(R Z5614 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1989,(R Z6620 u116 116),Z1989,Z1989⟩,⟨(R u127 Z3063 127),(R (R (R Z7682 u92 92) u110 110) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4322 u87 87)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5827,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2235,(R (R Z6979 u92 92) u116 116),Z2235,Z2235⟩,⟨(R u127 Z3251 127),Z7822,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4809 u72 72) u87 87)⟩⟩,⟨⟨⟨Z88,(R Z5018 u120 120),Z88,Z88⟩,⟨Z1500,(R Z6159 u116 116),Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R Z7226 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3616⟩,⟨⟨(R u65 Z450 65),(R (R Z5443 u87 87) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u44 Z1820 44),(R Z6467 u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2885 u24 24),Z7590,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3843⟩,⟨⟨Z705,Z5683,Z705,Z705⟩,⟨(R u38 Z2031 38),(R Z6663 u116 116),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),Z7703,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u86 Z1059 86),(R Z5863 u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z7005 u110 110),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,(R u63 Z3269 63),(R (R Z4858 u72 72) u96 96)⟩⟩,⟨⟨⟨Z194,Z5053,Z194,Z194⟩,⟨(R u90 Z1545 90),(R (R Z6222 u82 82) u116 116),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2594,(R Z7248 u82 82),Z2594,Z2594⟩,Z3661⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z5468 u87 87),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1911,Z6540,Z1911,Z1911⟩,⟨Z2961,Z7632,Z2961,Z2961⟩,Z3885⟩,⟨⟨(R u79 Z742 79),(R Z5739 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2061,(R Z6707 u116 116),Z2061,Z2061⟩,⟨Z3188,Z7734,Z3188,Z3188⟩,(R Z4710 u120 120)⟩,⟨⟨(R Z1257 u26 26),(R Z6040 u83 83),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u38 Z2350 38),Z7036,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3378,(R Z4892 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4954 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1343,Z6078,Z1343,Z1343⟩,⟨Z2454,Z7118,Z2454,Z2454⟩,Z3493⟩,⟨⟨(R u86 Z290 86),Z5136,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6272 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z7291 u82 82) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3742⟩,⟨⟨(R u68 Z602 68),(R (R Z5506 u87 87) u120 120),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u38 Z1936 38),(R Z6590 u116 116),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7660 u92 92),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,(R Z4130 u87 87)⟩,⟨⟨(R u15 Z765 15),(R Z5780 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2172 106),(R Z6925 u83 83),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3229 u110 110),Z7785,(R Z3229 u110 110),(R Z3229 u110 110)⟩,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5000,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z6106 u83 83),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2525 113),Z7157,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3578⟩,⟨⟨(R u1 Z411 1),Z5178,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1797,Z6344,Z1797,Z1797⟩,⟨(R u63 Z2815 63),(R (R Z7380 u83 83) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩,⟨⟨Z677,(R Z5650 u120 120),Z677,Z677⟩,⟨Z2006,Z6627,Z2006,Z2006⟩,⟨Z3080,(R Z7687 u92 92),Z3080,Z3080⟩,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5831,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2240 u108 108),Z6983,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7830 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5031,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1516,(R (R Z6170 u82 82) u83 83),Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R (R Z7231 u82 82) u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5450 u87 87),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u44 Z1826 44),(R Z6490 u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2920 49),Z7604,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩,⟨⟨(R Z719 u110 110),Z5707,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2038,(R (R Z6690 u110 110) u116 116),Z2038,Z2038⟩,⟨(R u63 Z3140 63),Z7712,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4552 u96 96)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5870 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2300,(R Z7013 u116 116),Z2300,Z2300⟩,(R u63 Z3273 63),(R Z4864 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5091 u87 87) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3680⟩,⟨⟨(R u15 Z518 15),(R Z5472 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1918 u102 102),(R Z6554 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7636 u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z746 79),(R Z5748 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z6889 u92 92),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3196,(R Z7745 u116 116),Z3196,Z3196⟩,(R Z4726 u120 120)⟩,⟨⟨(R u90 Z1264 90),Z6051,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2357 38),(R Z7051 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3399,(R (R Z4898 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4962 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1366,(R Z6087 u110 110),Z1366,Z1366⟩,⟨Z2478,(R Z7124 u110 110),Z2478,Z2478⟩,Z3517⟩,⟨⟨(R u15 Z309 15),(R (R Z5145 u96 96) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u106 Z1752 106),(R (R Z6283 u83 83) u116 116),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),(R (R Z7333 u83 83) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3749⟩,⟨⟨(R u15 Z634 15),Z5588,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1940 38),Z6599,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z3045 127),(R Z7666 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4168⟩,⟨⟨(R u79 Z785 79),Z5784,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6970,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3238 63),(R Z7799 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5006 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1470,Z6131,Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R Z7170 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3589⟩,⟨⟨(R u1 Z426 1),Z5189,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1808,(R Z6436 u110 110),Z1808,Z1808⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7397 u83 83),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3813⟩,⟨⟨Z689,(R Z5655 u96 96),Z689,Z689⟩,⟨Z2016,(R Z6640 u110 110),Z2016,Z2016⟩,⟨(R u44 Z3087 44),Z7691,(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4464⟩,⟨⟨(R Z940 u20 20),(R Z5854 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z2249 44),(R Z6989 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3260 127),(R Z7841 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5043,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6199 u82 82),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2548 49),(R (R Z7236 u82 82) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3639⟩,⟨⟨Z486,(R (R Z5454 u87 87) u96 96),Z486,Z486⟩,⟨Z1845,Z6507,Z1845,Z1845⟩,⟨(R u113 Z2943 113),(R Z7614 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨(R Z723 u110 110),(R Z5715 u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u38 Z2042 38),(R Z6695 u110 110),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3154 127),Z7717,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4636⟩,⟨⟨(R u86 Z1122 86),Z5915,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2319,(R Z7019 u116 116),Z2319,Z2319⟩,(R u127 Z3296 127),(R Z4877 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5097 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6248 u83 83) u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,(R Z7265 u82 82),Z2668,Z2668⟩,Z3701⟩,⟨⟨(R u79 Z544 79),(R Z5487 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1923,(R Z6559 u116 116),Z1923,Z1923⟩,⟨Z2992,(R Z7642 u92 92),Z2992,Z2992⟩,(R Z4044 u72 72)⟩,⟨⟨(R u79 Z750 79),(R Z5752 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2104 u42 42),Z6900,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3200,Z7752,Z3200,Z3200⟩,(R Z4738 u72 72)⟩,⟨⟨(R u90 Z1271 90),Z6062,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2364,Z7072,Z2364,Z2364⟩,Z3420,(R Z4903 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4979,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1390 u92 92),(R Z6092 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2505 u108 108),Z7130,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3542⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5152,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1765,(R Z6290 u83 83),Z1765,Z1765⟩,⟨Z2753,(R (R Z7341 u83 83) u92 92),Z2753,Z2753⟩,Z3761⟩,⟨⟨(R u79 Z648 79),(R (R Z5605 u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1944 38),(R Z6615 u110 110),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3056 127),(R Z7671 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4184⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5788,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z2191 44),(R Z6974 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3247 63),(R Z7813 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5010 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1495,Z6146,Z1495,Z1495⟩,⟨(R u113 Z2534 113),(R (R Z7177 u82 82) u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3602⟩,⟨⟨(R u65 Z441 65),(R (R Z5432 u87 87) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1814,(R Z6454 u92 92),Z1814,Z1814⟩,⟨(R Z2881 u24 24),Z7488,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3830⟩,⟨⟨Z695,(R Z5661 u96 96),Z695,Z695⟩,⟨Z2027,Z6648,Z2027,Z2027⟩,⟨(R (R Z3118 u108 108) u116 116),Z7697,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4524 u96 96)⟩,⟨⟨(R Z1046 u22 22),Z5858,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2259 44),Z6994,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3265 63),(R Z7851 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4853 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z5049,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u86 Z1534 86),(R Z6211 u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2572 113),(R Z7241 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3645⟩,⟨⟨Z496,(R (R Z5460 u87 87) u96 96),Z496,Z496⟩,⟨(R (R Z1865 u108 108) u116 116),Z6531,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2953 113),Z7622,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3879⟩,⟨⟨(R u15 Z732 15),(R Z5728 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z2046 38),(R Z6702 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3165 127),(R Z7729 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4692⟩,⟨⟨(R Z1153 u24 24),Z6032,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2343 u110 110),(R (R Z7031 u110 110) u116 116),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3319,(R Z4881 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5101 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1630 u24 24),(R Z6256 u83 83),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2673 u20 20),(R Z7272 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3725⟩,⟨⟨(R u79 Z555 79),(R Z5498 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z1928 38),Z6566,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u90 Z2998 90),(R Z7646 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4072⟩,⟨⟨(R u79 Z754 79),(R Z5765 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2110 106),(R Z6909 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3208,(R Z7766 u116 116),Z3208,Z3208⟩,(R Z4743 u72 72)⟩,⟨⟨(R u90 Z1324 90),Z6067,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7108 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3458,(R Z4910 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4919,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6074,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7115 u92 92) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3488⟩,⟨⟨(R u38 Z262 38),Z5128,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6266 u83 83),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2718 49),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3733⟩,⟨⟨(R u44 Z581 44),(R (R Z5503 u87 87) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u38 Z1933 38),Z6579,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u90 Z3006 90),(R (R Z7656 u92 92) u110 110),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u15 Z762 15),Z5777,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,(R (R Z6920 u83 83) u92 92),Z2135,Z2135⟩,⟨(R Z3226 u110 110),Z7780,(R Z3226 u110 110),(R Z3226 u110 110)⟩,(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4990,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1413,Z6099,Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z7151,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3561⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z5166,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1789,(R Z6335 u110 110),Z1789,Z1789⟩,⟨(R u86 Z2797 86),(R (R Z7359 u83 83) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3767⟩,⟨⟨(R u79 Z660 79),Z5615,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1990,Z6622,Z1990,Z1990⟩,⟨Z3068,(R (R Z7683 u92 92) u110 110),Z3068,Z3068⟩,(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5828,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2236 u108 108),(R Z6980 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3252 127),(R (R Z7827 u110 110) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5019,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1503,Z6162,Z1503,Z1503⟩,⟨Z2541,(R (R Z7227 u82 82) u92 92),Z2541,Z2541⟩,Z3617⟩,⟨⟨(R u65 Z452 65),(R Z5444 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1821,(R (R Z6477 u92 92) u110 110),Z1821,Z1821⟩,⟨Z2912,(R Z7593 u110 110),Z2912,Z2912⟩,Z3847⟩,⟨⟨Z708,Z5686,Z708,Z708⟩,⟨(R u38 Z2032 38),Z6668,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z7705,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R Z1075 u87 87),Z5864,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z7006 u116 116),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,(R u63 Z3270 63),(R Z4860 u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5054 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1546 86),(R (R Z6223 u82 82) u116 116),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2597 49),(R Z7249 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3665⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z5469 u87 87),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1912,Z6543,Z1912,Z1912⟩,⟨Z2965,(R Z7633 u92 92),Z2965,Z2965⟩,Z3886⟩,⟨⟨(R u79 Z743 79),(R Z5741 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6711,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3190,(R Z7738 u116 116),Z3190,Z3190⟩,Z4716⟩,⟨⟨(R Z1259 u26 26),Z6042,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,(R Z7043 u82 82),Z2351,Z2351⟩,Z3392,(R Z4893 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4955 u87 87) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1349,Z6079,Z1349,Z1349⟩,⟨(R u44 Z2465 44),Z7119,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3495⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5138 u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6278 u83 83) u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7292 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3745⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5507 u87 87) u120 120),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u38 Z1937 38),(R Z6591 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7663 u92 92) u110 110),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u15 Z766 15),Z5781,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2182 106),(R Z6930 u83 83),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3232 63),(R Z7792 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5001,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z6123 u92 92),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),(R (R Z7167 u110 110) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3579⟩,⟨⟨(R u1 Z414 1),Z5179,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1798,Z6410,Z1798,Z1798⟩,⟨(R u63 Z2826 63),(R Z7381 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3797⟩,⟨⟨Z682,(R Z5651 u120 120),Z682,Z682⟩,⟨Z2007,Z6628,Z2007,Z2007⟩,⟨(R u44 Z3083 44),Z7688,(R u44 Z3083 44),(R u44 Z3083 44)⟩,(R Z4362 u87 87)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5832 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2241,Z6985,Z2241,Z2241⟩,⟨(R u127 Z3257 127),(R Z7831 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4828 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5032,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z6172 u82 82) u83 83),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),(R (R Z7232 u82 82) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3632⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z5451 u87 87) u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u44 Z1829 44),Z6494,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2921 49),(R Z7608 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩,⟨⟨(R Z720 u110 110),(R Z5709 u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2039,(R (R Z6691 u110 110) u116 116),Z2039,Z2039⟩,⟨(R u127 Z3151 127),(R Z7714 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4574⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z5871,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2303,Z7014,Z2303,Z2303⟩,(R u63 Z3274 63),(R (R Z4865 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5092 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6242 u83 83),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7255 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3686⟩,⟨⟨(R u15 Z519 15),(R Z5483 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1919 u102 102),(R Z6555 u110 110),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7639 u92 92) u110 110),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u79 Z747 79),(R Z5749 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6890,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3197,Z7746,Z3197,Z3197⟩,Z4732⟩,⟨⟨(R u90 Z1265 90),(R Z6054 u92 92),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2358,(R Z7052 u82 82),Z2358,Z2358⟩,Z3412,(R Z4899 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4963 u87 87) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1383,(R Z6088 u110 110),Z1383,Z1383⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7125 u116 116),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3521⟩,⟨⟨(R u15 Z320 15),(R Z5146 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u106 Z1753 106),(R Z6286 u83 83),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2744 113),(R (R Z7336 u83 83) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩,⟨⟨(R u79 Z645 79),Z5596,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1941 38),Z6603,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3049 127),(R Z7667 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4172⟩,⟨⟨(R u79 Z788 79),Z5785,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6971 u92 92),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3239 63),(R Z7800 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5007 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1478,Z6135,Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z7171 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591⟩,⟨⟨(R u65 Z434 65),(R Z5190 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1809,(R Z6438 u116 116),Z1809,Z1809⟩,⟨Z2860,(R Z7424 u92 92),Z2860,Z2860⟩,Z3823⟩,⟨⟨Z690,(R Z5658 u96 96),Z690,Z690⟩,⟨Z2019,(R Z6642 u116 116),Z2019,Z2019⟩,⟨Z3089,(R Z7693 u110 110),Z3089,Z3089⟩,(R Z4472 u96 96)⟩,⟨⟨(R Z941 u20 20),Z5855,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z2250 44),Z6990,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3261 127),Z7842,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5044 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6203 u82 82),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2549 49),(R (R Z7237 u82 82) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3641⟩,⟨⟨(R u106 Z489 106),(R (R Z5456 u87 87) u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u68 Z1848 68),(R Z6519 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2946 113),(R Z7615 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩,⟨⟨(R u15 Z726 15),(R Z5716 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z2043 38),(R Z6696 u110 110),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3162 127),(R Z7719 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4678⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z5938 u110 110),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2338,Z7020,Z2338,Z2338⟩,(R (R Z3316 u96 96) u120 120),(R Z4878 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5098 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1618,(R Z6250 u83 83),Z1618,Z1618⟩,⟨(R Z2669 u20 20),(R (R Z7268 u82 82) u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3703⟩,⟨⟨(R u79 Z545 79),(R Z5495 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u38 Z1925 38),Z6562,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u106 Z2994 106),(R Z7643 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u79 Z751 79),Z5762,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2105 u42 42),(R (R Z6905 u82 82) u92 92),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3201,Z7753,Z3201,Z3201⟩,(R Z4739 u72 72)⟩,⟨⟨Z1287,Z6063,Z1287,Z1287⟩,⟨(R u38 Z2368 38),(R Z7103 u110 110),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3434,(R Z4906 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4980 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1392 u83 83) u92 92),Z6094,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2509 49),(R Z7134 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3543⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z5153,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1783,(R Z6291 u83 83),Z1783,Z1783⟩,⟨Z2755,(R Z7353 u83 83),Z2755,Z2755⟩,Z3762⟩,⟨⟨(R u79 Z656 79),(R Z5606 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1945 38),(R Z6616 u110 110),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z3057 127),(R Z7672 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4186⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5824,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2193 44),(R Z6975 u92 92),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3248 127),(R Z7816 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4803 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5011 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1496,Z6147,Z1496,Z1496⟩,⟨(R u113 Z2535 113),(R (R Z7181 u82 82) u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨(R u65 Z446 65),(R Z5433 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1815,(R Z6455 u92 92),Z1815,Z1815⟩,⟨(R Z2882 u24 24),(R Z7568 u92 92),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3831⟩,⟨⟨Z696,(R Z5669 u120 120),Z696,Z696⟩,⟨Z2028,Z6651,Z2028,Z2028⟩,⟨(R (R Z3119 u92 92) u116 116),Z7698,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z4532 u96 96)⟩,⟨⟨(R Z1048 u22 22),Z5859,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2260 44),(R Z6997 u110 110),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3266 63),(R Z7852 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4855 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z5050,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u86 Z1535 86),(R (R Z6218 u82 82) u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2573 113),(R (R Z7244 u82 82) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3647⟩,⟨⟨(R u90 Z497 90),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1871,Z6535,Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R (R Z7627 u110 110) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩,⟨⟨(R u15 Z734 15),(R (R Z5729 u96 96) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2048,(R Z6703 u116 116),Z2048,Z2048⟩,⟨(R u127 Z3166 127),(R Z7730 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4694⟩,⟨⟨(R Z1154 u24 24),(R Z6034 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2344 u110 110),(R Z7032 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3320,(R Z4889 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5115,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1631 u24 24),(R Z6258 u83 83),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,(R (R Z7274 u82 82) u110 110),Z2700,Z2700⟩,Z3726⟩,⟨⟨(R u79 Z556 79),(R Z5499 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1929 38),Z6567,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7648 u92 92) u110 110),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,(R Z4080 u96 96)⟩,⟨⟨(R u79 Z757 79),Z5766,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2112 106),(R Z6910 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3214,(R Z7767 u116 116),Z3214,Z3214⟩,(R Z4745 u72 72)⟩,⟨⟨(R u90 Z1333 90),Z6068,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7109 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3462,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4920,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6075,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7116 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3489⟩,⟨⟨(R Z268 u22 22),Z5134,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6268 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7288 u82 82) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩,⟨⟨(R Z586 u4 4),(R Z5504 u87 87),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u38 Z1934 38),(R Z6587 u110 110),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R (R Z7657 u92 92) u116 116),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z4116⟩,⟨⟨(R u15 Z763 15),Z5778,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2170 106),(R Z6921 u83 83),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3227 u110 110),Z7781,(R Z3227 u110 110),(R Z3227 u110 110)⟩,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4991 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6100,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),(R Z7154 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3572⟩,⟨⟨Z406,Z5167,Z406,Z406⟩,⟨Z1791,(R Z6336 u110 110),Z1791,Z1791⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7360 u83 83),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3774⟩,⟨⟨Z671,Z5616,Z671,Z671⟩,⟨Z2001,Z6623,Z2001,Z2001⟩,⟨Z3071,(R (R Z7684 u92 92) u110 110),Z3071,Z3071⟩,(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5829 u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2237 u108 108),(R Z6981 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7828 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4811 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5020,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1504,Z6164,Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3618⟩,⟨⟨Z455,(R Z5446 u87 87),Z455,Z455⟩,⟨(R u44 Z1823 44),(R (R Z6478 u92 92) u110 110),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2914 49),Z7596,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3848⟩,⟨⟨Z711,Z5704,Z711,Z711⟩,⟨(R u38 Z2033 38),Z6670,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3127 63),(R Z7709 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4548 u96 96)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z5868,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u44 (R Z2268 u42 42) 44),Z7009,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,(R u63 Z3271 63),(R Z4862 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5056,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1553,(R Z6226 u82 82),Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R Z7250 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3672⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R Z5470 u87 87) u120 120),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1913,Z6546,Z1913,Z1913⟩,⟨(R Z2986 u42 42),(R Z7634 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u79 Z744 79),(R Z5746 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6712,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3194,Z7741,Z3194,Z3194⟩,Z4720⟩,⟨⟨(R Z1260 u26 26),Z6043,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,(R Z7045 u82 82),Z2352,Z2352⟩,Z3395,(R Z4894 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4960 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1350,Z6080,Z1350,Z1350⟩,⟨(R u44 Z2466 44),Z7120,(R u44 Z2466 44),(R u44 Z2466 44)⟩,Z3496⟩,⟨⟨Z300,(R Z5140 u96 96),Z300,Z300⟩,⟨Z1712,(R (R Z6280 u83 83) u110 110),Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R Z7325 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3746⟩,⟨⟨(R u15 Z621 15),(R Z5508 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1938 38),Z6595,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z3018,(R (R Z7664 u92 92) u116 116),Z3018,Z3018⟩,(R Z4148 u96 96)⟩,⟨⟨(R u15 Z767 15),Z5782,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6959 u92 92),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3234 63),(R Z7795 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5002 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z7168 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3582⟩,⟨⟨(R u1 Z415 1),Z5181,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1799,Z6411,Z1799,Z1799⟩,⟨(R u127 Z2846 127),(R Z7382 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩,⟨⟨Z685,Z5652,Z685,Z685⟩,⟨Z2010,Z6631,Z2010,Z2010⟩,⟨(R u44 Z3085 44),Z7689,(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R Z4366 u87 87)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5833,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u44 Z2247 44),Z6986,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3258 127),Z7832,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5033 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6194 u82 82),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2546 49),(R (R (R Z7234 u82 82) u92 92) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3633⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5452 u87 87),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u44 Z1832 44),Z6495,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2932 49),Z7611,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3864⟩,⟨⟨(R Z721 u110 110),(R Z5713 u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2040,(R (R Z6692 u110 110) u116 116),Z2040,Z2040⟩,⟨(R u127 Z3152 127),(R Z7715 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4626⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z5872 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2304,Z7016,Z2304,Z2304⟩,(R u127 Z3291 127),(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5094 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6244 u83 83),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7258 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3697⟩,⟨⟨(R u79 Z539 79),(R Z5484 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1920 u102 102),(R Z6556 u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7640 u92 92) u116 116),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u79 Z748 79),(R (R Z5750 u96 96) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6894,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3198,(R Z7750 u110 110),Z3198,Z3198⟩,(R Z4733 u72 72)⟩,⟨⟨(R u90 Z1267 90),Z6058,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u38 Z2362 38),(R Z7058 u83 83),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3417,(R (R Z4901 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4964 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z6090 u116 116),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7126,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3536⟩,⟨⟨(R u79 Z341 79),Z5149,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u106 Z1758 106),(R Z6287 u83 83),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2745 113),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3758⟩,⟨⟨(R u79 Z646 79),(R Z5598 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1942 38),Z6604,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3050 127),(R (R Z7669 u92 92) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4176⟩,⟨⟨(R u79 Z791 79),(R Z5786 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6972 u92 92),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3242 63),Z7801,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5008 u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1479,Z6140,Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z7172,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3598⟩,⟨⟨(R u65 Z437 65),(R Z5191 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1812,Z6444,Z1812,Z1812⟩,⟨Z2871,Z7446,Z2871,Z2871⟩,Z3826⟩,⟨⟨Z691,(R Z5659 u96 96),Z691,Z691⟩,⟨Z2024,(R Z6643 u116 116),Z2024,Z2024⟩,⟨(R u44 Z3091 44),(R Z7694 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4502 u120 120)⟩,⟨⟨Z1023,Z5856,Z1023,Z1023⟩,⟨(R u44 Z2251 44),Z6991,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3263 127),(R (R Z7849 u110 110) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4849 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z5045,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u90 Z1532 90),(R Z6206 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2550 49),(R Z7238 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3642⟩,⟨⟨(R u106 Z492 106),(R (R Z5458 u87 87) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u68 Z1851 68),(R Z6520 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2947 113),Z7617,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩,⟨⟨(R u15 Z728 15),(R Z5726 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z2044 38),(R Z6699 u110 110),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3163 127),(R (R Z7727 u110 110) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4682 u120 120)⟩,⟨⟨Z1141,Z6030,Z1141,Z1141⟩,⟨Z2339,Z7021,Z2339,Z2339⟩,Z3317,(R Z4879 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5099 u87 87) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1619,(R Z6254 u83 83),Z1619,Z1619⟩,⟨(R Z2670 u20 20),(R (R Z7269 u82 82) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3704⟩,⟨⟨(R u79 Z550 79),(R (R Z5496 u87 87) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u38 Z1926 38),Z6563,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u90 Z2995 90),(R Z7644 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4052⟩,⟨⟨(R u79 Z752 79),Z5763,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2107 u42 42),(R Z6906 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3202,(R (R Z7763 u110 110) u116 116),Z3202,Z3202⟩,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R u90 Z1320 90),Z6064,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2371 u42 42),Z7106,(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3452,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4981,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1400,Z6095,Z1400,Z1400⟩,⟨(R u49 Z2510 49),Z7136,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3553⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z5154 u120 120),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1786,(R Z6292 u83 83),Z1786,Z1786⟩,⟨(R u38 Z2767 38),(R Z7354 u83 83),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3763⟩,⟨⟨(R u79 Z657 79),(R Z5607 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,(R Z6618 u116 116),Z1977,Z1977⟩,⟨(R u127 Z3061 127),(R (R Z7674 u92 92) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4188⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5825 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2197 44),(R Z6976 u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3249 127),Z7817,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4807 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5015,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1497,(R Z6155 u110 110),Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R Z7220 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨(R u65 Z447 65),(R (R Z5440 u87 87) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1817,(R Z6459 u92 92),Z1817,Z1817⟩,⟨(R Z2883 u24 24),(R Z7571 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3832⟩,⟨⟨Z697,Z5670,Z697,Z697⟩,⟨Z2029,(R Z6660 u110 110),Z2029,Z2029⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7701 u110 110),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,(R Z4536 u96 96)⟩,⟨⟨(R u86 Z1057 86),(R Z5860 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2261 44),(R Z6998 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3267 63),(R (R (R Z4856 u72 72) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z5051 u120 120),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z6219 u82 82) u110 110),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2575 113),(R Z7246 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3649⟩,⟨⟨(R u106 Z498 106),(R (R Z5462 u87 87) u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u38 Z1873 38),Z6538,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2956 113),(R Z7629 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩,⟨⟨(R u15 Z735 15),(R Z5731 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2049,(R Z6704 u116 116),Z2049,Z2049⟩,⟨Z3177,(R Z7731 u116 116),Z3177,Z3177⟩,Z4696⟩,⟨⟨Z1235,(R Z6035 u82 82),Z1235,Z1235⟩,⟨(R Z2345 u110 110),(R Z7034 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3324,(R Z4890 u72 72)⟩⟩,⟨⟨⟨Z244,(R Z5116 u96 96),Z244,Z244⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6260 u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7275 u82 82) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3729⟩,⟨⟨(R u79 Z557 79),(R (R Z5500 u87 87) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1930 38),Z6571,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u106 Z3003 106),(R (R Z7649 u92 92) u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4098⟩,⟨⟨(R u15 Z759 15),Z5774,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2113 106),(R (R Z6913 u82 82) u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3221,Z7768,Z3221,Z3221⟩,(R Z4746 u72 72)⟩,⟨⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6070,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7110 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3463,Z4915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20408 ok20408)
