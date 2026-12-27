import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s31896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 9002839851673342902292) (lf 57349)) (node (lf 352291) (lf 13826023502) (lf 352291) (lf 352291)) (node (lf 12027664488512300269574) (lf 9150368781461153497132) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564549) (lf 105014367191076) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907719) (lf 3309929) (lf 846766897147379748) (lf 9731907719)) (node (lf 7315234853) (lf 702640709391581200) (lf 7315234853) (lf 7315234853)) (node (lf 102158438002440724053245970) (lf 136351119769646) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194641) (lf 1004406083345154104) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 89620666974236) (lf 891806191956049962) (lf 12013723795)) (node (lf 7852204069) (lf 9298140877041540218896) (lf 7852204069) (lf 7852204069)) (node (lf 47834326425623) (lf 123159932829786) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943320) (lf 1004421478118785104) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111115) (lf 1008913530458210348) (lf 972880880585080892) (lf 14698111115)) (node (lf 68723570860077) (lf 1008900880973791272) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218709) (lf 1004418174752014344) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105473) (lf 7674611221371986198536) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204359) (lf 3547567) (lf 7969939277134040809492) (lf 1204359)) (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 105564659515436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 1004421475300212774) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187979) (lf 3506553) (lf 7969939285930133831716) (lf 1187979)) (node (lf 1071961176664260750) (lf 6715389541134645952528) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369429) (lf 105565599039546) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 1004417078730031164) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 981874339434151964) (lf 9002857882564526833714) (lf 954848892909928580)) (node (lf 135802102669491) (lf 6715389547731715719196) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769429) (lf 9150593980134220103758) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 1098993770618060882) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861595) (lf 1080971124630487086) (lf 8117513256112264724548) (lf 12684861595)) (node (lf 139100906021021) (lf 1116992771199516712) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 1004400583371014164) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 9002893888271801679880) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122437) (lf 3490127) (lf 7674593222366639472676) (lf 1122437)) (node (lf 2751766537) (lf 963886879429279828) (lf 2751766537) (lf 2751766537)) (node (lf 61028197556295) (lf 8265069181109560524844) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 972882534281707562) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 89619861889040) (lf 801732000116785190) (lf 5301723143)) (node (lf 4362444817) (lf 9297942718657935556624) (lf 4362444817) (lf 4362444817)) (node (lf 64327135043605) (lf 123158187999296) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 1004421477313478724) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416376969) (lf 102265520603176) (lf 7231970454783723536440) (lf 12416376969)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978123) (lf 9298140915524447191126) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 14966161512) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319063) (lf 1116999922186387510) (lf 9002947967751213940810) (lf 1319063)) (node (lf 1564859) (lf 15033172008) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 105013293416468) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 7969732111551181389844) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 801730900605157412) (lf 4765048839)) (node (lf 102815948431499) (lf 1135024766928781398) (lf 102815948431499) (lf 102815948431499)) (node (lf 1513271053890756624) (lf 9150666019036560490540) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194347) (lf 1004411580500721714) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697059465) (lf 10939924496) (lf 9002947947960004640806) (lf 114908697059465)) (node (lf 1089973376418857106) (lf 119856431841296) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704738771093) (lf 117661569302606) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130775) (lf 122608834904134) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878684649324680) (lf 138551552344104) (lf 8117540271112959230008) (lf 972878684649324680)) (node (lf 138001394393243) (lf 9298122869240100470812) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555816989) (lf 860268901815189512) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 7674584199774221926408) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 1080966176089964602) (lf 9003002018643323879512) (lf 6509830173)) (node (lf 680003) (lf 1008926169741606952) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 882810541331480612) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 7305712375291212873748) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3522871) (lf 846758101054357524) (lf 548869)) (node (lf 1400995) (lf 14362632278) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 100067101294636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547813) (lf 1004396186532397094) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033385995) (lf 3244397) (lf 8117450188125295378468) (lf 5033385995)) (node (lf 11611234469) (lf 774698303698042896) (lf 11611234469) (lf 11611234469)) (node (lf 118211795902611) (lf 9150593962542034059310) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175186128) (lf 1004417078461595704) (lf 16175186128) (lf 16175186128))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 9002983978956046925866) (lf 14161436819)) (node (lf 7852236821) (lf 774704900767809564) (lf 7852236821) (lf 7852236821)) (node (lf 135804250415315) (lf 131956428636256) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 122609505992784) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069845) (lf 1116999921515298860) (lf 990895279363031100) (lf 51129237069845)) (node (lf 8389140541) (lf 819750793317302312) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 122604674154504) (lf 16980353237) (lf 16980353237)) (node (lf 8658067521) (lf 7674647250169005228040) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3260741) (lf 972858890352525332) (lf 1335435)) (node (lf 1035927981061849222) (lf 963883580894396494) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663173) (lf 8265006130714777223212) (lf 1663173) (lf 1663173)) (node (lf 66527500754985) (lf 122606687453222) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11611021445) (lf 3375485) (lf 972867686713983012) (lf 11611021445)) (node (lf 4362461229) (lf 7822194185559232315408) (lf 4362461229) (lf 4362461229)) (node (lf 64327135158341) (lf 123157785346106) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 990896933999181884) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237139) (lf 1080971123422527516) (lf 9002920932959310135346) (lf 1237139)) (node (lf 9076653869361651925142) (lf 7822194192156302082076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 9150548947436481200212) (lf 14564384981) (lf 14564384981)) (node (lf 16980598971) (lf 118760074444888) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345237) (lf 878304194132918326) (lf 9002983993249698086980) (lf 14832345237)) (node (lf 139100905906333) (lf 1080966172666970152) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313305) (lf 1004406080929234964) (lf 70925010313305) (lf 70925010313305)) (node (lf 17248821441) (lf 972852293282758664) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1220741) (lf 3277139) (lf 747687705345048612) (lf 1220741)) (node (lf 57727112224777) (lf 1008922877850550356) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300615) (lf 8265096202707324796972) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 105014769811498) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745239183) (lf 119857706909763) (lf 828753597881057318) (lf 11745239183)) (node (lf 7583834153) (lf 102264245534736) (lf 7583834153) (lf 7583834153)) (node (lf 119311307530389) (lf 7822347334334842257472) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641205973) (lf 107764958199876) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416458901) (lf 327715) (lf 846777892263657528) (lf 12416458901)) (node (lf 16711622839) (lf 9298023790048298139676) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 9298239994716249522262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 134155384815724) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269911) (lf 12483584058) (lf 9002983996548232970314) (lf 1269911)) (node (lf 4362575929) (lf 963883575726948392) (lf 4362575929) (lf 4362575929)) (node (lf 843843) (lf 1098983322371915796) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 9002749779680795328532) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 7969822192339821985828) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 1117012567442522202) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573265) (lf 7822239238048180518958) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943791) (lf 1004417078058942514) (lf 16040943791) (lf 16040943791))) (node (node (lf 114909770817673) (lf 954852740864573456) (lf 990883184466690086) (lf 114909770817673)) (node (lf 3825623061) (lf 138548129792016) (lf 3825623061) (lf 3825623061)) (node (lf 134704470204565) (lf 136353267253326) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 936859785985917002) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378259) (lf 878301994438541356) (lf 7969876248729490063420) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 9298167905236374257692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 860278797419986952) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 738665112927502344) (lf 2105535) (lf 2105535))) (node (node (lf 1319069) (lf 1135014320964337722) (lf 134148204101736) (lf 1319069)) (node (lf 1728707) (lf 1080987063388209192) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 909832139095752740) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 801722104780570644) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 882786897804951572) (lf 155659)) (node (lf 88255274378863047984037892) (lf 15033172003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 9297978762848117375020) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1004403883113906214) (lf 7986815079) (lf 7986815079))) (node (node (lf 1400971) (lf 3482023) (lf 891802893421166628) (lf 1400971)) (node (lf 1433647) (lf 9664004112) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 7822284278442500816950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 1004423675531460664) (lf 1990771) (lf 1990771))) (node (node (lf 1946329093) (lf 864780749122306076) (lf 7969822200036403380274) (lf 1946329093)) (node (lf 11363716799950965997588) (lf 10469310492) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8191327264458147414166) (lf 138554572243056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284664) (lf 1098992671106433104) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478164982626875818004) (lf 864786796906020910) (lf 1098981670956924988) (lf 10478164982626875818004)) (node (lf 4094009373) (lf 1008901980485435432) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976811344028) (lf 1099000913752653832) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969249) (lf 828737105206640648) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 990873289130475540) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1008919577168183374) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810641) (lf 113261241024556) (lf 1810641) (lf 1810641)) (node (lf 13282196222757368004648) (lf 1004403883382341674) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1417361) (lf 3506557) (lf 9003001990056021557284) (lf 1417361)) (node (lf 3154452497) (lf 8855211853688846254096) (lf 3154452497) (lf 3154452497)) (node (lf 64327672078421) (lf 9150566947541339553850) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415253) (lf 122608163848252) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159251) (lf 94560953106467) (lf 972875383026942002) (lf 12282159251)) (node (lf 4362543159) (lf 9150359765465805717532) (lf 4362543159) (lf 4362543159)) (node (lf 136904298930389) (lf 9150566961834990714964) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298289549712696230074) (lf 1098997064119550015) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270363) (lf 927848737836482614) (lf 1098986069003403332) (lf 270363)) (node (lf 9298023808194401632412) (lf 981890277923356712) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 106390194929471084095537184) (lf 1004413777510744084) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3252619) (lf 6125057704176870785044) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 7969759141945038684196) (lf 13221666949)) (node (lf 57728185999369) (lf 1135023665269669972) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 8265105209906579554348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429734148749317144620) (lf 1098983323848310826) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892968591) (lf 107212047712272) (lf 846767996390572070) (lf 13892968591)) (node (lf 11216124825265393434640) (lf 105562780467216) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134704470319301) (lf 9298113881832055013440) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 909835989198389318) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14564139157) (lf 117660831105064) (lf 9002893914660080746552) (lf 14564139157)) (node (lf 33539064487979) (lf 131951865233436) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 9298276025712291807322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975676) (lf 7748299118475156291592) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237135) (lf 954865386523361338) (lf 990906274479308880) (lf 1237135)) (node (lf 869299194305118368) (lf 1008922871206674472) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 860280998322323492) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 7969741118750436147220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 9002839860469435924516) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 1080987068958376032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174948497) (lf 7822257252446690033710) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 990896933328093234) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 981874338628845584) (lf 801734199408476202) (lf 5570207763)) (node (lf 7852236851) (lf 8043735258429244735504) (lf 7852236851) (lf 7852236851)) (node (lf 9002984002601856041108) (lf 131955623329876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 1004423676739420234) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 11544059948) (lf 7969903270327254335548) (lf 6107389979)) (node (lf 4362575931) (lf 819749693805658152) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 1004400582565707784) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 6936723444023752441864) (lf 2056383) (lf 2056383))) (node (node (lf 1319057) (lf 954870336271843392) (lf 1319057) (lf 1319057)) (node (lf 1459221259480481796) (lf 1135039055815114792) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876069) (lf 945860936114782244) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 7305739396888977145876) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 9002920916466635718676) (lf 1204357)) (node (lf 1368103) (lf 16107724912) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 8264979109117012951084) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3375481) (lf 9002920925262728740900) (lf 13624369291)) (node (lf 131403384971407) (lf 1080943082922639376) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 882810542942093372) (lf 8255332435) (lf 8255332435))) (node (node (lf 14295408787) (lf 954852741669879836) (lf 7969840214434912895026) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 1080949679992406044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 8043744299713359953998) (lf 1777753) (lf 1777753)) (node (lf 1153058410180837560) (lf 1004423677276291154) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10478164998020239958036) (lf 954870335063883822) (lf 8117477227315245695044) (lf 10478164998020239958036)) (node (lf 106115557187757) (lf 864791188308672552) (lf 106115557187757) (lf 106115557187757)) (node (lf 778327) (lf 1004393986301149204) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 846751503716155400) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 1098959680724369428) (lf 4630585349)) (node (lf 7046766631) (lf 1080977173353726030) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 123156845821996) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 891817740988891178) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3408255) (lf 765703203366191142) (lf 1171471)) (node (lf 7583686673) (lf 95667175669776) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610133) (lf 9150666026733141884986) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121131093) (lf 1004413780731969604) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429905047) (lf 95668450738216) (lf 990889781804892210) (lf 14429905047)) (node (lf 66524816023607) (lf 7084387479601361141788) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117015867454570708) (lf 9298239993616737894484) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329366077) (lf 122610311331932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778267) (lf 981891933365026870) (lf 9002956972751445442630) (lf 778267)) (node (lf 516155) (lf 1135012667535654952) (lf 516155) (lf 516155)) (node (lf 8302034753247350751392) (lf 972882532805312532) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326211) (lf 7231862348601457147924) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 6936777502612443775012) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 1080981569252753494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 9298140892434703007788) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1004406082942500914) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 819744752043212816) (lf 882796793409601574) (lf 5436088337)) (node (lf 133602945163411) (lf 9150449830861283524624) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007239381) (lf 8855446067257749012544) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 1004418178912763974) (lf 2023543) (lf 2023543))) (node (node (lf 14564139145) (lf 131952334995496) (lf 7748569360841078079544) (lf 14564139145)) (node (lf 103916399648939) (lf 8265096193911231774748) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 122606687084582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204125884) (lf 6272631650169745866760) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1826959) (lf 981886984287633466) (lf 9003002015344788996178) (lf 1826959)) (node (lf 1153027620231119008) (lf 981902372551442472) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 860288694903832612) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 7969759133148945661972) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188959098322862084) (lf 3178857) (lf 7674692301558441803812) (lf 1188959098322862084)) (node (lf 7315234859) (lf 1117024662070427760) (lf 7315234859) (lf 7315234859)) (node (lf 50033618231379) (lf 8855301942174068244526) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186217) (lf 105015306715186) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 846770195682263082) (lf 10134659219)) (node (lf 4094107685) (lf 8043744265628499492880) (lf 4094107685) (lf 4094107685)) (node (lf 48934106587207) (lf 123159664394326) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 1099000918181838922) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 963877534184423468) (lf 7969939299124273365052) (lf 14698127515)) (node (lf 4094124077) (lf 927836086473162792) (lf 4094124077) (lf 4094124077)) (node (lf 16980353243) (lf 1004410478170505224) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 8117315064743311228936) (lf 1958111) (lf 1958111))) (node (node (lf 15100813457) (lf 1080969474624847936) (lf 15100813457) (lf 15100813457)) (node (lf 14295801989) (lf 95669054717996) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 990896932388569124) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 7969822183543728963604) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 7969840197942238478356) (lf 90117)) (node (lf 417827) (lf 14228414548) (lf 417827) (lf 417827)) (node (lf 12027736546106338197510) (lf 9297942734051098345516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564517) (lf 122606553235492) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731907717) (lf 3342697) (lf 9002857874867945439268) (lf 9731907717)) (node (lf 7315365933) (lf 6346382602065745772560) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020455122562727954) (lf 8855392014166615818286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584161873) (lf 1004410481391730744) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161207443) (lf 107212853018652) (lf 936842188229836842) (lf 14161207443)) (node (lf 7852204053) (lf 9150593946049359642640) (lf 7852204053) (lf 7852204053)) (node (lf 65426780905495) (lf 131956025983066) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950943288) (lf 990906280049344592) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 1080958479508570156) (lf 972880880853516348) (lf 14698373275)) (node (lf 68723570860061) (lf 1080958476085461032) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 1004421473286946824) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 765686710423339016) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335431) (lf 3178821) (lf 945837292588253204) (lf 1335431)) (node (lf 819750800901554310) (lf 16913031292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027415749) (lf 7600923344060025405484) (lf 14027415749) (lf 14027415749)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959))) (node (node (lf 1286283) (lf 3539321) (lf 8117513238520078680100) (lf 1286283)) (node (lf 1071961176664227982) (lf 6862963493724590800912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 7822284280641524072506) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 1004418178241675324) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 981891931620196380) (lf 7969876243231931924530) (lf 1237015)) (node (lf 101717107859607) (lf 6862963500321660567580) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977364) (lf 9150666037728258162766) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8255332443) (lf 1099000918718709842) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805813397) (lf 1116999921649516590) (lf 945863680867319876) (lf 10805813397)) (node (lf 106115557073053) (lf 12482723880) (lf 106115557073053) (lf 106115557073053)) (node (lf 1827023) (lf 860288693830090772) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 936823496263729160) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 7969741127546529169444) (lf 10000343173)) (node (lf 7046766629) (lf 963886881576763476) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 8855364991469339918380) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 1004421475568648234) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 94568939282476) (lf 9002812839971183280166) (lf 5301985295)) (node (lf 7583834157) (lf 100065222246416) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400632852) (lf 131954281152576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 1004423676336767044) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14563860617) (lf 107214866432040) (lf 7969840217733447778360) (lf 14563860617)) (node (lf 66524816023593) (lf 105563585773596) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398212635) (lf 8855446079352376918102) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 134153237332072) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 1135007172595253302) (lf 8117513259410799607882) (lf 1319055)) (node (lf 1564855) (lf 16107044904) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 122605479460884) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 8117306064141126238228) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 801730900873592868) (lf 9597689991)) (node (lf 129205167038635) (lf 1008926176385433690) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206735) (lf 9298239971626505338924) (lf 15101206735) (lf 15101206735)) (node (lf 16175194343) (lf 909832140035276850) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715081) (lf 13087408144) (lf 9002956955159259398182) (lf 10805715081)) (node (lf 8929061901273685835922) (lf 123154966773776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206597) (lf 119860592590926) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 108864469827654) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878685320429704) (lf 783720904101576748) (lf 972878681561825336) (lf 972878685320429704)) (node (lf 102816351084699) (lf 8265123215508996046876) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 1004384089891045384) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 7969732104954111623176) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 1080971125435793466) (lf 1098997064119713880) (lf 4362346513)) (node (lf 1614019) (lf 1080983764853276712) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1004410480049553444) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 7674647256766074994708) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 9002857866071852417044) (lf 90119)) (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 8264961094718503436332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369543845) (lf 860285396503117862) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3309933) (lf 882795693897973796) (lf 5033517067)) (node (lf 12684992683) (lf 783705503087001616) (lf 12684992683) (lf 12684992683)) (node (lf 133605361361107) (lf 9150666020136072118318) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541456) (lf 1004418177973239864) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 9003001993354556440618) (lf 7748434236364146507923)) (node (lf 7852040213) (lf 819740897712603164) (lf 7852040213) (lf 7852040213)) (node (lf 119311441748119) (lf 136354475212896) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955257345633878072) (lf 114362027966544) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129505521685) (lf 1135001675037114412) (lf 9003002003250161090620) (lf 51129505521685)) (node (lf 35738221912093) (lf 837765192095219752) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832803997) (lf 105012488142856) (lf 14832803997) (lf 14832803997)) (node (lf 8658034801) (lf 801715507442368520) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3293509) (lf 972858890620960788) (lf 1597579)) (node (lf 8486322024707295297670) (lf 963883583041880142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810635) (lf 8855301941074556616748) (lf 1810635) (lf 1810635)) (node (lf 66528037642281) (lf 1098983323579875366) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187973) (lf 3391869) (lf 9002983975657512042532) (lf 1187973)) (node (lf 3154485265) (lf 7895981161854204739600) (lf 3154485265) (lf 3154485265)) (node (lf 46734814781461) (lf 131953878499386) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1004423675799896124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 1116999920441557020) (lf 9002947954557074407474) (lf 1237127)) (node (lf 9076653869361651826838) (lf 8043555121041219354652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930391) (lf 9298122900026426048596) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315739) (lf 122610042863704) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 12215148598) (lf 990899677141106756) (lf 121508719730837)) (node (lf 864795044787617948) (lf 1116994970222805032) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332555800609) (lf 882810540257738772) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 990866691792273416) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3490133) (lf 9002758795676143108132) (lf 1351813)) (node (lf 3825541129) (lf 1080980469741125716) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967751) (lf 8855392013067104190508) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792429613) (lf 122606955855914) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892722831) (lf 734172510832263184) (lf 828753598149492774) (lf 13892722831)) (node (lf 7583637521) (lf 7822257235954015617040) (lf 7583637521) (lf 7583637521)) (node (lf 121510330785989) (lf 8043735284817523802176) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 122608700719172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14563942549) (lf 1335336) (lf 9002857885863061717048) (lf 14563942549)) (node (lf 16711688377) (lf 117658213859356) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439179) (lf 8855446081551400173658) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 6124985639985762959368) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269903) (lf 13087752250) (lf 9003002010946742485066) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1080977167783411752) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 1099000914557960212) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 6789149498030877360148) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 8117396144929766834212) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 1135026963804553306) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 132505178595473) (lf 8855256906177794457646) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911023) (lf 1004418177570586674) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233928) (lf 954870333050617872) (lf 9003001991155533185062) (lf 936836693155233928)) (node (lf 7852204083) (lf 7896134284241535614992) (lf 7852204083) (lf 7852204083)) (node (lf 9003002018649834406084) (lf 117661971955796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 1004417079669555274) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 837764099630121004) (lf 882808888305942588) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 9150666010240467468316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767837) (lf 1004393985495842824) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 9002749773083725561864) (lf 2056439) (lf 2056439))) (node (node (lf 10805813393) (lf 12886237248) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 1117015860944044072) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1004413778584485924) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 9002812830075578630164) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 9002893894868871446548) (lf 286731)) (node (lf 94569074278532) (lf 15033720928) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081278475) (lf 7084387488397454164012) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274567) (lf 1004406082137194534) (lf 7047274567) (lf 7047274567))) (node (node (lf 1663115) (lf 3277173) (lf 9002902910864219226148) (lf 1663115)) (node (lf 3154468903) (lf 927820693310341136) (lf 3154468903) (lf 3154468903)) (node (lf 8929188018558074372242) (lf 9150449851752004452406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 122607895380024) (lf 7852679251) (lf 7852679251))) (node (node (lf 5704491029) (lf 10940022812) (lf 8117396152626348228658) (lf 5704491029)) (node (lf 1499191) (lf 954848888546983964) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 138555109113976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 1099000918584492112) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280084) (lf 11678277678) (lf 7969885260326791331908) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 1080959575597105192) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 860277698713649172) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 828737105475076104) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3260743) (lf 9003001981259928535060) (lf 1089541)) (node (lf 57727112241189) (lf 1008919579315667022) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810629) (lf 116559775957036) (lf 1810629) (lf 1810629)) (node (lf 13282196226605860028456) (lf 1004406082405629994) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1286277) (lf 3539325) (lf 90167202086948) (lf 1286277)) (node (lf 7583686697) (lf 9150359758868735950864) (lf 7583686697) (lf 7583686697)) (node (lf 51133264076821) (lf 9298140900131284402234) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566579) (lf 1099000917242314812) (lf 8389566579) (lf 8389566579))) (node (node (lf 14429642899) (lf 94568939094056) (lf 972875383295377458) (lf 14429642899)) (node (lf 3825655849) (lf 9297933718055750565916) (lf 3825655849) (lf 3825655849)) (node (lf 15101272277) (lf 9298140914424935563348) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 1098997069152944216) (lf 2072701) (lf 2072701))) (node (node (lf 270359) (lf 954863187500105782) (lf 9002947965552190685254) (lf 270359)) (node (lf 1135011022429847708) (lf 1008911876090232872) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471084095471648) (lf 1004417076045676564) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 6567779561946705330196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 765702103586127908) (lf 13221798021)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 8855401020266358947884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314407980) (lf 1099000916034355242) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7600842263877932630150) (lf 774708755769425936) (lf 846767996659007526) (lf 7600842263877932630150)) (node (lf 1466419) (lf 7822284257551779889168) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 8265105220901695832128) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117027414004498644) (lf 1004413780866187334) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12416458889) (lf 119859854393384) (lf 7969885253729721565240) (lf 12416458889)) (node (lf 94905178124558541550665770) (lf 136349911810076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 9150666047623862812768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 666607518621007880) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564823) (lf 954870335869190202) (lf 1098992666073202768) (lf 1564823)) (node (lf 1153027620231151800) (lf 1080980466318344232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1004396186398179364) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 747678908983590932) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 7231970443788607258660) (lf 13356032135)) (node (lf 1417261) (lf 1117015865977405536) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 8855274920576303972398) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946281) (lf 1004423675128807474) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 981891930814890000) (lf 6936804527508742930474) (lf 5570224147)) (node (lf 3422855189) (lf 8265096187314162008080) (lf 3422855189) (lf 3422855189)) (node (lf 9003002017000365523092) (lf 136353669906516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926621122665) (lf 111063493050442) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361555) (lf 13087637548) (lf 909830486070214716) (lf 10537361555)) (node (lf 35738222026797) (lf 837764092583575592) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853205) (lf 1004403881100640264) (lf 14832853205) (lf 14832853205)) (node (lf 2023663) (lf 7231871349203642138632) (lf 2023663) (lf 2023663))) (node (node (lf 1581217) (lf 963875884313002048) (lf 1581217) (lf 1581217)) (node (lf 11953940565910645915652) (lf 6715398563727063498796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 1004418176631062564) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 7453313349478921994260) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 936830093333495828) (lf 1335429)) (node (lf 30239724216359) (lf 16643981347) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698537163) (lf 8855274919476792344620) (lf 14698537163) (lf 14698537163)) (node (lf 16040911047) (lf 1004413778718703654) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3408249) (lf 936838889426518052) (lf 13624500363)) (node (lf 131403384938639) (lf 1116971880478474256) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076883) (lf 131953610063926) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 1004410481660166204) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 954870333855924252) (lf 8117414167024857743410) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 1116978477548240924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 8265105228598277226574) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 122609640210514) (lf 2056315) (lf 2056315))) (node (node (lf 10537361557) (lf 963877534318641198) (lf 9002920942854914785348) (lf 10537361557)) (node (lf 106115557187741) (lf 12214255656) (lf 106115557187741) (lf 106115557187741)) (node (lf 778319) (lf 860280997248581652) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 846751503984590856) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 6567788577942053109796) (lf 2483200005)) (node (lf 57728185999399) (lf 1117005970372755534) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806795) (lf 131952938975276) (lf 61028331806795) (lf 61028331806795)) (node (lf 7315742763) (lf 1004411579963850794) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3441023) (lf 6936777503711955402790) (lf 3154255887)) (node (lf 4362444841) (lf 7895990169053459496976) (lf 4362444841) (lf 4362444841)) (node (lf 64327672045637) (lf 9298239979323086733370) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566565) (lf 1004417079266902084) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659209) (lf 107214061027368) (lf 9003001997752602951730) (lf 10134659209)) (node (lf 66524279136297) (lf 102265050841116) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 1098999263142838335) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778263) (lf 1008913531129298998) (lf 9002983994349209714758) (lf 778263)) (node (lf 516151) (lf 14227767336) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 1004421474092253204) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178761) (lf 7305649324896429572116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 7305712384087305895972) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 1080981571400237142) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412305) (lf 8855446056262632734764) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 882810542271004722) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512728584) (lf 837759150552727568) (lf 9002893904764476096550) (lf 10035389081661512728584)) (node (lf 837769598262853778) (lf 113259361976336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510599237781) (lf 9150666030031676768320) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147479) (lf 1004421477447696454) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302433935496) (lf 131954482479144) (lf 7969930289725995352120) (lf 828750302433935496)) (node (lf 103916399648923) (lf 9298113862040845713436) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 122608834625599) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 6567779555349635563528) (lf 1056887) (lf 1056887))) (node (node (lf 8191210140627507527822) (lf 981891933633462330) (lf 1098993765584797778) (lf 8191210140627507527822)) (node (lf 565315) (lf 1008923970718318632) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1004403882979688484) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 765693307761541140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 7969840206738331500580) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 1135039058432458864) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026216531) (lf 116559910174766) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722695761) (lf 122607492759602) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 1080971122617221136) (lf 9002857878166480322602) (lf 10403094675)) (node (lf 4094107669) (lf 8265105194513416765456) (lf 4094107669) (lf 4094107669)) (node (lf 65426915254343) (lf 131955757547606) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305946681) (lf 945870283775557712) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627475) (lf 981879287706239020) (lf 945859283089244220) (lf 12550627475)) (node (lf 4094124061) (lf 954857684640038952) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 891817738707189768) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 747672311913824264) (lf 1958079) (lf 1958079))) (node (node (lf 15101075617) (lf 1080971125838446656) (lf 15101075617) (lf 15101075617)) (node (lf 15369543813) (lf 7822203208151649861676) (lf 15369543813) (lf 15369543813)) (node (lf 7852630117) (lf 1004423674189283364) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 8117396136133673811988) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8117414150532183326740) (lf 155653)) (node (lf 1351843) (lf 14228676692) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 6863008545114027376684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1098983323445657636) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174032212100) (lf 3178861) (lf 7748515306650433257508) (lf 79174032212100)) (node (lf 59927477723173) (lf 85771570872336) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410953392339) (lf 9298140893534214635566) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541456) (lf 1004411580903374904) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013756563) (lf 774708756574732316) (lf 8117540263416377835562) (lf 12013756563)) (node (lf 4093943829) (lf 9150666003643397701648) (lf 4093943829) (lf 4093943829)) (node (lf 103367511432038939215151126) (lf 136354072559706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 1004423677142073424) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 1080971124496269356) (lf 9002983988851651575868) (lf 8043618171440365453450)) (node (lf 4362575917) (lf 1116987273641295912) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1004423672310235144) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 765686710691774472) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3195205) (lf 9002956945263654748180) (lf 1597575)) (node (lf 1035927981531652258) (lf 954876381639639118) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1712331) (lf 7822284272944942678060) (lf 1712331) (lf 1712331)) (node (lf 1108016365720617126) (lf 105014501376038) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1417355) (lf 3187075) (lf 8117540260117842952228) (lf 1417355)) (node (lf 8781505959233624260750) (lf 7084324422609508073488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 8855301948771138011194) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 972882535489667132) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 1008913529384468508) (lf 9002902918560800620594) (lf 3691175955)) (node (lf 135802102669479) (lf 7084324429206577840156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248486510676) (lf 8043744303011894837332) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255135803) (lf 990910678095855704) (lf 8255135803) (lf 8255135803))) (node (node (lf 12684894365) (lf 1135014320159031342) (lf 9002956971651933814852) (lf 12684894365)) (node (lf 139101174472877) (lf 963872580610506792) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 1004403881905946644) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 936823496532164616) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 8117315080136474017828) (lf 11074084997)) (node (lf 31338833158153) (lf 981901277938794580) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 7896161321232462676012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478765) (lf 990896932791222314) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956875) (lf 105564055560256) (lf 6936804525309719674918) (lf 9731956875)) (node (lf 7583670289) (lf 7896026197850478526480) (lf 7583670289) (lf 7583670289)) (node (lf 119311307530437) (lf 136352327729216) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028069) (lf 107764958167108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14564139159) (lf 105564055535656) (lf 8117414170323392626744) (lf 14564139159)) (node (lf 12953526455) (lf 8855301932278463594524) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 9150593984532266614870) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672121417788) (lf 134155384815720) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 1135014320695902262) (lf 9002956974950468698186) (lf 1564833)) (node (lf 1564847) (lf 16643981352) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 105013293449236) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 738671709728833556) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 9002812838871671652388) (lf 10134560903)) (node (lf 102816082649227) (lf 1080983768276009050) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948559) (lf 9298276000423524368428) (lf 16174948559) (lf 16174948559)) (node (lf 16175194319) (lf 1004413779524010034) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940553) (lf 927831143100301328) (lf 972868785957175334) (lf 14026940553)) (node (lf 4094107699) (lf 131951059927056) (lf 4094107699) (lf 4094107699)) (node (lf 121510330671253) (lf 123159127523406) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 122608834936902) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878685320413320) (lf 878297596391964716) (lf 972878681830260792) (lf 972878685320413320)) (node (lf 7010609527555859234970) (lf 9298140883638609985564) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 860277697908342792) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 8117306057544056471560) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 1116999922454822970) (lf 1098999263142936668) (lf 6509830161)) (node (lf 1630403) (lf 1117012562409111592) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 891817740586237988) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 7969795161945964691476) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 7748515297854340235284) (lf 155655)) (node (lf 1351717) (lf 14631067738) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 8855256905078282829868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134155788124324) (lf 1004400584578973734) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1171595) (lf 3342701) (lf 882795694166409252) (lf 1171595)) (node (lf 12684992677) (lf 837748699420753936) (lf 12684992677) (lf 12684992677)) (node (lf 120410819158163) (lf 9298239972726016966702) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541456) (lf 972882535221231672) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1220629) (lf 837759151358033948) (lf 1098971775352274986) (lf 1220629)) (node (lf 11363716799950966112292) (lf 837755296490520604) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 119311441649815) (lf 138553498501216) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 122609506025552) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51131384569877) (lf 1135014320024813612) (lf 103361341620284) (lf 51131384569877)) (node (lf 68723839311917) (lf 864786790262095912) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053717661) (lf 122604674187272) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034785) (lf 9002812823478508863496) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 3342661) (lf 9002983966861419020308) (lf 1335443)) (node (lf 2751782949) (lf 981897979403911246) (lf 2751782949) (lf 2751782949)) (node (lf 14832771269) (lf 9150449846254446313516) (lf 14832771269) (lf 14832771269)) (node (lf 13282196226605860044900) (lf 1099000915765919782) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11611119761) (lf 3416479) (lf 990882084955062308) (lf 11611119761)) (node (lf 7583686701) (lf 8043555114444149587984) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158293) (lf 136351925076026) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 122608163815484) (lf 2007157) (lf 2007157))) (node (node (lf 1499287) (lf 1134996726765027356) (lf 7969939293626715226162) (lf 1499287)) (node (lf 9076653868811560468630) (lf 8264916049926136627228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 8265123246295321624660) (lf 15101272279) (lf 15101272279)) (node (lf 16846250203) (lf 118760074477656) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832607389) (lf 13087719478) (lf 9003002007648207601732) (lf 14832607389)) (node (lf 1135012671898730668) (lf 12885426216) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 106390194929471084095537232) (lf 1004410478975811604) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 74774039298056) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1613957) (lf 3408215) (lf 6936741473815424745508) (lf 1613957)) (node (lf 7046897705) (lf 1080980471888609364) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297862) (lf 9150539918246993887276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 105014769844266) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222795) (lf 878287698908119056) (lf 7674692302657953431590) (lf 11745222795)) (node (lf 7583834129) (lf 7896044212248988041232) (lf 7583834129) (lf 7583834129)) (node (lf 134705007206611) (lf 8265096213702441074752) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 1098986074036666436) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416360585) (lf 1597480) (lf 7748515317645549535288) (lf 12416360585)) (node (lf 136352328261814) (lf 119857237147676) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 9298167939321234718810) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 6789068426640514777096) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 927843788759089210) (lf 1098989367538319434) (lf 1564827)) (node (lf 106115557171361) (lf 963886874261880872) (lf 106115557171361) (lf 106115557171361)) (node (lf 942115) (lf 860278799299035172) (lf 942115) (lf 942115)) (node (lf 3375389) (lf 7231871355800711905300) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 828752498369429540) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 1135026965952036954) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079633) (lf 9150404811357684154414) (lf 16175079633) (lf 16175079633)) (node (lf 16040714415) (lf 972882534818578482) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 963859940119330832) (lf 91266713714726) (lf 1204243)) (node (lf 4094058533) (lf 8855364976076177129488) (lf 4094058533) (lf 4094058533)) (node (lf 8117540287063797563540) (lf 119860995244116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 878304193461829676) (lf 9002893916859104002108) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 9298239962830412316700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 860280996443275272) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 6272640657369000624136) (lf 2056431) (lf 2056431))) (node (node (lf 12953329821) (lf 13087801408) (lf 12953329821) (lf 12953329821)) (node (lf 1459221260487139394) (lf 1135030259721961512) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1597603) (lf 936853736860024868) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 6936804515414115024916) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 9002902902068126203924) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 15033983072) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328519692063694914) (lf 102266124582956) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7047274535) (lf 882810541465698342) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3309941) (lf 7969903257133114802212) (lf 11476787339)) (node (lf 96218744414351) (lf 954842291477217296) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 9298023804341949300790) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 122607895412792) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046450943836164) (lf 13087506460) (lf 828760194950823986) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 963856087935942684) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 8043735292514105196622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 972892981051457618) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478164998020239958042) (lf 13087653934) (lf 8117459212916736180292) (lf 10478164998020239958042)) (node (lf 8389107741) (lf 1116988373152940072) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 1004392886789505044) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 7969840191345168711688) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 81371109064724) (lf 1409359877)) (node (lf 3825541159) (lf 1080977167783411747) (lf 3825541159) (lf 3825541159)) (node (lf 120960239354052) (lf 117659287601196) (lf 120960239354052) (lf 120960239354052)) (node (lf 1925227) (lf 882810541734133802) (lf 1925227) (lf 1925227))) (node (node (lf 1417373) (lf 3359103) (lf 1098968476817358884) (lf 1417373)) (node (lf 4362461201) (lf 9297933711458680799248) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610181) (lf 9150593969139103825978) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 891820491177246788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 94562496643112) (lf 9002983983354093436978) (lf 12282159239)) (node (lf 8120639543) (lf 9150368772665060474908) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 9150593983432754987092) (lf 16711885013) (lf 16711885013)) (node (lf 70926889492573) (lf 1099000919121363032) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 221207) (lf 954870335600754742) (lf 7969939304621831503942) (lf 221207)) (node (lf 1135012671898615964) (lf 1080969471201902632) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 106390194929471083827036192) (lf 945860935041040404) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 6789140490831622602772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3342681) (lf 765702103854563364) (lf 1105927)) (node (lf 32438747504683) (lf 981902379597906006) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 8265123224305089069100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590572) (lf 1004403883919212594) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187857) (lf 878296495001272336) (lf 9002857875967457067046) (lf 1187857)) (node (lf 3959873587) (lf 8043645186436697161744) (lf 3959873587) (lf 3959873587)) (node (lf 134704470319253) (lf 8855401031261475225664) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980628) (lf 936857586962661446) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14563942537) (lf 123156241842216) (lf 7969903268128231079992) (lf 14563942537)) (node (lf 94905178124558541550665754) (lf 138548935098396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 9298240000213807661152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 9002677715489687502856) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826967) (lf 963872585778118714) (lf 8117540285406610391122) (lf 1826967)) (node (lf 9445602264933595545760) (lf 1117009263874179112) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 860285396368900132) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 9002758786880050085908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305757420083579682852) (lf 7305658333200028598407)) (node (lf 3020251173) (lf 1135030264486920288) (lf 3020251173) (lf 3020251173)) (node (lf 1080987069898670224) (lf 105564793733166) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856913489) (lf 105015306682418) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570256915) (lf 1008895936393117712) (lf 7969822195638356869162) (lf 5570256915)) (node (lf 7852154917) (lf 9150539902853831098384) (lf 7852154917) (lf 7852154917)) (node (lf 9003002018649834291348) (lf 138552693194836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70926621122649) (lf 122609103339594) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537361547) (lf 927836092177694764) (lf 9002920938456868274236) (lf 10537361547)) (node (lf 35738222026781) (lf 864785690750451752) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 1004406080123928584) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 7674593206973476683784) (lf 2023647) (lf 2023647))) (node (node (lf 1843361) (lf 981890282822516800) (lf 1843361) (lf 1843361)) (node (lf 11953940565910645915652) (lf 6862972516317008347180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 972882533879054372) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 7674674278363839266836) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 936830093601931284) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 16644333688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772377291) (lf 9150422824656682041388) (lf 15772377291) (lf 15772377291)) (node (lf 16040911015) (lf 1004417077253636134) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537279627) (lf 3424633) (lf 936838889694953508) (lf 10537279627)) (node (lf 855780147877691534) (lf 1134986279256391696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369477) (lf 136351656640566) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 1004411581171810364) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295474325) (lf 963859940924637212) (lf 846774593460338738) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 1134992876326158364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 8855401038958056620110) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615731) (lf 122609640243282) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386186389) (lf 981891932828155950) (lf 9002947964452679057476) (lf 103914386186389)) (node (lf 139101174472891) (lf 1008906378532012072) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 1004396185324437524) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 7748515291257270468616) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 57727112241161) (lf 1135020366734786638) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806791) (lf 136350985551916) (lf 61028331806791) (lf 61028331806791)) (node (lf 7181262891) (lf 1004413778987139114) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3506559) (lf 7969795171841569341478) (lf 5301739535)) (node (lf 3020234769) (lf 8855220860888101011472) (lf 3020234769) (lf 3020234769)) (node (lf 51132995510293) (lf 116561118134336) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 945863686705791044) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416376981) (lf 100066497314856) (lf 1098976173398753330) (lf 12416376981)) (node (lf 4362543145) (lf 7822257242551085383708) (lf 4362543145) (lf 4362543145)) (node (lf 51133398278219) (lf 8855419057754612645974) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 1099000919389798492) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572614215221262) (lf 1080963977066709046) (lf 9003002008747719229510) (lf 86441664369572614215221262)) (node (lf 516143) (lf 14362001448) (lf 516143) (lf 516143)) (node (lf 9445746397716005126304) (lf 990896931314827284) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211529) (lf 7674584206371291693076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 7674647265562168016932) (lf 4764803079)) (node (lf 102816082665643) (lf 1117010368419266646) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434513) (lf 9150593961442522431532) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 1004410480989077554) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956873) (lf 878304191582781456) (lf 936839988938145830) (lf 9731956873)) (node (lf 1089973376620322978) (lf 116557896908816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704738771141) (lf 9298239982621621616704) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 1004423676470984774) (lf 8121147447) (lf 8121147447))) (node (node (lf 972865490509791368) (lf 136352529055784) (lf 7969939296925250109496) (lf 972865490509791368)) (node (lf 103916399583387) (lf 8043744272225569259548) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817045) (lf 122610042732607) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 6789140484234552836104) (lf 1007735) (lf 1007735))) (node (node (lf 2214830097) (lf 1008908582051905594) (lf 1098993765584830546) (lf 2214830097)) (node (lf 581699) (lf 1117010363385823272) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 860290893927120932) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9002776801278559600660) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188972292462395396) (lf 3228009) (lf 8117414159328276348964) (lf 1188972292462395396)) (node (lf 59927477723179) (lf 1135039060579942512) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 123156980039726) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584194665) (lf 1098983324385181746) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013707411) (lf 1134996725959720976) (lf 7453367404769078444074) (lf 12013707411)) (node (lf 7852236857) (lf 9150548910053085855760) (lf 7852236857) (lf 7852236857)) (node (lf 48934106488855) (lf 136353804124246) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621024345) (lf 1004418179583852624) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14698111123) (lf 981891932693938220) (lf 9002956967253887303740) (lf 14698111123)) (node (lf 8389107771) (lf 963864884028997672) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766813) (lf 1004411577682149384) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 747672312182259720) (lf 1827007) (lf 1827007))) (node (node (lf 303139) (lf 1135012670153392192) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 8264925065921484406828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 105014367158308) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 828743702276407316) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 846758100785922068) (lf 286725)) (node (lf 1368227) (lf 14362001443) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 7084369473998944649260) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547845) (lf 1099000915631702052) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3195245) (lf 7969876235535350530084) (lf 1138699)) (node (lf 103915460059301) (lf 9150287701274697891856) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605092925651) (lf 8855446057362144362542) (lf 133605092925651) (lf 133605092925651)) (node (lf 17181843694) (lf 1004413779926663224) (lf 17181843694) (lf 17181843694))) (node (node (lf 14161240211) (lf 878296495806578716) (lf 972870985248866346) (lf 14161240211)) (node (lf 7852236837) (lf 9298239956233342550032) (lf 7852236837) (lf 7852236837)) (node (lf 103367511432038939215052822) (lf 138553095848026) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643491687329514818043960) (lf 114362027933776) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1286173) (lf 1116987276527599660) (lf 990895279094595644) (lf 1286173)) (node (lf 4362575901) (lf 1135001672419213352) (lf 4362575901) (lf 4362575901)) (node (lf 139103322218653) (lf 105012488110088) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 9002776794681489833992) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3227973) (lf 8117540251321749930004) (lf 1204363)) (node (lf 1035923583015338118) (lf 954876383787122766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722117) (lf 8043645201829859950636) (lf 14832722117) (lf 14832722117)) (node (lf 62129454243881) (lf 122606687420454) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10537279621) (lf 3219847) (lf 972867686445547556) (lf 10537279621)) (node (lf 3154485289) (lf 94567664025616) (lf 3154485289) (lf 3154485289)) (node (lf 51132995624981) (lf 116560715481146) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 1004421476776607804) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 7969903264829696196658) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 94568469331996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956297300) (lf 8855401042256591503444) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16980599003) (lf 1004423677678944344) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861589) (lf 837769597188259894) (lf 8117540277710028996676) (lf 12684861589)) (node (lf 139101174472861) (lf 1008908577555300392) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555800657) (lf 860290892853379092) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248952513) (lf 9002956938666584981512) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 747687705076613156) (lf 13221568645)) (node (lf 57728185999397) (lf 981901280086278228) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 8043735273822407524396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 1004423674591936554) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731956871) (lf 117658683621443) (lf 7969822193439333613606) (lf 9731956871)) (node (lf 4362412049) (lf 9150404794865009737744) (lf 4362412049) (lf 4362412049)) (node (lf 134704738771155) (lf 138551351017536) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028053) (lf 122608700686404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10805747849) (lf 107215269134376) (lf 846777891995222072) (lf 10805747849)) (node (lf 136902151184567) (lf 9150449837458353291292) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 134153237332076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826977) (lf 864793393975787578) (lf 8117540281008563880010) (lf 1826977)) (node (lf 1581121) (lf 16912449576) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 122605479493652) (lf 942183) (lf 942183)) (node (lf 3227925) (lf 738671709997269012) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 6936804524210208047140) (lf 11208302727)) (node (lf 129204361715851) (lf 1080983770423492698) (lf 129204361715851) (lf 129204361715851)) (node (lf 14027448465) (lf 7084369475098456277038) (lf 14027448465) (lf 14027448465)) (node (lf 16175194287) (lf 936853737799548978) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027071633) (lf 927848735286345744) (lf 9002983976757023670310) (lf 14027071633)) (node (lf 3825623077) (lf 136349106503696) (lf 3825623077) (lf 3825623077)) (node (lf 134705007206549) (lf 131955220676686) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 1099000917913403462) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 819749701120606252) (lf 9002983986652628320312) (lf 1269787)) (node (lf 9224227824150620029098) (lf 8855446047466539712540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 1004392885984198664) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 738665112659066888) (lf 2105567) (lf 2105567))) (node (node (lf 6510092321) (lf 1135009371618508858) (lf 1098999263142969436) (lf 6510092321)) (node (lf 1663171) (lf 1135026961187029032) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1004411579561197604) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 801722104512135188) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 7969876226739257507860) (lf 286727)) (node (lf 3020234789) (lf 14631329882) (lf 3020234789) (lf 3020234789)) (node (lf 8486466157489704943750) (lf 9150404810258172526636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 860288695038050342) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3285391) (lf 891802893152731172) (lf 1269899)) (node (lf 103365704237220) (lf 864770297587630096) (lf 103365704237220) (lf 103365704237220)) (node (lf 8929206034056162730178) (lf 105565330604086) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17181843664) (lf 1004421476508172344) (lf 17181843664) (lf 17181843664))) (node (node (lf 1946329107) (lf 878304192388087836) (lf 6936804531906789441586) (lf 1946329107)) (node (lf 11363716799950966112276) (lf 864776894657396764) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798002144061571270) (lf 136355548954736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284696) (lf 1098992666072973375) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478020867438799962132) (lf 878301994572759086) (lf 1098981670956892220) (lf 10478020867438799962132)) (node (lf 68723839311901) (lf 11677319208) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 1098983321566609416) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 7969822176946659196936) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3162439) (lf 990873288862040084) (lf 1597587)) (node (lf 31338833174565) (lf 981897981551394894) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712325) (lf 9298023798844391161900) (lf 1712325) (lf 1712325)) (node (lf 13282160193960349040680) (lf 860285396771553322) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1286289) (lf 3441021) (lf 990882085223497764) (lf 1286289)) (node (lf 4362461225) (lf 8264916043329066860560) (lf 4362461225) (lf 4362461225)) (node (lf 51133264076869) (lf 8265105217603160948794) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867123) (lf 105015977803836) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1761431) (lf 1135014318951071772) (lf 8117540267814424346674) (lf 1761431)) (node (lf 1515577) (lf 8855211860285916020764) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 8855419056655101018196) (lf 16711885015) (lf 16711885015)) (node (lf 16846119099) (lf 122610042896472) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939732) (lf 927841589735833654) (lf 107759388131396) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 954868679756480552) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106389051217826615441096736) (lf 1004411578487455764) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3219847) (lf 1098953083654569992) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 7674611236765148987428) (lf 11074183301)) (node (lf 7046766601) (lf 1117009268907638868) (lf 7046766601) (lf 7046766601)) (node (lf 8191291231262545068174) (lf 9298113870836938735660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630956) (lf 122606955888682) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222791) (lf 89619861667856) (lf 7969840207837843128358) (lf 11745222791)) (node (lf 11215908652483279650832) (lf 9150422809263519252496) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 121510330785941) (lf 8855392024062220468288) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863588) (lf 1099000917779185732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14563844233) (lf 116561319460904) (lf 7969876246530466807864) (lf 14563844233)) (node (lf 1531963) (lf 123155772080156) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 9298239996915272777818) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 7231790284410349322248) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826971) (lf 927848738104918074) (lf 9002956978249003581520) (lf 1826971)) (node (lf 141300197728441) (lf 981901273039798312) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 1004393987374891044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 7748380189865518874644) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 828752498637864996) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 1080987066810892384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101206673) (lf 102266258800686) (lf 15101206673) (lf 15101206673)) (node (lf 8855513644349823500462) (lf 1004421476105519154) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 963877532305375248) (lf 1098969576328986662) (lf 3422724115)) (node (lf 4094058517) (lf 9150512881256066826256) (lf 4094058517) (lf 4094058517)) (node (lf 9003002018649834406036) (lf 123159530176596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150697582724241866934) (lf 1004421477716131914) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 864785697394393132) (lf 891816087560699964) (lf 3959644179)) (node (lf 1548349) (lf 783720896249823272) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 860285394489851912) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 6789149491433807593480) (lf 2056415) (lf 2056415))) (node (node (lf 15100813469) (lf 927847087293972544) (lf 15100813469) (lf 15100813469)) (node (lf 1459212463387459588) (lf 1117024657037197352) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8929278100447367282850) (lf 1004417077119418404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 7231952420594004721684) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 7969903248337021779988) (lf 1106053)) (node (lf 1026915284114751620) (lf 16107462768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 7822257251347178405932) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798663) (lf 1004410480183771174) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476885643) (lf 3252619) (lf 909817291930681380) (lf 11476885643)) (node (lf 131403384971431) (lf 1008885487810969616) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 116560447045686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896979) (lf 1099000916973879352) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312403) (lf 927848736091652124) (lf 9002839868166017318962) (lf 10537312403)) (node (lf 93694038668630720082395158) (lf 1008892084880736284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 9298113889528636407886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315055288) (lf 1004421478253002834) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10478164998020038606868) (lf 927848737299611694) (lf 9002902928456405270596) (lf 10478164998020038606868)) (node (lf 68723570745373) (lf 1135002771930857512) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 860278798225293332) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 8117414143935113560072) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 1098959680724336660) (lf 2483101701)) (node (lf 2751782921) (lf 1080977171206242382) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 119858310889516) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 1004410480452206634) (lf 8255283307) (lf 8255283307))) (node (node (lf 774704907479498884) (lf 3383707) (lf 765703203097755686) (lf 774704907479498884)) (node (lf 7583834159) (lf 7084333429808762830864) (lf 7583834159) (lf 7583834159)) (node (lf 48933972254741) (lf 9298167921729048674362) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389599349) (lf 1004411581708681284) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 107213926793256) (lf 990889781536456754) (lf 14429642887)) (node (lf 35737953558569) (lf 100066027552796) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711950553) (lf 9298167936022699835476) (lf 16711950553) (lf 16711950553)) (node (lf 68727329366109) (lf 122610311299164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 963877534855512118) (lf 8117513257211776352326) (lf 221199)) (node (lf 532543) (lf 1116998268757737512) (lf 532543) (lf 532543)) (node (lf 123709890961617) (lf 1004418175557320724) (lf 123709890961617) (lf 123709890961617)) (node (lf 3318163) (lf 6936714443421567451156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 6789203550022498926628) (lf 1006706695)) (node (lf 25841543503883) (lf 1008923977362178134) (lf 25841543503883) (lf 25841543503883)) (node (lf 1712209) (lf 8855419034664868462636) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314358828) (lf 860290894866645042) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5435957257) (lf 878297594512916496) (lf 7748515307749944885286) (lf 5435957257)) (node (lf 102816619585683) (lf 8855301925681393827856) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510599237829) (lf 9298140903429819285568) (lf 121510599237829) (lf 121510599237829)) (node (lf 1135043461982748884) (lf 1004417079401119814) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14564139169) (lf 123158389325864) (lf 9002920936257845018680) (lf 14564139169)) (node (lf 94905178124558541550600218) (lf 8043735265026314502172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 122606552866852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054572732) (lf 6125057697579801018376) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1564815) (lf 963877535123947578) (lf 9002984000946279481426) (lf 1564815)) (node (lf 1153027620231151776) (lf 1135023662652096552) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 1004400584444756004) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 6789167512429386874900) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3342691) (lf 7453331372673524531236) (lf 1122313)) (node (lf 4094009387) (lf 1117024659922944112) (lf 4094009387) (lf 4094009387)) (node (lf 1728595) (lf 8265006131814288850990) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 122607492726834) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570453523) (lf 1008913528579162128) (lf 7674692304856976687146) (lf 5570453523)) (node (lf 7852154901) (lf 9298113855443775946768) (lf 7852154901) (lf 7852154901)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 122609103372362) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550643867) (lf 954870334929666092) (lf 936852083834486844) (lf 12550643867)) (node (lf 68723839311931) (lf 11543085096) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 882810539452432392) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 7969741112153366380552) (lf 2023615) (lf 2023615))) (node (node (lf 12953329809) (lf 1008911880586788928) (lf 12953329809) (lf 12953329809)) (node (lf 15369674949) (lf 7084333445201925619756) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 1004421475165995044) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 7748461254658811691028) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 9002947938064399990804) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 16644595832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 9297996777246626889772) (lf 14698504331) (lf 14698504331)) (node (lf 16577781959) (lf 1004418176765280294) (lf 16577781959) (lf 16577781959))) (node (node (lf 11611021451) (lf 3449251) (lf 9002947946860493013028) (lf 11611021451)) (node (lf 1071961176664260774) (lf 6420241635954756255760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610195) (lf 8265105215404137693238) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 1004413780195098684) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408773) (lf 963877533110681628) (lf 846774593728774194) (lf 14295408773)) (node (lf 101717107957927) (lf 6420241642551826022428) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 9298140911126400680014) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 1098993765584617535) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 1008913530592428078) (lf 7969939303522319876164) (lf 121506572230805)) (node (lf 139100906021037) (lf 1080963973643681832) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827035) (lf 860285395295158292) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 882780300735184904) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 6936723459416915230756) (lf 4630814725)) (node (lf 3825541157) (lf 1135020368882270286) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 138550008840236) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 1004417077522071594) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3539327) (lf 8117369124431514189862) (lf 5301723147)) (node (lf 7583670313) (lf 9150368766067990708240) (lf 7583670313) (lf 7583670313)) (node (lf 64327672045589) (lf 117660629778496) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 1004418178778546244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14563860629) (lf 107214597963816) (lf 1098976173398786098) (lf 14563860629)) (node (lf 8120705081) (lf 8855274910680699322396) (lf 8120705081) (lf 8120705081)) (node (lf 51133398278171) (lf 9150566962934502342742) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419804) (lf 12818677864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 1080971125167358006) (lf 1098987168515063878) (lf 1319067)) (node (lf 1581247) (lf 14630469672) (lf 1581247) (lf 1581247)) (node (lf 9445746397715736690848) (lf 1004423673115541524) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260681) (lf 7748371182666264117268) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 7969795170742057713700) (lf 4764917767)) (node (lf 96218878664843) (lf 1135024764781297750) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192721) (lf 9298167914032467279916) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 891817741525762098) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 864780748316999696) (lf 936839989206581286) (lf 14026940559)) (node (lf 1089971177395601554) (lf 117657408552976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311307415701) (lf 116562057658446) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 108864469794886) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320429716) (lf 138549404860456) (lf 9002956965054864048184) (lf 972878685320429716)) (node (lf 138001394393259) (lf 8265105201110486532124) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057755) (lf 14966128703) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 6936714436824497684488) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346525) (lf 1008913531397734458) (lf 990910672525819992) (lf 4362346525)) (node (lf 614467) (lf 1135024762163740712) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1004406082002976804) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 6936777493816350752788) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188972292932182020) (lf 3260777) (lf 846766896878944292) (lf 1188972292932182020)) (node (lf 4094009381) (lf 1135043458626453624) (lf 4094009381) (lf 4094009381)) (node (lf 102157552558725185994768402) (lf 131953073193006) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8657969261) (lf 1099000916571226162) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161191059) (lf 1135014318145765392) (lf 882798992701292586) (lf 14161191059)) (node (lf 3825508373) (lf 9150566924451595370512) (lf 3825508373) (lf 3825508373)) (node (lf 65426781003847) (lf 138552827412566) (lf 65426781003847) (lf 65426781003847)) (node (lf 66527500640313) (lf 972891881539829840) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 1008900885470511148) (lf 8117540273311982485564) (lf 12550627467)) (node (lf 33539064438813) (lf 981879282806915112) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305045) (lf 1004417075240370184) (lf 15101305045) (lf 15101305045)) (node (lf 9445859000902036996286) (lf 9002758780282980319240) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 319523) (lf 13825761358) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 8855220876281263800364) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 122606553202724) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 828743702544842772) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p31896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43bf47158e321d8c38a45c3807200dc928914e889311241ed85c2889311242e1c429229d152e92a87e28893024c07d8f8f2496459c2ec85d70ba6483441188270f5a1ec44178889085645842a584210892456c92091650e6e19ec02585c304e6084a920c3eb19e3492c306454b8856492c8b3854b07d6490427a916122ce459439b842522b619ec67a8cf10f321c9c3a752418a76492c8b3854b0126483441287af0f7a208c3d6884507d64904306925d01da493c07f848322b9497607d8f8f0bb2175c027803100aa01f2920c0fb049e3e3a2a5c4c1097612a47fc916122ba03fc2a5520d8be20fc221bc249222d03ee07d925d01f610dc8a7920d22c920d63d888890ca117369108822886f03ec04890f52496459c2f8883510461eb43f7924b22ce10dc34a91110b9a172c07d8087004e459413c85d90baa096c1a782e08a97175c2ea84990952152a21bc43722c948ee1218275222d10de07d924b22ce17c492f90690c16453c41a88230f5a10dc92e4835811e48ea21bc63901f6497c834860b229e0f6c043801f0be220d44378417086e49948a986130b9e080492052658bae174420552638402080c87a92452221497e07d924b041a1834906925ea4c32214452886ea41b18e4906525f81f649760499154a4a70f7c31c85cea49f1a4c34a915d02124442907c24320d11fb639b843322c11fae33d82118c72194207dc21120d2492c8b380fb00860c2c7fc40fb842241a407d924b22ce17642eb803106160bd43f58ff8842303ec92591670bb2175c02291650062084433e82730c16453c8b285f1051a0a248a190f50e7218ec32788890f62209c1ed92391ff20bc43f5c0fd22211f2620691528f6720a43d987c90229084602285d9042503ee2ec801722ca03ec8a18211051a084a108d16501f6450c2ec85d31d1a3a3c10890f50516493c1374211842241a403390c7046645940ff806922a6184c02a82930fda48aa07dc067218e08e42f8924b22ce015403390c700d2454c3098021042203ec87a827d0c761ce43f587ad241d1fae13e863b000607fc2ec85d50fd61fbc10f825b05e20c4c1a782e3222103ee925916701f60c1c83440fb8422019c863806500c6005c92591670bb2174c7468e8f0c16453c8b2803d1ff20a24136829101f61ede05b819b0346076a108c067218e019403180172496459c2ec85d31d1a3a3c3db821120d2459492990f5051209b41378291249e450c92e81db02ee48b407dc0d5047203ea92ec01701c602dc0d183091ff1493e0328063002e493c92dc35d03b5494e3db8067218e0844834916500d2454c30980552496459c2f8925304e618ec0ff828d22861ce433e82390526193c10e920b110949661f8865524af209c92ac8971111494e8b2827900ce431c11c8b76a49f069407180b68423019c86381ff0042492c8b385f10bb217541198211060e0bd48a1911105c20d6413a90f48f6f01a48a9805500421edc8a7924f24a3182c83447b78fce1edc41587df0f5a20bc30983dd2496459c2f885d70baa10141f984f7093212a4249915ca49f459403390c7046617c43f087af10f601a48a98613249b19f4317524b8be218243039069229e0f6c01f924b0fce1edc41583f0a49718248348607229e00fc2f892490c1241a41409164a493090c88b4449886e11248a9861300ba100a923c6ed02720ca2922c5d90baa0d64170454ba2ba152c24a5243906a2294411523f904e1ec4444923ca41b459430590692486458c2f885d1010e0f7c217915b0cf648fc328920d082d490e13d9241812243d291fc02b003e10dc21c840b22a548f633e8650a4770f6c91c8ff91d1a3a3c1f880391f1e023409dc1470276076a91cc601007a13041fa52378d4e1cbc17052358dda04e4289523383c206f42d887d7116e2182918c88f0f9148be33382a2a45b024405b46578b3a16fa329c5d90bae066c0d192248b87195c2e186528d1f04f40ed46898d121d9434742d18c72195207dc67d0be60a0c39c82d10fee1fe43d787b1110e21f432785c50c5d03e607d80f903b548ae13c921aa453081410952118cda11423acc3c505411d5e3ab87610eb147e610591f8801300240019210a44f168c2285225a402076a41dc83b0fdd488e4528834a4431eb44174001800e000430a821ca43f22943f7521d906220da90dc007000618ec12c5219825e076a87ec63b0c7243f2424c7b31091485e0048001242b184c20152138f5e21ea418c7af1061484631c8416a41f221432a520d906a20ee45288848fdb1fb410e429d878a0a723f8c7b710751fb63f688a70fe1482e45287eaa4130f8c1fe5207840a085a902c0ff099204823e2c8910f89480e0998137006104d609a813100614806095812900610f5e1df83d6a3ff01cc11451fd873607b41eb51fb901622dc45446d781fa0b7a368c6d70baa1b42649cc93067e0cc419e8ba0992747ec6498333176d47ee19a8341173147e607e86a105bd47de0f4812d02c547c62fa86f90d7d445e0fe8210a0af415c88b91f121060b9c8905057a0ae0bf417282f920c947d63b4876102ee0da28f8c2eb0602416247dd1f113420ad447d5117a3ea415e88b82f1060e415a88bd07105da445a8fad067221e0bd48a551f38d021a0c8c651f1856e0b3446b51ef80d601bc0ed51ed809204828f5c1e70795) (ReplayFast.packedGroup 6 0xf0c195432d87860cb2247c3e9091d0db61e0836c86cf0f041b3436587820d92114c2070451089610382248457081c115426f841209ba16dc20b05b50b7e10582de892f0fa424b449187d21242111c207044510361f2840c8a2f168428b45158b421452289c5a10a250c9e1e1832686530f0c19451fd878247f2171c20b05c50b7610582dc85c3082c1704271841209c2207c3e5081d102e1f2840a880f0f94203440987ca102224ac3e90929143e2d0850e8a23168428843d3877e0f4a1eac3bf07a90f461df83d08b7716742dd45598b3e15622aac59f0aa9154e2cf85528aaf167c2ab45b98b3a16e22dec59d0b794af61f292eca1af0d2486b52b387d24aca953c209254d17b62f692bca60b18242df528b840a4a2a93bc1ed24ed48d62d092348f7b082c3de52478786491a981c0eb00d6089a150c22304521874150530181fe048297fc1d90efd06760ce81daa5fb00f41f952fb8bba1b3a871c12f21c60572428c86b10a1201644f8804a5f3199c34352f783e203aa86dc223044a005c2e88214912b20ac44a4fcd9f9a436a97ac1ed07ad4bce1a692f183e60f5a977c77f0536076a976c0730c46103a975c0cf019a00c21f9c3db07e54ba600e85d7240d4b9e2ef8025044d435e1e186e3025a0ca2806c5950f2a16c256bc2bd057e2b5a7e7cfcf093e12e425a900c9f9f3f3c25684a9201d3f3e81084c1233d3f367e68fcf0982435a7e6c4ad09523f32972c3c5019248ba971c205008a4ad42e89206a347130425691a2a5c3060406281daa5bf1e342cc908908f2215c42c88b7115a2184426927f0366141296ec78d0a4215ac96692db83c221b40c987d590421f5296cd2d915120b0c54c52d985820b345c1508982e21c9423c8546a10b07c40ad4fbf8e520d9a7dccfbf210a3ee425390888b6b16542da52d78a4214745ed43fd808e0ff296ac5a10b3a14e2969c6630cc217ba968c3c3025a0c9a967c865113b227c44e52cd8b2a07842b585b0a507182c94152cba02646a425091a4a59340cc8d684ab23b14b1e3b1876b0e9d4b161f483e309e14b0e3cc8750a1c716848ff92b50dd2145286dcfd521c612ac86d52c19b963c8c2558ecea57f402c8be84ab22d94af62ef802504510da61e08368a57706fc0e4815a8feb20543fa52b9838e07540ad52b7a1464ad60338228a567167c2d0848ea147188430e877e9f871ca41b44fbfa1463efc2518fc2a14712f425590a284fb18ec100827d0f614ac63ce83d489270fa424952af8c260174318807d255b22043e0c85f0f814aae0f88162a33b04b41955197a32e466c21c919c86d70f041b552a987821ca41b552a78c86026c13752a58f061adc3a142a3878a0a8a951c3bf03da0f4210bc2050c12085a950c5f70c614a7e14f929d8cd619a42f7529b89f214921f7c3db07dd0f663d483d8a53317dc1f952978ed61d8438b52959efa08e47d652938f0a1d0a948c12f0a254a3e0df81c902b9096e100808b04b54a1e102828d250d0fd62fe83f49057217c415528d837e07240b1528b8c16014c10a42138096084a944c20b0256040411485dd05bd4a1e0258216a50b1d3426c86d08f9720543e5528380a6481a8ffc62323fd4a060898192a4ff14842d8527d877e1ea40fd83d4a4f71e743aa52798f5207ec1eb5277874e49d63ce83d6a4e71e241e552718b2a1e4422f85b2a4df07dc1eb526d87b617f41f8526b87ca168c2d0840ea4d307e490641658f520592933c08b04b116fe102804f042905962ce81fb0b7d05860b081c102c94996084849686370eec18d526380720fc403c85c38b862092930c03907e1497e1f2806d01a2103a16cc031026a0b64194525d8096481a929c03102e6076a928c5950b660644927c863249722b43e7524183e604bc0b1521183ee483606480ea844f081c11351ff840e47fa678c3bf0f460d1c1ec4889877e0f6243dc16d0a911cae2d180d12421122e395848b0aa921a640e882f90d621a23f7c04901f200c23f6c12d03e60d140b147c98e4a05c41aa47bd8d52042416f47b18b9e498432a47ad8c32018420245c3914e1ef2228c0e501091126333868a81f7458c07d8f8f08a241a412485c3089245542f891650c720a0488b87e30f6222243d6867d0c9d1ebe02e807c8f5b1eb48b2924b0fda459a3d6c45119e11abe412805d0f5e1ef403e445181f63e3c305914f0b8611248aa83df0be245941f888270f62222431c882f01f63e3c305914f0b8611248aa83df0be245941f888250f5e21ec41187ad10de492c8b3873922861abc8638451004201cc93191530c261acc92944518be203ec7c785c3089245548b2860b229e0f7c1f888250f5e21ec22885d70ba2093c33e862f0c261f22357c1ff0c2a08f492986af0c61114607d8f8f0c16453c2e1844922aa0f7c2f8916507e2208c3d688450fde18e492591670bb2175427b8451241a0b841a792410e72450c92290f50116498c13c825aa48303ec7c785c3089245541ef860b229e17c48b283f1104e1ec44448639105d4836076924f02124574254848088a303ec7c7860b229e170c224915507be17c48b283f1104e1ec444488230f5a21bc31c924b22ce17642eb85d11d1a3a3c888924704061a5492986130c2a454c8638073045619f432686510e6e09e48b090f508620a5414b8451081520be33e864c8e33)) (q (ReplayFast.packedGroup 6 0x4a4a598c7a90afe16f2543c16b0e424d3c0ca486b8afe4c5a20dd3af08362d1c5b58a87166a4eac1628b3088374ebc65c93b3160a2b6420d886b157d47461cc8ab290d70ab49b88ab288372c142b681e10f0e4eac559864908362bbc22c937710c6224c3a287470e3e1af457f8af50ae6474220dc41b0e562bfc208871f10d64cf43a253b3a75e343c9d982cb176d4ee602480b6a76f4d4c0ca47cf8ada1f3a9d7d3af266d2cd615c8b3484bf097c3ac53af95ce343c2b6878708be4eba65cccb9266f2a1c99b8b6aa763072c2ab533785962c6a65cc4570f0e16940f0856d26ee1f3c431889319722c1456c8acf26e22acc32487450e8e1c7c35e8aff15ea15cc99b8474a6e30e649b88abf05662a6a65cc4570f0e15b43e793b119b632e49db8c61057a2fba9dbc39926e2322c1588beea7630b2c5db93b127674ecc9dac2c518794ece15c82cb07324dc45ca53b18ada115c3c393af8f9e32b29d6c62300e610329d5c39926e14c66068931882d3043c0b453a98c624e9e9098824a74b115c34453a3a5c216c29d0c1cb01d54e7e096815e9f4713a49044f759f463d841198f74a73b2164431539b868a49f29ccd36307e54e5e3d392f0a72b070c1eb539380ce00c29c8c7a724dd0d5e0b5838306ad4e3e0408030a71b07dc93a538b8f321a1a9c4c6e50efd4e1e0f693858f4e0f5a9c1c04f042d4e060279206a6ff484c3f0537d903a20bc2da537b82d60dd40ca53798ee60a929bbc56d0f0e16ca9bac7a725f14dce3ce92f0a6e34bc49b7c25d0ec21d941b581cb26a90d5e3908356a433168490c52cb8f4a4b2a9b6c11b022e00c212ac25506ad4dae2429290910f484c44353698f36160c990536788e21a229b2c29d054619a413753638fd220b2224c46d08914d860fa85baa68f1e649a3535f8e5e15620b4c16903254d76054809f00614d6e0968328a6b311b4344535781924d5612e8758a6a7215c3e653518306155a9a7c74511671f54459534d838607440ae534b80ce089a9a4c6590d154bbe97785b2a68f11b42c181f50b794d162c185bca59707bc965534382f2155a9a0c65b08894cfe38f8548a67b2054458533b8a961952997c1e1265d106e20d872aa673056444453378836060c3978556a66b03243ac5333808a0852998c6cb0e9d4cbe938932da49e0652995c16d03294ca6064931aa64f21a42d95325a49e16ca991c55b264307e423785bc80cb010403280848a8f05b438f84790a8d4c7e2ea8571091d4c76064825d2637199c3ac53198cda1d6298bc5330b754c561468212a62708e47b3531188de195a987c84910514c361cc82e0a6171c7c2a35309912622d2983c1d102c54bbe3a292e19126218a96fc3bf07b14b2e2c285bca56f0fc494fc82b0fb51fd63fa87dca53321cc43052898f722182032c06300ca076a3dac7b50fb549fe0f98888a4e706f443b5267808a48a2931c7870ada16c2930c667053d4966409886ca4a3042435482e0a477005c0108120a4670f1497747b780921eda16cc3c305b148562ca9232a3d70f6c92c46538092194a150c2070541438e10390e2a33b1b6c96f50898786467256bc3c5253d22fe10392b6917b078492848bb87b6498a45ccfcf259522de3c6927e915b0aec56b48ab8b3e4b82453c5972111229601c9298913f04b49444897876e49ca1fac3db07e922461ed926090f718f4933486b8b2e21ea42fc3dd2429216e2fc923a84b3080412c45b38b2a16ca202c3dd08090c761dd831c843f07fc10f421d83fe087220bc3df082d0c661dd8318862f0eec18b435387720d4a410c3b723d50f2e1db83ca87e30f6c1f843ed87b60fb2240c3e1090110061ee840088070f74201447f87c211fa2a4c5970a9111162cd84448fb320843ec481f9042207a409c821102520264108808837b21ac0de484b90d6212a3e9c86b0fa521064358840902b21ac42d4015902a00523f4c8150fd11f0e40a87c28f6b217c3da483f912220fa3ffc89f0ffd213e44f884e912722b44554859915a2162406c8ad10191ff645687fc90e722dc43947b9916e1ee242bc8b710ad20f645b883c901722dc4054801916e2002447c88f1125214e44788529073225c41c47f9912e1fe2421c8a710851fde45387f690df229443747ab914a1eaa422c8a510891d7e45f875e916b22e43af4877917a1d7a43ac8bb0ebd21ce45a875e8b9f21cc2e7487190e2173a437c86f0b9d1f7643b85ce8fb721d42e741bd8fb606f23ecc7dd03791f5e3ec81bc8f731f5c0de40158f7200523dac7b500291eae3d580148f9f07842ca85b310c622b43e7816b032622ac390874310c222dc40582f706ab0ee41aa435787720d5a2a3c5970a8d14162cc85048a0f166428344478b36111a20cc3df083110561ef841489070f8424145b18b2a16c22d6c5950b5916be2ca85aea01b079c8064fbf87823efa1fec3e307f94ac61df92b087b307ec1ec52b5840e4ad2948c5a125213f0e1e08fc284270814109527183ca49c212dc63d04b549963549264a4730f6c91c5237841648da3e4c3b90f911eb61ee87ac8917167c245522f878a48ba976c04f24510a7e1e2829e854b0f141524215840a085222ac5a308a909a6104826884db0824136426b841209aa2a8c59f0aa110861f384208daf082c36b444f8b46113a226c5a30899114e2d184528657) (ReplayFast.packedGroup 6 0x217c90e8416a1b7081c86d54419712504ca309440a8f30ae41668c74a8c32e2410383c3078a436aa20c3eb171250f4a308dfd1bca3594309824f11222094909862f0cfa3802726cb8904e650ec13a8e4c9ac300eca208d60a8ef1cdc8f5547583a607140b15473807e00e46b2547189c2058aa37c27304ea50ec71a546d80720fcc2e1807aa8d7389488b54698c7a1fd412d544584a200e4a2254678f861ebaa32c60924b950ee1e083c3078a09aca1d8268a8c71f043d75461a8c217e42fb8de0a8c33b143028dfca8bf2dbc15a8b74a8bb0f041e180fd05c5516ea2283f2a8b31a7c07f84d5092535bea2a83c3078a0bd46b754578502445aa27c3c3078a514ca2a8dd51adf39e411194570bb600fc1e083c5003e019c1388d6f1c5e0924a27827b222d515e1e183c5044951561e083c3078a0b7416d85dd004208aaa29c3c107863b34a0c8e5aa8a30244138544f8fce20ac448544d806e1abaa25c3c1077e445c17982ed04e63714a0b8eaea8930f041e28643013609c2a23d2132499511641687c300f9510e31d886ea88300dc01a8d9290672124419543f8ee2073426884e30aa950f61e183c50c4601cc115543b8bb6007c115543980d21032a1bc433035d50d61e083c32867042435482e29c570f041e28e2a80a7014c3059208a84706b43a7541f8be648f2a0cc6a105b9505e0d383aaa82b01445cc4e258fce20ac1f84e15835247b2707c04d2411382e309805d0809373630992a09b2f1a6c07b84809ad31da43bb871698df181c26e83fc9733181c7d14b89971250547054b899c4a373470a8c6f07860f141df82f305ce365c707814d1ad200dca0c8b991712508c15491169c5702441344e25a82e38ac712941f1b2d50c61e083c305ba0b6ca17c5d5285b006410a541fa82a0bdc7054e259c560f041e183bf18ba382c1758e0f283e0d3270ace251c56180c3008e149c4b505c712542b89d250a60289208a84f14640ae4e259c4a373270acdcd25163852712c5f91c49509630383fca8471f9c3e082b500fd50863b487770e21507e3b487770e2205443875417a82a382c0e981c507860efc98286091b2e085417480451c1e0d34386815c98df505c1e083c5077e328463782af17455076022941b8c120852a0ac3c107865052a0cc2491c49505e1e083c305aa382ca0ac2dd05b631742ea86a10032365c10a8e2b06163732a09c3c3078a50460338222a81f0e2444b540d87721c84439540b86fa0e24650540986ee049c36f82d506620c6c44b8801102d2b6ea048adb19ca11745714adb88be116456d540995ca339c22d8d08a80f00fc9b1c3ed26c6445aa02c209040e0a7aa01c79f0d0d500636e82d5066a0c623a2c7210e89097e01892eb04bd4ffe0ee8194a7fb1b0c365929ca7f707e423987a50cad4fe6097815ca7ef1d8c9fac7730d0d2cd62af871f0f0e07849bb839516694fce0f983d0a7e3016c01c807d07df170c1f753ef83061cbc2aa4b478f0e2d1a062c0c5018e00c29f6c7a103dd4e3e041938ea68b1e6c9a253eb82d61c841aa52a9873e4aa29f4c58327d132d60fd8cb4a7d31e6c1cf8754a7cf1e1c2af85b283df07bc2dd53e58f4215fc2dd53e387460f5a9f0c6df024e0c729efc2a326ca1d948fe53dd872e0e0c60d53db8ada06529ecd08104823e6a9ebc46f24214f5640688b4a7a718141f953d1a5c21d1a9e7c7a311112a1e1c18a869ebb3d74127824120d93d767c882431eb91fbe04882090fdd2c0e5818d0ea79b07840b68561265b4cb42d84b2b8abe15b459553cb8c921d1a9e4c1390a2d2bd638f8af496cf1b6c3824103820e040c0ed4b17962e2cb415f8b669aa70f040bb81da9a4705dc1b54d21823a0572581c45919d12bbe5778d53160a116c6914aef95de117c22e8d2095df2c0c22c8aeea78f18041f888950d7d0f6609383d89033203440c53a9a7520fc29e2c58f0ea94f0e0bb8fc2a7831a8436953bf82da159494053bd824e1b7c0de880706354eee067822105454ece08c811f00614ebe02080b6a6e3121428946a78d4e05f416d534f80b6087a3ffc66d0ffd4cf614e81d106591a9e3de86a705b94cde2ea9286a5df1904137441b8e3e1d12188c41b06211a9e3538554a5271dac91b8328975715a45d551d182620c9a41fc83f10cd34d616a87c899130b541aa4aff824e2bfa62ec0fd05b52f9609c851497574a4c9709270974304bc28a4b478b622cd6970874295ff16641dc86df05aa0c6c56cc8090ebd106e20d8b05016a2b6257ac78725dd2b6655982bf1535106e20d8d0e959f4bac1514ac787d20f9c2a947ff81a20a8a20dc2c5059602d45c243d98dbe0c6a188d33708361ccc1ec8b03160a2b6493c87a911124cf43688af50ade1af4089831115fe15c45d081510b750c46197871f252622bc3ff8345061e0c4454d8ac705aa083c8e88ace87b3106c6878cc519122cd41ec856f05962f521ecc7a9077e0f6439986d105962d1c2dd815117aa2e8635e811320652d1e16282cb077e0f6493c8571068a2f945d08b8518ba0e645d54b3583ba34d42b78b4716693226644933d8f5221aa98bc1270dbe49ca65cc17d03b532d63d485bc99631c8438f8cb099130b2c5f54c5d82d6077416a87c910221f4c0ca4b6b916606525a3c2b9058a32249d58c5c966b34d465a86bd022605ac39081931166))) (q (q (ReplayFast.packedGroup 6 0x1f9c59e4c958e1a4a1259ecca3167a367c25e84c11ce2325473e4b3d994632dc1798b3d1b7a0bd464a8dc8967b12ec2578dc91b722cf41738da2967b181401f870d0da21ccc6e2827b167932de6598d9b097a13047228c951ca1328e6598ca31b3632cc1798e2e99670a2c7154ca3994637141798e789947181401f827b19464e646594c9181ee3242659c605007e1f0488b82331b81328e13d82f30c0a00fc3e083f3105a1fa488b82331ce932561e083bf035a1d341d74c918d36120a633c8310fce319c72b8c7185e6369a633c8310fce319a636c7e705da396a634c2b90439319e17683051b3d2e6631d865490b7207c45148318fce37545cc883110b6364a59ec63b23d5216e1778ddc90631f9c6f08831173237746ec8dd50ee21da41e183bf05e238140a88df510b62cf41be82d506e2324464a84e70ea92cf66f08ddd05e238140a88df510b61dc41e08769038a073459e84d509ce15546fc85bb023a31a43aa8c6698d30f041df8389072a2ce2633ccb3196e15845a04b3d9bba0f041e283bf18e2328c1c38385167a305c05682b51595216e0248499093a12bc42d4b998fce37844188dd907820efc5cc83ab034e31a46c94b99906237645cc8d651b2600f46338c6c9acb2e6470085fd0f8205346b2947300b608dca2d4c69973231a444583c1077e31b471583ad1ba21ccc70085fd0c7609e432a4c6d91160f041df8273051638046e885fd0c7602d41d787330ca931a601e8c6790560fd47004b9998ce37c424c83c1077e2e646fc81ad075e1d3470284c11b2603fc8f64c67895612746c981511be920c61e083bf1062319c6348c6d1be212ac6c981a7075d31b66348c6707820efc5cc83af035a37e2634cc691ba9319e6ea8c6718d30b946ee4c679baa319c6f88b991bf21d341758e04973312f42578d931bea01245cc4c678952128c702874d1bf1216e6f88df901fe216a5ccc1a72409216e0d48120906337544188d930f820c541e083c3078a0efc17282eb1bba38140d383af07560a2c6e8829318ce31a419f86c718d920c61748dd48fcf1f9c41894311bc20f041e183c5077e0b6c62e82dd004e364c2f186a104e238146e8885b1b160ebc1d681ad173237e439b8e009b1738146f08d930ee20f043b483bf0e662e64a1183aa973309cc700863b15db2e64445865490b738146c983091bb920de1448e2a906320c430085fb1d9120c61e083c315da17f4a0c8f468fcf0b4c3f386050c06514a3f3c83110b61f9c41b830b17123d0a6bdc63b0ca135de0c38114906f0f041e1883705b935be9878480906f50d46da8b891b9212a42f188371b3600fc3e0822d04ea4d8a5ccc82b24712e261e083c328312bb6169945290b70f041e18c5c906f0f041e2945090630f041e18c5d0fce50d41e083c3106e36d441884a928323722418c03f07820f0c1e282db05ba009c2f182711062366a41bc7e7007e50d41e083c3078a0c2c16d82dd004e178c35082711ca23c842558831a732216a3f3c2d307820f0c62e9453061636aa3e0cb8928aa1f0441b8de5106217e41068b891cb635bca2747c19aee10bc5c487c104e650ec41b8dfd0f8209d46f247c1906e2e245768de5106217e46f68b99006e445c3ef87e70fc248843e092131af52e665cc8de51c4a00ec41b8b8907860f1473c8d8b1b8a019ca2e85dd045538964188ded1bca17e488b87e1242635826f6c837171250f46f64d7b8c260174317807b08ba100a5ccc8371bca2e246bb8d7b28920a045cc8e250c7637f2712c831106e2e24a1e88871bd937f6a2a8e2e9af720dc5c4943d1af637b6a2a8e5e9af720dc4188b89173235ec443863928aa398a6bdc2811bc92e665c4883715db515473348379bca20c42fc81fd106e2e64576804d085e10a42198d7b07ba184c6bb91170fbe1f8c3f09255242637b46b68ee91e0618e4168886f0e6e1a6c7888efb0c0e13449044ded95da379441b88310bf235dc88b87e1242635ec5cc842f1ac23c2a6bdcb99085210bc57688371bca20c42fc8b89287a3b8c76a8ed10cf618e4328888d0fd2445c12494131af535de41882431bc935b6309867b0c5d35863098d8e973320dc5c48b991ac235b4a098d769b1f1a0c3174d6d90622e24a1e8eb51bca17e4124911728c61f9a6b0cb99106e379441885f92492379441885f91c492e665c49413106e2e645c482732876379441885f907e235846b6827b1b15358641687e9171209cca1d88371bca20c42fc943d0492513471c827b28952e665c4946f1bc92bb66f282811c9920de6f28037007e00cc10682f51bda35846bb8b991b1d20c65c494131e7e37945c4883104e609eca2048319b0e51844188ec5243a20b43f48de5006e485a418cdfd171250f476f8d8700ba0fac21784291e0e3bcc21c88371c92022c4188416906f2e24a1d80b115d920c65c483c3078a20dc41884030c1e0892a30cde50bfe3cfaa20d43b1c9148766f2803707e1485e12091169bfb18ec31c8e4928923bca004c4390012487490b4deda8262e22576cec515da10a47794aed8ef62e24a1e81d7082211543b486871d8a3b7c6c3842f1e0e1a0421c80d715d937a6309862e910f17cc309867b0c5e221c3284de587820f145c483c3044a176c111801f04e25104a308dd100aa37f4a1e8de51bc210bc2148ded1bd2380431c84390116) (ReplayFast.packedGroup 6 0x3cac0a78d89007222446a18823105a488c3e18419001601f25efc4c109522f7c6e14d4588663512697c5a30b3e34542ce8d2d0ef21d9c78486851a5d35166a88e511e3635147a28f411a4a3bd43b787670b3e3cdc3a784a50a7a1cdc6994d519ce2394478d8d451e8a3d046928ef515761dbc3b3859d0eea167c795870f1cc6139479b874f0a7a1cdc6a8851f1a9939c67288f1b1a8a3d146928ef51e821dbc3b3859f09ae3cdc3a78e678a7a1cdc6834e639ca23c6c72fcabb03aa071c795815d1caf13e46a08ee09ca335147a283e30b42167c9328d271cee393617b8dc29c93124495980190baa48226a2cd451e3639162688e049a8b181c6a28f2b09ba35261fe8d491c734ae4717c70d25a9352630384dd2851350e1228d429a8b181c55d81d5038e146427c8ee11a8250ac0ae4d43a60a37fa6a0c5a10b4637e2697c4591a5d34f638892d48183168c2d08abb09f23b8495e8e2703fe349477a83df018134ae0ac83031d25349e2698e009a4b16842cf85a31a4a3c6c6938dc301fe125c2f1809381261082693c5a10b3e0f9c6928f1b24ca39dc07785a301263d04215842908423cdc76385d3097a17f401e83f3105a1f2c08a818d05e634ac7564d259a36392c55d859f0b46024c7a0842b0852108431d8f371d8e176c2e985e30bfa128c5af8d251b8603c401e83f3105a209c3e59255022a063475692871bfe0bfc13d830b1d2619547a2870d0e661b3a692cabb0b46167c2128429012610842ed8b5f08563cdc76384a31e8217f42f385e30ba6346c725863b0ef21d9c3428f0907ce1dbc0a78d89007249b441392551a4e349439987550caa09ec695d2871bfd349e2ce85a32766015456d80d5117534967a08d2516b61cdc36a8f4496b716742cf8b5b1a66158469b4d25834e02d436a925d1a4a37fa642c2b71909349675683071e89346e2cf85a30136190c2104d198e9a1642669c6a105c132be5818d0a993f140427f8443088249ca5efce011e3503063d58055081102fe05f80c10f552f6e44786be974b22743844b618b42167c6fe4b5f8b42168c79584f9080e3b825aec23127e12be60ea81c709ca135c0af4abb9a362be455d8e930ede1d9c2ce85a10b3e3cdc5ae8dc316c234ec5d28b5f0ace06346a38ead26624a1c17f8dfe974b16842cf859d16c234ec52b8af915762d746e18f370932061c0578ba51e1210bc2128f411d8e3bd401e85fd07e614f44168f1b0f96499408a80ef1ced2d8657c8abb16ba370c79b8b61030e2be424c859d0b4602bc5d28f0908ea10bc21286711e823b1c77a803d0bfa0fcc31c8823105a209c91187cb24aa045432680110abe10625b0caf915762d7495c8dc31e6e2d84749830305fe3d146ff86cb26652d7679b85a10b3e04745ae8bc99696158467b4b61979216842cf8b6096bb047479b8e930ede1d9c2ce85a10b3e34ec5af85671a8e2d74270874e96bb1d9c2ce85a1038e1dd438b8d45067e22246694af995761de43b3859d0b42167c64f8d1b1e6e2be469d8b5d1c023c6c29e84a31dea3b1c2118cae96bb370c95c84bf097a3d14a128ec695f33cdc3b787670b42167c2d18bdf0aba15ac5ed8d1916ba02bc57c845b1e1210bc7638755159a069c6e14d1b88621de43b38caf9e121a147178e44993f16846754aeb95d62b346e14aeb82a238045758f2a97bf16842cf855f0ad234925edc5a10b3e34ac2ae8d4096c335042b08b60979316842cf855f0ada2d7255dcafd15752e962ce85a30b422b7c67c845b19c12c56238868c95fb1de43b3868695f71c2c96785ac95d7127478d4acd898212ac7a28e051e352b160b688bc957716845ed8cfb1abe1d9c0e38afb158a0f5c1cc93e306de0e9456682cb1abe2bec56281c70ece0f5c1cc93e306de0e9456682b306960d143c880b115752b363c885a10b462f245d28b1517be11643e74ac58b422b141648bbc958b168465f4abb8ef207642d085930b3e168c5758af915762b1457e865b05464d5436e8219159a50043928ad895f716742d08c9f19a60b340588afa993f168c2ce85a11a36196c2cf8d3b0ece071c2c9834506960f5c1cc8c9f1a8a0dbc65786dd0f161c949ea8d3497b716742d08d2718a2350c15f8bda9a4f1dbc3b385a10b3e39246298d3d1c723c242188f411e6e0a042ae855f1bfe349c6a4933124b938e622b8e389c93168472482bf177939262d08c349c8b16742d08cf89c733c24717c5a10b4638bc2d08cfa9c5f11646704e2581fe125a700c5a10b3e3802702c69f2565380607f84909bfb0fa49324c698c5e31a403d4df980d210226f8c7870e8d161e3cd858703dd2d5e2af8b569bdb1cbc0c1836a9bcb11b49654ddd83e60d2c4444dd98b2a15a435a88b71bab4b3c3824dd189a20ff238cc7990e3137262fb84750ce20fb46e2d3a70c5d37062fb86ff1b7b08ec3184db5849e49326d3c0610439203640683549b47120400684049b3f1c9c2a84d9b8be635b49bf911682af055c0a281da9b2705e42ac44038c2601742014d8b863e08a26c3c615269d359618f82de996f1bb49e44ca384c205fc1b24c718f8208cc118814d1b0d2cf698783f2906320c43f38b3d19460bb46384ca39b3e0c1472b4b3d996e2cf441887e70932328a65bc8310fce32da59ec8310fce2cf465bce5b05e636aa633ce3505261f0259ecc671062)) (q (ReplayFast.packedGroup 6 0x3bf437b8cae84fb1cec21f83e10eea139c3b384db0e1e00143bc81d90b3a16840e385a308621a142808407081217443078069250e4e0414480eb15b63c347898ea104fa38fa280ced71dca3b9c76d867b0dee343a21fc7750e76139c3b384db0e1e06a42ad80050ef22d2c28084f91e6a3cbc21886851e0210fc33d86f31a1d10fe7978d5d000a1de43b3859d0b3e168c3428f010cf62d446738d091a0605b421f921496971de43b3859d0b42167c2d18cfd1696338467b8cf90f1a05b445e84570d0a0fd2756c63910dd321610085f328851cee3b787670e761d3c06087548e773ab43b381c7190a4c541eb873b260a3d2479e873d1d6539c601080b523d91cee76887370e7639c47584ed19e721ce47558e71851a069c1da4cbb85be0db2642cead000a1de43b78767038e073c34392ed190a39c479c828d051219f41eb8eab06d633741b88cba990b1de40ec8767038e167c6a7828d05120f5c3ac8c8519ad39c613985a10b3e39c433e86831cee3c341468289084a3ac47278ef71d6a08041ef83e924ca349c5758e7b1d961a441a885f728d139c62ce8d551ce2157408e8d389ce339c45b64eb59dee14f478e4ead9b7e371c75a8dcb0e6e1dbc3b3874f1d5a3b4476a85611dbe02bc6e380050ef21d9c343867d18c62c1c15e8bf09dbf371c00287790ece1a1c33e8b6c9dab371c00287790ece167c343867d1a9d3b466e380050ef21d9c2ce86870cfa3552763ce7516d93ad6a328ead9b7e371c00287790ede07643b381c7051a0a240588da90eaa1d6434383d70e7a19f466e8c8d056a2c1a266c4cd1c093a4e9d392a09cfb1cdc35f4e798c16013c7d14e778b42168c30a86131921398e7318b2e9ceb353c738c5611aa9398e2ce859f18b6158462b4e5f8c7648f2319c6bf0c9218ca72bcd411bcd394630a805b047a087213ec6930e7209f221bc5f9086d39362fc91169a3306ac2ce859f09ce3462725c1511bb539262678e009c7318543098e259b9e4af46f34dff8b42168c30a86131b32370e95e8dae9b472d4c2b08d0a9b13167c2d1843919c5357e2d0859f098a39226a2c0192411350e2d0859f0a3e33da674cce90df21bdc7474ce99e6a1bfc74b45ab8b3a167c6828d0b19e6158408e8b528b5308f49f845438b9617146d145418bee092431844fd8b42168c30a861309f7385c95e8eb6888716742d085930b3e168c6748d0b1a0a33f422184410b5616a42a1854109fa13ec9394d2f80ba184c2fb859d0b46372406a946c9a5716842d18e21257a3b6a692c2490f5d324671492bd1dc92d7e2d085a31c5a4af47734aeb8b42167c7124acd8b4233f255dc5a10b4618543098a1b9c464af476e405580aa16842d184089423056474148498c0e0ff471c48478a7a324241cd2130c591f5e350865581fa0b822a2d1f91cf5132618f91f888fb1c0444e887487eb16742d08cf908b233ea009c69b0901004642787d6800f132470040059a4a3bd47a086391a8a3b1c0038f3700263c6c29e84a3000611f47a2869309060044002841924860fd223ec47d0a8a37fa001c639108e212441c88290832000c1fa447d88fa4c146e1454588fa370c6a28ec7000e3cdc0098f1b0946349477a853d1e8217f431c803f07ea208c4139223108a495420c8c91011639dc72586a101fa0b841ac8ead0e7a0a1432a447d9a8a3b1c0038f3700263c6c2518d251dea14f47a08639007a03c41fa8823105a488c42287cb083232442418115011639dc3488693030e06347258f451d5a0a2c1ac946507560b746ff834505fe3a4a009c0071e6e3d046a28ec70b42167c1f492651cee004c6e1803d097a03bc1fa882d0f9604540c682f705e63ab47a28dff01830a34a3240138b42167c1f492651cee001c79b8f411a8a3b1c2fe8d251dea18e4700811909aa126424b8f450baa1cdc1f6882724aa195417a8273270237fa003cacd000e3c6c2678d2f1b85001e6928ef5000e004c5758823159a3d046a28ec70bfa18e41ef8abb0182370c26d84e71e8a1a4c437860f16bd03066928ef5000e022c7258087159a030426c8f4505ee0c241858e771d5a37fc1468359250e105e2e9826e8183043472f4007959a07540e380071b8634bc78d841709b23cac060815c882f2bac41687cb1a8a3b1c0038dc3007a2b3424c8abb1a4a3bd47a086391046488c20c8d2f1e3611f408a8545082e156c1ef8d5f0b3a3d1427885190a6a34ac6c48d431dc2140402e8443002a284450d878d2429350e2d085a3257a1024713805503fe0052697cacd0b42167c1f49265099a39dc17b8f448183395c55d40079a4a3bd47a086391a8a3b1c57588232446106456685fd07be2aec26784db1e363cac23e847b09f203047708007007221bc6c4860f17bf01a49354aeb959a12647a08d451d8e17f41f64acd8b42167c2188f09159a34bc5758bdf1e360fa49328e051c0239dc7268f4497bf3d046a28ec70bfa2aec23e847b17be36246a18d5190460fb26a1cf411a8a3b1c2fe8d251dea18e41ef85a10b46488c20b84391dc24af40348e2724d607fc307886e97bf3d046a28ec70bfa349477a863907be16842d180391122208c911841708723b8495e8e2703fe016c3d54aeb959a349477a85a30826337a566cf411a8a3b1c2fe8d251dea18e455d8aeb159a2f7c7498dc31e8a380478d8479093a) (ReplayFast.packedGroup 6 0x38fc76e8ed30a7a2f8a29fcd4100fe3864a0e8de700ce015c2ee877d03b20bcc17f80591b860c7c27ec2dd09630d64150407f9a8201fc6f38b5f0616386402b85dd07be0bd418080591b860c7c36b407f80ae1744999405797be01fc02c8ef31b86015c6f3873b283a0c0c5af405780fe01647798dc317be386400885f9048e015c18082f907be2d7c74e80fd0962069c75b91ed007e138469586ff275112c63b387751a7a181c2748717278101fe5ef8e1900ce07543ba82d300fe0ca4114407f97be3b7c03f8de7283a0bdc5af407f85e63b7a008c60f0c2a184c0088d7d17be01fc1ef84b100b217240a68dc28963183c30a8613002235f45ef807f0e7636741ef85c11de6370c78482471e160be45af849909d23a743eb84fd06b239dc71d827b280d01fe30a8613002235f43078e1900ae3674999941d0baa2d7c181830905ee370c03f805880af0bcc17f80591dd2370a008c0110a32015c124853f1b39015e30a861300ae016400884b10b8218446ce82f305ea0f7c5af8e77282a13f4313c281280d184628c853f80ee07540e3853f0e75172617382e91de9015e008851900ee07540e3805702c5171e01082de80af004428c807703aa071c02b853f821a057203fc77903b2386474e831f05be0b7401083590eb208aa02bc6130c2a183c1ef805716be47e418f8ee080af1cec6ce80371cee004425885c10b8e172437b8057114a13f414091170fca223c73e8ed480af17042e3882d105220943f4888f242618cc88b40118c2618546958e391df6184c30a805716be38e46958f0709fa00e46ad86110b82171c30785c50b26130418582f707e63674411882d104e21143e587c324aa01645b08e3f01e2120408a848302da0044313807f002e48a413986511ced01fe9358d8b1c3101662d085a31da1015e30a86131a56015c2638e3f09b22aec2e384991c7205446ff80f11e0e13f401c85c107e6208c42284830a7e120441687c30f961c346ad86110b3a164c08a8187002218a46d140578c2618546958e3902a237fc3868f0709fa00e46ad86110b82171c2e285931c0a1b4471f8733095603c41f98823105a209c42287cb0f8649542408483022a05b400882490c4e3674304925d04e6193c73b401180fe01f40ee805900ae00442834e398c26185469581d50b421dd42d18dc31e122d7c71c873b07be367427082e71e164af41958f11a3f2383271cc0771c713c1e03b86130c2a183c6e38f071b863c245af84dd1c723c2e309873b07be367417382f91cc2362474e4f0986020c0c77a4f079df6183c6e386130c2a3c245af84dd0e1a181c36986a11cc20bcc7834f0986163c1e9458d9c9e0713042558b5f1c0a38fa6adc5a10b46356c95e8d589df705441ef4ef58e763672779cd411c323ba60338d8a9dc71b1c1da4ee19b8e386276fc14d07bd3b6e41392550c9912c63098615093212c45af8e051db638fc24e84fc8963184c30a849f096212e471f8abb1c920f7a76dc4990c2618547028e3f09363b562198aba9da3398495e8e0c9c7f16842d18e1f257a3b6271cc10d257134f626e87670eea509469e4d7d8b42168c6be92bd1ad5371e2d085a3080d370e2d085a31d0a4af47084dbf8b3a167c5bf8b810ac22c223ddd20b0f7536ce11982491ad536762d085a31c713666048826c9b1f1f6c27081511d160b9c17c8e6b1d46362607e8d5d834e47b269fcf011b123b6a68fc1d50eea47e40a6832a958b128c5624aef95de0b9c17c8e5895df3a041768e54958b126c7604a359a2a15a468f48718a7a362241cc4f91a7d1f6e26a8e008de7090c00243df87be371a2e7c5f90486363a1efc0050e7636542fc8a351072372c1ef8db11a3610a46ce842b1b5a09ec6df803f28ed0f7e39d8d9503fa28d441c8dcb0de600146ff85f907be1f6c41585cf1b6610bc6d687b1807e0fc22e7ca351bfe372c37983df0b9e495443892130cf618b432687b10e6e36b42198dbe907328d441c40938b3e168c0494a358c7218ec6d88d1b1b3920e6002873b1b2a20e46db8e0509a212646d682810bf248fc1f648398e76365400287790ece167c41c8dad086636fc2148db10a7a10bc3428db30cf6340a41cc5f9007e0fc441687e90486515a39dc04b283609f46e5827d0de600142fa8dff0e761de43b3842b086610c46d88dad1b8e1a146d983df0c7219ec51a88710f6220e251ac5a10b4607fc51a8d990872370a3d8c5cf0fb64954415864d0d6a0fb2379c5a10b3e1a4c34a8db71bfa368213ec0050e761bcc13e804b0ef21d9c2ce87750b4610c434287b10e222b1474a8f0d1e921be457780b124511ec600284310ef21d9c342842b0de606a4724804b0b3a16842cf85a32706139c09082730162164401080fd0e6610243d84ac5800a1cec21886f304fa1de43b3868503521dd43888caf0ece1dd4388873b0ab60014674859d0b3e343c5a98d0b1a0a19e433d8ac4995f136c96a46f38be617dc2198eca84fb1cec0d48e49009600143bc87670b3a16842cf85a304fa16440908733085610c4013802101fa053434284090de64ee413987b18b3a168c28083e115b63c347758e691dae18e4101869b0c261ec2379c1d9038e03aa280c5a31e3a3bf47768ed90cf610fe21c8ce684fb1cec72480050ef21d9c2ce87750b46136c273870f08621a1413e8f231e2e)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc41687c3001e105471680890d22017c37886d30c12373c17f8e1102b235ac6d987ae80bf02fc70b85f70972014c04484151c5a003c6a283f3104a484c02f8e1f001a38842d0859f1b9a10f4694847b1a6110f60ea87750e1a38441958333192d022625c80bf1c2e35142fb83f31a86003c41687cb0b3a167c08a8187011210f42c88e22887b1ccc25c80bf1c2e35142fb83f310461054716882724aa022471184430e9a386c7098e2907220b42044c415011238b220ac4b900a602fc70b8d450bee0fcc41392551052223c41687c300be387c0068e210d260c0c21e8e110e66105435f8e1b02b235ac71487af0c7218ac326443d80be387c05f8e170bee003c34984b91a8a0fcc41188451a86120c41687cb0b3a167c20a8e1b0a7a388c6bb8590882b12e402980bf1c2e35142fb83f3087a208a007ce2900be387c25c8053017e385c6a285f707e6208c0068e21082a388c26c8e2d0d26110c70d922107ba004431c886f001e217c21c84311c39110e029843d87ba004468d8e09190a38a220ac0bf00be04342ad84f3011312e402980bf1c2e35142fb83f3104e495441687cb10462114911805f1c3e350c6ac8593087a386c29e847f0906172c34c8419082a022471481150316327c33c87350c9910f625c80bf1c2e35142fb83f3104e49544129213002210940498e1d1c5218d42e985e30cf6193431687330de21b3a05fc42f00be387c0068e21017e135c71180531c3a21c45ec40bf8972014c2d1842f1c3a10a470d843919bd017e0068e210b42167c1f492651c1a017c26384ca80bf16842cf83e924ca383470284ca801b014c0ea81c70a32003470b805f021a110c0ae405f8b42168c1ef8d270852387c70d84f919c210e42178e1c801b014c28c80110ece1dd42fb8d45001a1cec1ef8dcf03fa017c70f8e011c92135424c8e230e1e2b342d5405f87ba13e424e83f3104648844228543080a21bc02e86930d3635ac7168d1f1c1900366a285f700a635641ee80110b3a16842c985a309720fcc411882d1052488442287cb10a600347118d431a76387c27c848108fe281c6708cf9080a1a5c39180bf00be045494d86fd02da07840de87b910ee218421e85b29a7716842cf83e924ca133469d4d438b42167c07880ef1c3e37f4706400d9a8a014c2fb84b907e620b43e58823244200442ce85a10b3e350c67b8cf9080a158400681149a87156c6a280530bee12e41f9882d0f9604341f585190b42167c27c8e1f07d249946a18e0d09ea356c0c68e1305e603046e74d5b81de04526a2c03d007e1cec6e74d438b42167c1f492651c02381470684cb07bd34ee70684cb85ee38b2221c0470972132c2218bd98852386a265c0530a321d9c2d0877517b21c3c5668cf319fa132c27c8e1e97b3181c27192088887014c6ac8e2308862f6471644438a321d9c3ba86ad0dee1c3c2214bd98852386c2d0859f0866181c7118dd11c4a387a566ce2d0dee3882258c767038e019c18f8d8b069a177416e83d7063e1df40ec84b094231df40ec830b060a0bfc1798a111c5a3acc74b8e7f09fb019c18f8d8b0bba13f2508c2ff159a31bc5084acd85e60bfc1828d5b159a385c74d8e831cba1a846a14acd821a07540e3815f0c0e011c904805305e60c142d0859f0b4613442718d3b0d422b347098eab1d46019c18f8d8b09f20b7c2ed802708423a7c121853d17b1350e3bc81d900ce351269dce731cd613e469d84291cc934ee2d0859f1c312b3627184d100a616742d0859f1bfe0c7c1a48e1f1c4613e42148e1b0a7a2b346a18d3a9bff10a427184d100a616842cf8dff1c3e388c70d8e2589f2386629e8cf69bff1a8416e835905be00843be81d90541356e17982ff060a1de40ec8e8f1c423a9c73780670d42351618f822305ba0d643ac44b980a6126425c8d451ab6381418282ff1c323afc7418dff094205647604e198932381425b84bd09563c5c78c8ea3192a3a2a6ffc4991c0a00ec2fc8ebf1af23a6c25384a104924abc7618ec10de24a126adcd450972356c1858ece9ab7351425c810d0b42167c26092c107d249941798e7e9a8b12e46a28d5b1bfe378c2608e069bff126408685a10b3e38642608dff2581386624c85a10b3e3afc6ffc491285e4aca6cec5d50429356e6a284991c0a34f46f94d45897212ac2568de31d9e34f630487e58096085225cc4b9093217549598607086634f225cc4330fca126425c810d109234f669e8f3d095a3c6269ec4bf094e3c8a3f2c4990b42167c6a28490897312643f28e0519223cf425c8f26992312fc2598f348fcb1f9455dc4b3094e3c5a3f2cf1909423c9a307c0350f5d014e02985f30c1d18a6086805783aa071ca1340538c5218cc94584fb07b6014c24c805680a718a4319873b0fca014c78184fa8fcb18a4319805309f60f6c02bc0571afa22944129213002236d430746338b42168c712462980ae35f4008860f0c2300dc2fc8db50502220c3f484368c1f16842d18c908b9307540e3815c89f716842d184fa8b83069c29fc0fd024101fe2048017241101662638e0480af350402b8ed701ca350402b8ed70b3a168c57e847480af350402b8e9d1c3201fca0e8de700b2132618283de80b30bb417c80590992370a02bcd410d061d9c22b87790d1a01fc02b85db0b3e50746f382430a7e0f7c3ed8d190126) (ReplayFast.packedGroup 6 0xb346104a0789761304817421d8c2a0872438c87105e60c2c8954871a03e0bd47f1484990920bd4179901490933f8418591249087210c89e830b1fcd210e17a82f3206d1f7e85191ef04511cd62d180cb03b51c8e2b085b08113147c04446fd85aa0c3a357c3a527191a5e05e845d0cb6111a33cc1fb0f5216ea326c09104dd173e3b2876d0e9d16be3cb870e8b5707c4455938f0b3e32e2293c7a31bb914060f683d4899705b41fa44b18a36229c9ce85ae88c307840c9441583ca116c9f343f583c2065207bc1df26f502263c68b6680b33be468d8e52802716742cf8d01169a15b4683400f86160bdc6eb4007801e39140298433000e10a43bc87670b42168c217868500263c1478c8ef11e7219ec21c84f91a39004e00987790ece1a141ff85a10b46140427c853d19c20fd477540138b42167c00984f919ed004e3bc87670d0a16742cf8f1d1dfa19ec2d38d4a800f001c00784331e4e10a47778e451e2e14f402983ff08523bbc2178d3e801f001c02983dd002201642fb800f0e760f7c3ed8089002637dc7978f171cde07f401f869b256e18d431c80931ddd004e044800f07be1f6c00380590e760f7c02983dd0026053420a8dd71be612c427c869b01ee12746b744158e7617dc01f83f1104620b441288450f86484c23084151a4a36046b884f91b2d105637883df095e105428e81a9169512c66b38df3093a2292230c5f700223734316867d0995105624e84af1e31022600783df0fb6001c029873b00b200348fc831f00271dd43b387170bee004c6fb8f2f1e2e3a3c01f8247082a3c04044926c882b00442ce85a308623c9c5628d2f1b9203946c140138b42167c00984150dfe3a2c27c8425086233dc743853d1d2110562ce85a119fa342c27c851b0b5610c478c40138ef21d9c2ce85a10b461a1400986ff19fa342c58184f91df9004e3bc87670d0a16847458e951d1213e433d8cfa801f016400384150962004ca0e8b61097217dc01e83f3104a484c4148853021a0034029800f03aa071c34b40138962193420a8059097217dc01e83f3104a484c230941d0025118600882f30b9e39a2009c05309621934006841500ce016425c85f7007a0fcc41288431052214c41188450b3a37bc6eb80ef002613343088dfb0032169c04285271782035431584608963105400384b11cde0bcca0e8df68963003420a806700b212e400380530bee00f41f988252426208c90f859f0b461a84a0e8df703fa0bfc1828e8f1d4e12c418f8d8b0de2088c16f82dd0bb63734148802706b210841078e4310f63bba326c41500b212e400380530bee00f41f98825242620a44298823108a043400681d5038e507433c864d16c2003c34bc6f10962057a007cdcd2536003a33cd41d00ce03bc009861100321142326c0110b3a168c6eb824301ca3722009c2f31be613e40094627979a147c5e846118b42167c2e0c69f092d150e3508d64882b043400385c880b3001c0ea81c700b204340ae8059283a28446f14059800e3b04029873b07be378c3ed8ebf09f201642738ec30b3a16842cf8cf919ee169c29e8ebb084a3ae202cc5f91d82014c2ce85a100b235e4124803719f233ac29092ae80b33b043b385a10eea053438b8e830dfe33f2003c00708fe0164765405f8d421b3a02cc0071a7a11fc6f185f903fa016475f805f001a014c1ee8011082a3aec2a180f100760a0488b87df0b8238dc2128eb901161eac02e8a111af1170601d80591d7e0a0488b87df03fa346c75c863910de1a4434d8e5d0b82172e1828e9a8b830d6416e831f05fe3a0a2a1c01107be053c3088d78882b001c69e847f1bc6017c029854307be0544741841500123ae468d80931c6e18d413d8886882b366c13d828505ce38dc74d84151cb9150e0038d3d08fe378c029805f00760a046cd447f89ba181c6a44443a8520f7a02fc00700be4a2ca0e824f1af1017e003844300be043423f82431bc5132e70182491b19017e1ef815100bd11fe26e88488887091c1288de318de359a20ac3590fad003e1218df2800f01640078007097200f420a85f707e620949098011049a18bc33e8f1c882b003c003803d09720164745841502b2360220ac5f707e6209490980111b6a3c72003c73b07be001c6c78df2801f003c69e841507be05442708e031d2a0b9c17c8e7b1b123ac220acd3d001e10541218e02882b014c00885f7007a12e41f98825242618c4378800d1c060bfc17986af1d2a39ec2588d8c801f34f4007815107be00f42fb84b907e620b43e580f1082a0dbc221811488f721bc31a809288871de43b38687007a17dc1f98825242619f428c80110b3a167c3168d091a0610f63c693cc882b05441ef870d0ece071c1eb80bf001a0c7c1a640bf817e375c1828e58817f0bcc1778dde801f003c126805f849e090c6b9941d1bb5003e2fb8011001e1cec25c80be801f014c2fb8011001e017c1ef80bf807a0fcca238824811320949098d6c80bf17dc02f83ed105a1f0c0a78d6700721eba02fc5f70c4d003e24c84b909460f7c024800f00be3a4417382f91ce61704755405f809234640d4853f15dd003e0248ddb1bf634640d48ddf02420b9407e8dd6801b0034710800f0e760f7c6e7805f1c5a0c040a88e1080bf07543ba81511c220cac1738f10801f00347108053097202fc70b85f71a8a)) (q (ReplayFast.packedGroup 6 0x182c3b987650e2209e4141867d07a638641268bb517de0ce437c8b9f21f604b45f1832a9c3309e4141867d0ba617c48a090f301222f8c13690c5052208e40004dd18cfa1d941e98c2b1ba2182470c906717730e245dc8c629c3309345c14e0d856a2ffa6e8c67d0eca0f4c615876d0ee61d443888c6318c237441e487391c1a41c26e8c6b7067e452a0bbc76501460f4c2e981771ba2181c304908d210241bc13b824d07924154048826d05220a5c8248bb50d060b1484e87bb151e03947b44dd182ee028c3b2876d0ea20f4c6e88cdd058638461c98cc69ba31dcc3b2871107a646448a486f9049a2ede5f782c3176d05de3b280a307a605dc840906f07923082329cc21071230fa0bbc7730eca1824388876d0ea20f4c6e8865302ee2ddc11c824d219505de30487730eca1c446e8876d0ea2175c5f1836b02fe05ec0bb824d049e3e4c02293928ca7194c708862b059230b2708cb75170e0ddc5b94dd1a322452437c824d1709348e4008dfe8f7700e402d8e510f7601ea0bbcb871a462dcc0df817707ae3872691c37707062dd497a8b08983b1a0c61d4b0f80d2102a000c6150001028e0518b0f0426222c14186831c222ee63b687650eaa163c710488b8d06174c2f8888b04f241345f18091207e09b430a823905222ee483980018c5e21e4440920b105600041f84bb9886610a45dc488b8d0617445c18239049e40fc7af8be326964134148863b283e2214445921f105648ac43d9077085249b48394b0f8d061d945879081183a09dc82a8be3209208e46e6839116313076840876d0eca2e0c11c824f2092348c60e86c50ea12c3e341876d0eca18243a88b0f19ba1db43b286090ea22e0c3298239049e388c2ea85d30eda2f8c6e8836b063e041416f4b0f8d0638645e140a3961e028a66ec39307220e145b692f519b938963368acc9c2737141f84e0d8eda1d9430487511c1937662258acc961f2c3c7094be38ba617446ec4b0f8ba61db43b28431084a1d541098bb9050609dc82a809104da0a5c82482391b9a2c3c5f8839716312c3e16182c5161e0f5c0fb8a9d072e2a025dcc76d0eca1d5483e90810cfa09e482680910c9a09b414b903f047237345f88b190ace4d445f14b0f97720e5c5874e23a4ce3df2710cb2f070e387e9788c2a983b174c2e88f6900ce4d2c6c582971ba2418c82a8351183618ac60e4d238ba617443b28f6900ce4d2c6c582971ba2418c82a86531a460d441648c129c33093c9338f9a9c271db43b284310eaa384c70c82131c3e19f45c18c6304721cf48224e1fa09242bc11c8dcd170e2c2470e856d24f22e0270ecb8716120e3c5ba4e198426420481f867d04722e0a709c76d0eca10c43aa85d50ba617447098e191ba2171e18f85c71b1538663298e191a46386e1648c209c3337345c38b7307062c22709c76d0eca1de4709867d1706093c1098f5f117e039455883451c2f0b1c6154e1384264202708c7651c1b318c3298389072a30ac8fe8b2e9bff2264382465398c6306c329837725ea30aa634c05b104620b4412920b0f86484c6344ddda74e363a6ecc297044e007c1364dd18eda0d9c1b48297012e09b2691c3d725ea194c16581f715062a8c1c18ab48147348c0518dd11bb20a0c10990789ba3348c6e88b830cfa3766109909c9ba308e486f9041219a19f43048c630e724382691c76d0eca1d443aa8d590d8a18242ad858f0b0615e484e90790cfa0a0c5978c571896318462d816d0f1a044c45e40a38ba617443b6876501460894113831f003e09b46ec83671ba22fe414dc2b31875028e2e8876d0ef21d9414b829b01460d9c1b58d23063e362c0df808f117e005c07580b681470a5c6ec87651ba2093c051804b00823d82051c765052e37646e8824f01463774329867d24524272329cb2f27ba318a051ce09052e376414d85d70ef61de40518ddd0ca637fa704c5d50ba20c7c6c5802105c537fe7048dff1f0138263bd877900ce00c40a98129020605cc0854dff9f4a3e2433e83511835377691490789ba337346e84dd99bb20a0c13b91029bb345dc13c90f69ba32c245c18b8716e619f41c191769b9b02bc96c92f5176a2a3c1628b749b9317dc9d445318a624f9212fd40504bd37062cc93bc85b317a416c44b18aba12c26dac5fb1cf92d2e3c18b4a9b1f17cc6da4af58abe2bd26c4c605280d361e3c293ca9aef07849ed4d298a3e46723e7c37d0f9d22fea0988be9a3b34c469444b5896a3472391c1e10e45132e2b084ca9adf17dc97e471987821c626b6c6151b81356e2fe82d08fd717cc3f54d598b124cc22a3c5650a8d22de2ca88b68f6318143d84d4b8f4e222221bc037086d352611e8d869a8b0e0c9f54d438e524fa2598c1fb166134fe0f09376914b0f6c452487b840221ea410c795104109f6086827c9a7700347134d3185620aac4994d2f9a5e0aa415789329a5f2514153896e9a53233c15388d29a4b17dc4484d218c164a1a68fcf5d047e09347b34d1d8c020fca670d36504d132e607c812097cb1bb45f24c9f83da4f8a5a5c5211bb115de2bb8b4a97b31b7418d4bcd812202343ac483f8b6620fc2234b4b890a2d2a570cd0115c2116c6714b4b82f21552581c1e91a412b3630d840a826f1dec3b985a1026e145403681da8497092c7ae4ac5958a3f941768fc0958b0c14177905e9423) (ReplayFast.packedGroup 6 0x1d3c16e843110e1416e0ee90350ada34fc179932f10ca06d44028bd8a06b15b469f924f03310d1e7dd88910ba60e6c0d3864d068e0a0413a8fdb061644321a3cfbb034e22441cd83a7079a0cbc70b866d0baa19645bc8f411ba22dcc2cd87850e420d1c38e83450d6e1e145b982dd16e21b7416a940d227e2264295c67d0e050d1e5b9832f0baa1d9432c834705ba2dc44388aff16fa11d429588ac9f7722443b292f09e832a2422e8b789c87418c5bb4a8195020afc7214a8195020b145844e178a1a3d045c18ab105622ffa448c40f11222e0c70b8ab08f9f1e1c3e74f918816033c14e4e25a1f601cc71240a381461d9493f912a9edf093411a90469ec33c1c9124a95858a0afc54a4f2180de08a266dccdb1f2208e47b74cdb849e08dc8644bb7976e0aec15f8cda9907424c7dd82f720b52f4e0478f5c915b11d421885ba8f7719341cd922c881b494419640a381461eec790840d22563cac827440d8f7610349338f21081e1434336852702b222b2286c50d058a0ab415f8a8a915b11d433c85830afe10b47b0440f881e22b416182c5151d10362e980a30f7640d48958f2b079a174433780cb0082175c3bd87790ee605645e9814101021cd404784290062113c081929108192f4e0518f210f7640d489585d30ba23cac33783cd019601049338f1b0bae1dec3b687790eca18340a0814d01021cd40d0808f0062040c0bd83b31ab21d347dc8c83054e2f4a895cc791e4140d605187bb24ce3c6c79085d3081e1434336903515b644960ac8164a06b3d0c81a809107364eba837c5790e9d2e4e5c982c3055a0afc5c6504f9e4e3d665e182a718fd3c9e15682bf171d31e68798f26976b060c1b647bb8f76084c79085d3176a366463c8bc2976b028c790821320de1eec79383cd1daa037c3bd8779176a31e45f180911e0e076c2eb80ab240131e67ac824f209e42ca5dac7bb17852e4e63c8bb505522e4a87dc073044d43de9898f569e4f2f0c15d8cc28f7741bc1098f2101460afc1568b8f1e3643cc21787ba864701bc19147bb857e0ab406a85d31e4e222c326839d178e19248598f6920921eec8464f279e360afc2f885d117c6112c7938f58a1e70afc1618baca1bf3d8c11b9042a0df3c8486f906f15c9437e79082bd20de2f0a865d0a904f24142847cfc50cfa3f1a829d0a70cfa42a2793d0531e4e4232837c2bf20c70b1454850538cfa413e13c9052a06b19347a14fe38ffa200a774c0cd1dd13d667b482791eb13d0e84e8279209d1c261e5885b0e11375635b8dd50b693c1e0e58f0705392af60c18179076514362868a99054e2af2286c2ab057a2e4a038cf430a1a01c263cc2bb054e31e2711cae5057a2f0a207ce23115a2a62038c66d0ef61de4207925f003e01c27f0cfe31fc13d1e16a8bd89e8719b47a1450d8cda1dec3bc850d159a007c0678f46a03b11a4768501ba022281c81b4fe38d061a0481a4fe1a03a19f480d4c5395fe314a7d8c7830d6e1c12795c3cd01923d147954fa5a14e08e48214f219e4230ea7d1c42f0c193e4e21780ea9f130d643264f81a0963ec47b3c2f720753d86368860c9ebb068405b4f419e820acc1658a9e9dab174c2e88ed480e301c47a3d36524b60a727a1cacd080e007c067813726ca0d7414e4f2184263d0c7904f2b8ef61de4445814103b6025c7954f458eda1de43b28345117d3cae795888a9e873c6c0728f109e43084c7904b6f85262dba191c32304513c8678d8f111e4219f47b385d116ee08dc823844b211e017421780d50be222ec8454f4195120ae45b74f1b9e821a0478d4f41a1661a0c84e4f3fa6622dea79bc1590282145273ec1e71cf9112e225807308153cae1ae93649e4f38a48484f21a1663da41278b769e3719f484d4f1196ee0b2c5534f0b8a5a2e8270dce1b16ed3c2623792689da307e42e985d124d23b42783c35d012e4d92781c35d04dd3c063bd877905be0b741ad810103b53bd62bf86789de707449008ee981220a72770c6b90d6e2aa46ac8dd08e3b4ed4559464f8dba1c120c7c1b5031d18de3b687650f061e346318c5b0b061d3a06dc0bd01b5111e31b80bd0cfa035c22386131b1e21e443e886f24aa1c743274ed78eda1d9435c86b7189635646314ed5a4223b4607580cb0cdd3ade06492f69d234034434c869104139f63ca937d104101ee956807a9cef07dc4444e3f985a0b245c24e2980ba170a632c72525310c461888c649c4f313c35b8c4c9c3f2fe415b8c20977302bc1da4177849e4a52051c0a302ee1d94713860920fe0a0c7148e1f0c122ee483f4e299c4e38fc304907f05061db43b28c431c521d52721c2cb150538fe304907f0e7a42b43048e298d0210c484d4e278426389c85a87391c5138ee36e8708974b1b745d24e398dba3042714c2830eda1d943a88c3e9c4f084c83f45c38072170a711c2c1057a2ed2621cb871ba20b249378c2e9423116c621489194222a941648a888b8701ec2e188909c434b3c2da4e19a1de08dc7d74dd1970e0b2c55a4177814605dc30490b29117032414e41778146463485992ed23d20c2481a40a38ba61d9405183d302ee19f46e8828304f23864303860920e6419c8268091049a09b41488297207e2ed496c82c111161eec83c80e51ebd38660bb80a31ba20a0c33e87650ee61c4470c908320ce1be41268bee9c33))) (q (q (ReplayFast.packedGroup 6 0x19648fe809d014e068460d81990e4219bc39a81352406314c60641ef82e61d940c781f707ae07bc1d381970566174c2e8877b0eda1de40558d5907ea19bc58f8bfb0196119c0898cb91fc10fd60f7876d0eca35640c780ab014205cc0fb83d7073a0e9c73b80a3032e0904121877b0ef203249b28cb91c123cac31b8f52859f07dc76a842f08623eac7cf84bd1ea507be0cb82b317f2028c0c78173032e02bc3b281f707ae0dbc120822d04861db40f783cb1daa115c2188425036e0b3c62f8c590f2207842b0932509950f2e3b281f7068f0f5c7958e76836f1d940fb83d707661db476a8431084a06dc1678c550ace3eaa167cabd0aad07be051818f02e6065c057876503ee0f5c1d98e77048208b41218b1716663cac0dbc76503ee39dc2e8876d1daa10c421281b7068e155c5958f78836f060c5958faa833307dc3b28e7701920d1c9ef41738146065c11f818f02e6386c61580af165e06649b48c628333077c3b28789071e0f2c40e87d32642156c2b8819502da315a0b9c0a3032e063c61d82c91c3e30a40db836f17720b3c06485d70ba21dec3bc81eb013a029c0d083a103b605cc0cc41b78592387c3368c2308b208b4121823f03de30bc05781b716490b3e59281e11c3e19b461184590f2203242eb877b0eda1de43b280a101563564612856b0b66218c0f892012496076c0b383f483df387c3368c2308b21e443b687650ea21d5435686cb0d8a156c6128e3f0a422bea0dbc3951a7e218c9258861107a1db432c8d77099606dc0b3816b184e11146098ded08222f8c2ab84312199065e0c78765032e39dc70d8b8283333c849b24197831e028c43480af161207bc5c0819726d22e1a0cbc765078e2e0c06a85d30be217440cb91170fc61fe416782910cde40742349124832f4c8c0fb83d706de0cbc01d834b170a14ac0cb81b1033114ae35b87850fa21f4c44e88b1254a1d1c3ae852a83df063c43480a3015e2c243b281f707ae0dbc3b681e10fc20e745b9816b06962e1454083f52496218c45b81ee95031db43b2855b0ad63cfa3f0cb090eca07dc1eb836f078e2e0c06a85d70ba617c42e8877b07662e1c3f0866f0196119c05080ab01d648043fbc73502f64e3a3f0c1e1052219b41678b790fee11643f09035115b00ec88b4869865e2e0c0c7876516ea387c3c9866d16f221a41b788ad076a2c240ef83cb103a20bc3e98a9308b216cc540856b0d962dea456c0c90bae17443bd877903d6068405383471de6076a434cb8316ea1e4c197818f0eca22b458481df070e0f2c40e882f0fa62a4c5ba8b0903be387c3368b790f261db43b2845910d216cc2ad875495272e0499085710ab64cac5bf4a8188b216cc69f855b0b9e2e1a456c7651b9905ce3bd8779026a354c0ed936502e60884018486996122dd46218e1d10d234fa38ec6b71a7e4b3c381463785e63e2a261cad928010f3608992dc862311dc26141ef9ab22dea0c7c8910eca49fc0518e1711220cbc7dd836f079a3e8c0f78243045a0c443568637041e1c745978527068a318460686dd031e1c0c38387830f1a14646318c5b0e9a19e238ec3cd0baa17441cd81a1068e3f4c17990c1068a0b7231bc6ad048208b4121836f065e0afc16586371502149c1a2871d15421e2c45646378c0e0f347d185d70ba617441d3839b034206b4326834b0da20d1c14e8fd31ef6033c06682f30082056401890c1021213b21a3c76d0ef21d943b9832324650c460f78241045a090c7dd889106de0cbc1a3820f06222cbc1a58c610c6e3b5c1a28c0d115b1b740c7870286230f341b783c70ef61de41d381a106960c4476b80651f5d0d1e0f78241045a090c7dd836f065e22443b68765057e0b2c1a38a8106961c743c5834515421b740c78ee10e05063e45088990fa6200418c831d05e606cc0c7434791220e9c6e8834b0e3a1adc7d78f4521dd07be70b8fbb11220f347d1836f0cda17542e9834703de2e0c5e58a99050209d44568b1906960d145cf8a93073a19345d482dd05aa43c2549cbef0d5a2fc436887831a6a2fa422d856d27a234fa456c6ad06de174c1d3839b17e219345d48fdb0e420d2c179835317de202c3c188a90e8107be1a386ad1c2e3eec44883cd1f460dbc33685d303de0a0413a82c5152622b4540834b1b0e0e74365864d152a044c7ed4d8795020b143568a9d0da234d454b8459175534d62998ef4975715b469f92e11b0d22b61b783a707362a743268a8d0f0a3f6c39082f30e8247ec1a941ef868e385c7dd8891079a3e8c1b7832f0cda17543b281ef15020d2c1a28b71115a0e743658b7305ba2dec16a81131fd219f47f348ad95124ed47a088911ba21b4482d8b81166214cc45641ef8cda2de42cd8a8906de0cbc3b687650cb20e9c1cd81ad1ba22dcc3c283b90e4207bc9da86d1068a2dc436e8aff0ebe2df440985771a6a2dfa0f7c6ad0e1a1b240f78b7b17562e021a3ce171f7622441e68fa30ba60d1c8498b829f471dec3bc81a722190d1e4488fbb079a385c3bd8779068e3e8c886d3b9027a033404781da9f473eec2e98fa321270a0413a9063a0c60c2c179910d1f1244fa831d0391fb60bd432683591fd13e8e4488345041a224470b8fbb068e0d2c38e866d1e822a24540836f065e17545b890631ba21adc82d8b811f46407c598811316f5418e3b68765073a) (ReplayFast.packedGroup 6 0x26264c389890bdd26064bf89810bdd22de36f81270eda1dcc4278805116d2a0617b905e8eb7199c3ad8c3a926b483c8b1475b9c361d6c49a8c39150211bc0b24a818eca39dc0ac93d6926b199c3ad809d0a4e30ec5bb8c3d0c5624c44b9929d0eca39dc1a28c090cda30c40fb83d7065e4974064877308b224d46198a810e1630d428f8a9991aa2a3e12090a69503199c61d878b065e1dec3bc8519028a14a471d81db186a2264783880104324f8249acdd10ad215ac61f9277164d24c61048207111523563b687790eca2f8c45f88679f4a090c43348b78a0a0f6423b82d30d55219e11690e48eb7199c433470b890e4a42383c70b0eb61c1a433c84918751fde46a88d30bdd092e1258d1e899f133c1548866899f31d41558ad0833f4d9c54541378ee62c3c203840b25224fe40108137099e067c090471d98863d0a06dc71d17f102763fb809d01b622dc15582a915a122de04e80db18421c7615a8aa6813b02749b3871d01b60274333886795720b0463a471d813a199c5fc447388e61a2206dc0db0e3a0a9c15e809d0cce2ae43fbd36701391c7604e80db0e3a0aac9b38a908e3b199c5c740db813a036c38e8afb18711c762938c3d013a199c06d871d1a6a2e049b38ab48e3b027433381f30eca222406d8bf90a4e1b449d285d1068a08949ac871c8f8b1ae4713471d9702302c3fb8ab5043611c487040db8eca1db445b8d5901b515de097852926e1036e04e93a5013a4d9c32c809d0cce1994293876503e622241978345116e2fe42ca85d1044a0f5c1b785d515322a3c54a878d0aee036c54191fd0b16111c1588aa11546086c16a90be81b70274333876503e622242938a990d6e1e341eb836f065e34fc06d85191b0d15de54a85a50eda1d9432c856d0abe2a0c8fe871d05622a845568aa30aee1c8457f8aaa8e3b1db432c8ad90aee2dfa223cb7116e61b74390940d11524a9206dc09d0cce1d940f988890a4e2a6435b878d116e0f5c1b7832f0cca17c432c87731a7e078459a8a8110c2218c4338d87107a224c3e2851f254a1d7438e80db05622ab49b58aaa81b724c449a8b791512111c06d4dd18f1a14842d68865113a1ae438286dd18113736432889d0d721c146c38e38916f027433385270eca07cc444832f068a30041eb836f116e49dc1ce93671532354c541811325ba05ac5518da785622dca541ca83161122de04e86670a4e1d940f98889065e0d1460083d706de4d9c54c878d152a1adc6a985210ad2361c45b81e5154d361e4328863113a224c382875d2549354e55482b116f52a5654a8b86980316543b2865917f630045f985210d721e341dd86dd0e0a228444c882f10e64b3458f91fd24ee2fd43908c02812b02541364c839a261ae467a4c438502310a611cc232195315e38f816d18a71d0c45981929887440c13a909c88374c2420d4c27984e0aec1538c74984f2e3c1548bac984709d4140910698270e247484be39ec6090c7d44bab97562dda5dcc243045a3dea5d5cc21055e2fe2595cb2b213608b486e4b9f9efe36641498f86971b4d2c9814b2b848608e48204ab7849e08dc12090468afb15f49a14aa5a81a37fa54fc78d0b692a3e16f8f01004e00840694a8b96562a2c54782bb054e2ada547caa5055e2a7a545cb2b15122a2c1548a8e96572cac15e82c705622fda595d45f05820aac5c64b1995720a9c5484b1782720cb257dc46d03f64d1256ccb8716e62dc45c08b7d0e421e1c57f4ab5955e0ac45fe4ab3a74637c254ccb8515660ac46004a8395060ac458f4a95956a0ac46014a818f1a1adc5404a93824e1412421c39110852a062b68d3f072a4f42438cee926c9210e35b8baa8ff34b6c2d94637908618dc3fc90b490d321c484f8fbd05ee4172038ce2500e1212678882bf1c851fe617b830b20c11fde35b8c5e8fc33c9c5bb82b317f11f462b6838f1d211e2600b840a8e8f1e5499388208d8b1e442da466f8f2216b231bc8431f8916f64248c828a5714cc2c085ba8997383461540a381462e4c70f8c2b055e2ffa04ec5d9013911a678381da889700fc1f9444580f637a21fac10503b50f2e1c38e90868f035c57242cf807e51aa0f7c63b0ca206de442888d243e1fa490d9116833318646d341978eca0d1a0c7d02905e644c20b9c1df071e225a051cb931c3e2e0a04ec18f01460274140827502e606641168241032e0f2c2e985d11b324d2c85c419997860274156818f02e6028c13a8281171e1d940fb83d71cee3cac06480ab01421d940fb83d701aa175c3bd87791daa10bc7b085f10ba208645f1844b032e43fc714910082e70274051820f02e5065e7c28be31ef905ce04e90f3178502760c780a3041a174c2e88173013a06640cb866e83331d940fb83d71cee11a42de8165192a10cc306419788de0f2c768409d82e6063c0518197048208b412181ef013a06642e985d10cde032c3b281f707ae0e9c597877b0eda1de40558d5908ce312c65c8ed502264d2c7e9419981921d940fb83d7074e39dc3bd876d0ef202ac6ac8c4b19723cac167409d83de028c0cb81730eca063c62d81f707ae08fc6318787013a06641d985d30ba219bc3b281f71cee175c3bd80a108ce3b540a087f6833307bc62d818f0146065c11f817318c61e1c04e8b2f048208b412183cb036d02763b281f707ae175c2e985d10ef6)) (q (ReplayFast.packedGroup 6 0x2cbe1d2927a965b23e415b88de964719e42188164963f2c8ca3c8b1e96472b9456882b715712c8607f84ea963f31fc15a8cc29633042465b4ad986f63282555d02f215a0bcc89b4aa18d420b7a4fdc0cb089d065e0cb8ca506f62d12384c78f0e1101d6063807492b7459433e9162917f414c56c82f3117d063e0c790a6917f44c433e91328c37186c20348bd86e20e1c1c48b40838307046ac48b78d42256a425ca1f142a147c505464f8a3e32fa27bc1e1206911ce0b388bc88d32d0c6638b7f19810f361498fcc85b70e1c5aa4197870e0dc459f408f86da0eba046c08f011a076a038c07105b6065a14cc77b0ef20a5c14c846885b7036c333826b9092388a04ac77b0ef209ac04a925a85b304141ad82da80db01b4205419780e2036c42582ab163101c603881970cce036c15d82c31785065e03883c7013b4d9c051407183e2036c04e877b0eda1de43b2877300e20f34041808108e6199c0648931032e132c94e80e50cae05640a181db011e00c416c817b117e4d92239c3cd00e207c43b28473014639dc0ac931088e70f3403880db27f6056496f8c26879b01c478480db08e6413a038c3cd0ce2036c0f8807109ee27ea038c3cd01b60afc4fd80af015602845e08bc5019219ac3b2809d24ba036c15f81f10ef61dcc45b921921e639dc1eb80711e0e2e8414b81510a52193c5dd8113162122de06492f708ae07c449886690eca027492e80db057e1dec3bc90f31cee0f5c1a2832f177a147c45b8253052e09bc783839d0d1e076c0a292010bd21b3c829828120c522de28f829d0bda2c445cd88b7253927ee79380da87b30b541ec43cd83e2036c9b383cd155613de0cb8c78879b4d9c0f880db013a1db43b287731556032449892f7015e109421883cd1786342450c8d0f16a20d04550929d07222dfc21e8d111a061d3c34f8550879b19ac33680db013a1dec3b68765080e01c427b921907ae1d544fd8167176e33645a28cdd07992aae7ac80da954b03240514aa3961e3cda45bc78d03c222da550c51917422a666878a958a3e33ea4fdc77313f6333c66a870b25392a0e0df93a092c70fa41f184ea92b72aac27849478412082c4fa8bb5138d23562b98550916747ec3a2484b95720af45c747f78b2a319439147e18e3e159c0b688b28f8b0fa49f78a6c84d718fc1354789850240e23adc2792099193e847828104ea3f6a265c4cb13f60aec4ad44cb857e0b0c4a3431191a20b144ad419f8412081c105933c81b71d6c06d85271755036e06d8c3c826f07d443540db89964d9c09b875b01b504de09b8d35026e02743b984cb0cc2198c0cf8c3912e625c428f85ef0e1630d20cfc765013a07cc444925d068a0c440cf8b7686231d6c3b281f311120d142658663044a027492e815918122fe45bb821b156e3dec1218f56833f2a6412788d4826f30f40cf84cb062214649fd875b1886147409b8c3486230c4432746ab81fa385209bc1f50cc619943b287730a5a3c2c2dd8789026d036e06d8c208c9f067c265875b08e62a2a188c19f099611cc0cf84cb1bca1d6c265819f25be0d1432786dd18661ae43fb832f15060c445928afb15290c463ad819f25be044c1a2864f24f20dbc197876d0ee6228444d884b0ffa1bf41878aa305a60e743688a950d5615bc188464f97e62dc41588aa089971f8461d44c3987e058218ec1e508b616d20cfc4cb063a1d6c0cf431d863a30f2223c2411eed0c760f9876511120d1426586650eb61964619831d24ee47f4223852117fa31045c08c0b18be30641de859b0dba086c3c184c2888f07cc3b28889063a49dc3e291fd099630cc1a2832f0cca19642238c411816317c60c859b0dba1e0c552444783e61d94444875b0cc247f413592770da21f143318345044a027492e8b6f02b20f5c19786590f1a30042238b871822307c36e821b1a465002223c78d0b2a0dbc2b48447173e06b411b90ea863b132c619809d03e61d94444925d0eb6198c1a2822507ae0c742908c38863b0d14197864f165a2c7c5848b210f1a086c36e86b90e0a22644009401063a2c8c0d9839d16962cca327c36f068a0cbc35c811312c60e743278bfd1702302c60c821b0dfa3f8ca00464f8d721e3496683cd10ca05ac44e864f1809258e08986b9065e1b444b18bfd1702302c10d8d5302a2439a4b1c78d259a15ac6e644c38e42130a265c7e10eb61d945ff8c6118b6312c4b184cb156230340578b2e982715a46094c0d8eca2ffc4b18c2b0a4215ac1e5c33f0795258e290878d03e6222419783451706303410d86dd0d721c144508899105e20049669401165e47f460d47f7813a198433187f70eb6347c4b14aa39546369c5fa48b3832622cc9524de9959a145a4b1c6630cc21d6c04e87f712c64b4a6e8c387120d35660e880ea9aa73f241168fd496df442485590e7045a2dba698c1bf07ad347e4b282b1126d258e698896298a715bc6294c439aa62fea5bfc78316fd30fe09785388fc31d6c3f04b7f83c22dfa618c16b06f64a025f1c63f1b311c1e967870696ff0e542b686b71b0e16c25bcc5990a8e1c7c45ac859116922de2da88b710c91c2e294870a964b1e0c35a8704955b2ab42f74aff872a2c9256cd02b0cfa40a255ad20124a522de44e88b70d5a2d9a4bcc3e907ca25e465b8968955b0fa41f2850e9557082c1f486a90bdd) (q (ReplayFast.packedGroup 6 0xb5472d41bb8ee20f043b483c3078a0efca198b891d7a3b341d683ab095a1d3c2c68bfa80ab0f141e08bf5077e2fdc3b8876906de0ddc1a88c031cb62e243a8400980aa115c0dd80091bf64a0c92e85d3012610d20ddc055000a1a0c3bc876708ae1a340048dfb04fa1dbc0e381cf05120a34755836b07ae06bc0cb40559e0a10bc76180050bee00246fd873b007a0fc441185af1b0a109477881bb1c8e022c02a41bb801237ec144926680ab10bc76180091bf61cec01e81bb000a00442fb83db040218f43d5886f00aa0c3476e86fd1e7916be782842f1d8600142fb80091bf61cec01e83f1000a00246fd873b0b5e20b43e1842f1d8600f4127807c863307fc3da40098e823b0c3af800506321d0476180091dba35046c284370fc649542148ef10fd63ce2004c6f3000a1d0476184291de20c6479c875f0012366a3afc42f1e091d06302803f06321bcca3546fd80c2369a2d7c5a10b46016c02e8a1a863713e4705431985023ce20ddc0f101de06ea186c6950d2606ee7398b611e3106e63c38ab2836346ec25491b482fb1b1c2d7416f82fa042a092c33505aa1b7439087830d6e20043fd889911521bf41868fb10e061d0c3a0803b096617cc092880f1a8a0d541a981b902de18ec13d875f0ce6045441a87c6824b1adc390878305aa0cd440088a90e821d0c2ad86dd11321c0c2f987fb0dfa3ec428c830d0076043418d81b1112e0c4c378880506322f641198615024606ec092875f0cb219cc5d58be90cf20d340fa815e975712cc2b68115175618ba5f4cbe917662ffe3d3868683630cd416a81b0900320044058bfe9e17354c0688072968f15b40f08b469e13158c45348598aca4efc9a988a6909b216442646c98d921b042f74f0783c24cb246ac18111a93c061d1938496d72dac3a145b983ee0f420fcc57f03f216e277ac34b07a523560be8030883b107446a444f889a113c3b981d10a2d3bce226844f0eda4ec2774c18326bd15e62bc85508d171e64345487f90a621fa770c63b26753b5e3ce83d29dab02049554ed180b65112747d3330ba24d2a3fac2010fe91d1e0f387468c470114033808480e701cc311840a86bf0d7c9774e8d8cce48bc746829e9907320c35e86b719e51a963528a530d7229fa352c6bd0d6e293a351c6a50d461dfa746c0cd04dd390e3c1872106ae47ec3a14e3f88da1a3271dc72906d938e638f85630e7d38a67478e8d03b5389e1a490888b6b1e442da4e258f2e1d3a2dac1e508be16d230dc4070c36187c3bf41758f52327a08dc7a10a6e16ea08bc11b022e0f1497581db02ea4db2711d40500624bac03382a29c4308b411f90c89c3f081c1524e1da6f20cb20f1c1e3178d170627a85c109d9386e2b1847923b13846096815a9c1b17743694dff87ce0f8c21a469f8d3e123a66eccdd2361194e3298de5870a38425fec97112e600c2036c5dd00d9206e6f280af016a206a424c31f0215078e5de8bc51522078c5d6481b909209ac61d480380d202120d8c1b30362200a18dc81b102e20144058bfd063537c61d293729bab16243ab440d82722f9491a8d53081937363b687610d0d369e00380049ab307d429b87a10cad111602e867d0be6093c2224c418c720a04a0f4b9198822e4211ac235049a4342694c55d1a5132fe3028cbe8a5707d429544b5807212d22bec7270af91c2e372870a9aa7188c87d4ceb87424f0a61fcceb187e342c28d8cfc9a6b18747124d039a12340c2b08b50848f08ec12390449a4703943444c3f99d6148461f4ceb99de33cc28f8cea94b7296c53384791499347e0348acc896f22e47e784b7093a409267dd181219e08cc83d4c2b985633ec63f82af198533ee15982c918e9153604c854d030933768ed84ab206d321e30e82249883310415782c9190d1fd631e87f510f52e465c88bb299b32dd45c2833916e1305e6128b2906ea305a3dac0610f69310e7e68231188533561048205051d2ee69009084956f2adc5dc90f693230acc1648990999f3fbc80084a91fed301e1a1833b180d32fe2fe85f7216532962fc85ff0c0a46ba63bcc77098212ac8af4c77a2a212b48a64c6598ca3d3c7a884a91ea9319663284c109563e9a632cfa1095a3e72630c82324461062625cc4b1f323d7c1198f709897312c83f823d207d312e118824921a1310e7e6823d216a468c7e2470983be1b6c1a18708988333641598c7697232fa415b8b90987f147467c473583822a0c075873500d930ae5c78bad056e2f0a60fc539183704bc28b4c19978a2f0428f8bbc982330447ba4c15978a2eec2908bc09823304411e82492081304684d823121b930369008162967f1aa459f437386e62d0c610837f19410dce1b9838b06ea30521b9cb2706e62cea261c4c302b512460818490981714f45074927924e15845324c09879227b2602c25d073e0a3a600cd3f24b20d5a556c70b0a522ab2409c78d1ba920263c6851f1c420222401c80317b11d7e1dc86dd066a0b543af880910262ffe5ec8bfd836a0d525dbc5750e9d203635a85210ad22d1a10fc061043d200e4068802916722cc1ab4b4986f60df45a44bab8f96220a42dc6830d0247a20f1c6b70f06078c19f940f10b62d9a5cfd1e323a616dc8f34b6f9fda443c1799066968b079c2da4b418eda1d941468750967f042424a42cf8c0a0b3a41fc787107d) (ReplayFast.packedGroup 6 0x3a343ac8229064a4bfa49bc0b502f2235c1888dff08ea4ba42f4802b0bca007493c839b1eba1cc47204311862224da3c4c78903da0f442f485d707c60fa473686cf034e13ca736c1ed279d367e0f683a725611e2605a817903da17a4012802b0bca177c93b87890cce1e9c8fe888904de1cc474683230eb208a40e581d91b3d1e2605a85d724ee39cc97481790bd200bc36a8e6d07360b840d387889cdb235c1f183e724f239b2739d2770a4e1a923c4c3e307d236e47dc92c90f1226342b1897c9cdb11d421a4e279c4e29d272dc9ed1cb6235c9ba84751bfd396e015801d016e4eac2f4802f0bca49e4145828d074a38fc0c287311c822532723c3e307ce361248fc90b196e247a720c0250bbe00742ce92df03f61ea40428ab704520c8c6cf4e3f87ce0fa4563855103961db43ac4e358ec20f5a459c3831165389e2b08a6c9c430b2c4c24e1fa4f211d26cfc325246534c61f383e91b3d314e3ce839d1a623f0a543ca870ace15b45314a87924a157c491483d907a15bc2b68a48907b246c2b489248feb04bc28844498f4a1122298c1f50a611ac608986bd18a5191e1c1816b0e420ee43c2865b08ba02f42cd856f032a2a1c5b587cd0c8e202c41e88730d620d5c9a086970c2e1fd2705c1f502351d161c1874492c7009400e808492771b1c4b1457987ce0fa4393857891af19b41f283e701a21152468c8d1058e0abc46b48d191a20ad449d4dfb87c60fa48ea91a7095247826fac3e90a2537861f183e923aa469c25590269b571994226417982f22b1a4f8c91b12ef37844f88dab016a0b044bb4de1a70e02bc47580b51b73293416289769b5702bc4754d9ba3ea4bd26c2c457086935464da8cb7148535161a4939e9a7b2ddc69aca9105822eb2690caa7058e3082678c1f30f4e31ce1a2888898e30ddc40648199686331c6008ca082e720640b94bf58f3e4be209cc6811801019663983c51a8201a4032806918e24eb48ff8bf518e601cc98c8d351e16081c6a0806907ca04e2667d00921020c2c8c84cb397d20c1c3f54be997d23f241788fb297d30bbc1849064827304e41e28cb303e2020c91a921902b2025c5f4935a997f07dc6784ca5994a2b941638cc299670f140f8808303b6040c04b8e2280cb1ffc56682a30396070c0648064994b0b241658ad098ef2b941598ab898e70afc0348c7180820212351c6a30929319e6338a9098db0cfc7484c67975a0ad45c7446b88d61a225fac61f0dda50e215fcc6717ea02c463682bf17f131b69b38c6718fd31ae9b38c2a98cf2fd415382b326ce02c461d4c5d849a05644334c03868a4b425fdcb110f9e2e8a585cb0d163a0fd45854bf5a6ce2fd25fbcba307ea2f1a5facbc31e4e02c45bb47f983c215843fc46e18a524a42126c24d1ede1b8249cc95912720adc4a24bdd97ba028a5f9c945119e0ad449c4be9820a00c25eec89100e214ba5ecd02d1f820bd47f24bab86020be48c24ab18ec62222459c7870ada22ca508cab11422316a43dc35f079e1dfa133c2670cd24cd241dcd7b107621ea5cad087214212ac7e04b49994a32fc84685f321152cfe1d192a2967307a408b815e962f1d9499a4a9b972a0ae454d46358a42146c5ee421d8c6a09b2005c279052618ec10e800b04b12ace559823904864122559d0b3045a43b2000c5f700011b86126903d047241b2126c2431c4108fe126823f214d14be06482a28a2704bc370852f0a252a7e0f28a9e94371e6497c4897825a3c8241bc0db0d0d20d63768b168f1320d41798788906b0a0489f480f9d263492400c1f31c2116062c0879b0b751fee17a830706163f7a3f5c7eb05e60c1489047eba0160bb47f547e78dc6389a0cac16b070606523f1c7a31de91dc63ce83a7278907be2e985e30da9015679687e71bea1dc47528cb31c821f8c02a87c1085e3bfc13d85ff045a0a4c34081ee8fcf1f8c02a87711a423a923b8c7eb06de1dc43b487e70ea91fae3f1805508661fac6dc836f078207140e683bf1e4a06bc0c688bd16922ce23f5c3c10786317473687eb05e23cca3f5c7e300aa1fac73c8df48fd70f041e18c5d05da39b23f3c7e3086601523f1cf2d07820f0c3f18f330fce506473647e78fc63ccc3f38d3d1be91f9e1f5820d10621f9c720827b007e17f40e983c103ae07140e683bf05da0b9c7528e29034e0ebc63887331dc2445a3f3ccb31d4a20dc1768df48fc71f8c7208cb3106e3a941838df48fc71f9c3f587e28fcf36e41f587e705ee39b23f5d4351cda0f041df87eb1bea0bc4752828d282d1fae1e083c306160bd46dc8c5d1cd91f8e78a869309523ca42fe83db0f8218546428d508f8f07cc99c47b585aa443a1aac5a127110d4e1d29384862f0b544328861100a202c1aa8353036a094c18b8219053d1d7e3d28e3e8ea307b4780419d81f2048409f819c8a9316cc9ce85488d1b119434643d38f4e0f4a3a0c45b1a7d1bf61d28ed68de736540078e068b5f0324445875903b619ac79043f586fa04921d6cc77199d0c3659f8cb6836306c48c941bb8412387a098c3c302620fd4371832880ab1f9c72d805518ce3b241e0877b0ed20f0c1e28ec50d0e19f463982d518d5015602a82891bc232cc6368e9880ab38ac76483c107860f1471a8c6704f22fd45f9805518ba0c3202ac0551d320f0c1e28bf307822fd46d581bb061b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc88c91431b1633ea51dc3e922f20f9c8b8802f22fe211c20a9119246e15424b1c3e722e20f8c4b1916893e30f9c8b883e322d217a42eb86d512c71ccc6ad91828fe70fa48bc83e322d217a42eb81870fe61b542c7917f094627c23f9c3e907c61fc62c583d1823a13b21cdc39b23090f262c584ea873702b4180830b22860534801437b84b20f241bd82f9060a1fcc16787b1104e49541cd8305060e0be405687f112c6139c1e84963860a0be401285df158a3fe46c58fd1046640a23f8c5e9005e175c00e81210daa40b21cdc02f003a0f9c39985890242405c6ad902a86f70f2412c85e90bae00ac2f285df07ce0be418287f30f62208c90f87f1120e0e6c1bd83870af205d44f6897d04da19e44c08561238e096c88247f181621fc23f9c0ad07c6453c0a6900e8fe3258c056463d86920b7a223c0ad07ce111a20cc3e707d244bc896853d224d0f2612c80ad07ce10641e482f9060a111e8aa814d202d106605683e905f20c148ae814d20410f2612c83c905f20c1c18280ad0bd2175c2c5858f0daa40b41e8c14d22cd0f260bc8c0b015a0be41829161029a409a1bac3c927e627b212cc25906ea0f9c84a83e3210e42a42fe863907e2209c92a90530ca10dd683d83e3210e02b401e8fc1029a051c83483d11811096612c9051005e0094015801d05162ff212cc3e7212a022c31e83750fe60964148829325ce410a1bac3e7212a18f404583e921420f8c843802f10561fc420c853d214a0dd41f684991c2a2e521bac5fd215102b6056817513ca00bc012802b0bca00741ba8bfd04da308a1bac0b111c628ec4a640ad93ca253422382c705920aec97388e3143225cc994931d015a272c48a8375051641ec1208f9494770b1c1588175132927962eb801d0429275e05892069383487c12d49bf925228124c6c4f10e9a13b23d0c7a126c1111e86f822d088d25a630291168b9b17341f946198ed61d84389421f8c32087a4a1c08b0c7a3182494c3e307d23f3c8d4890fa05a12ac8eb48a3938a32dc53048078bda28023c4c55b0ada157c3c447fb92c224fc4ae833516fd1fae3ce8b14896f146425b47b988ca17b61f283e71b550c8e0978e78862f119c4fd419388da35620bac31702ea064c19189ec864b243c49783f512150c8e2f4802f06464eac17080c9004a177c3a0822911160a8c3b2828b24dd0c8e192933501920a8c19181f7004a177c1148559868a1d041ac83d0882b2a1c713892e87370e541c8898c864b149c038432383ee00ac2f283b304de2c5c1eb4317832605d44f68579271a0e7401585e50d5e09bc99a877901924d943ce8e7703ee0f1401785df030a0c8c0ed431187224a020f5c5d7003a0854602419382ea27b4064802b015a4f7c2f680ad0056179465f8193073609bc03893348327032401580ad27be07ac01285e50bbe0f5c1e887651b164cd43a8826e82eb27b4192819302ea4dd420a88e30ab60f9c1f485590b0a0c449d58b3f24ee327c19787610eca1e8c6c98961062e0fd44a1431794f229cc4f28cb124e20df418b43118ab20c423a8c39b1b35156601283130bbe08a42eb801d042a17a401782df11c615641078e2107462cfc64f87a3156e053493b86cf0d631fec3f545598626175c00e82150bd200bc16f81a9035a163c2c586d517d2415c1a586a521051056471937512520b2c4814175832627b419288e30ab610542ac86b1035a175c00e8175240e1ee41a285e90bae27141c987e30d9e270449f86b7041e420a0bac1ed27560f5c3d181750ea2228c4038345137d228e1a289ba900f49c44318893068a27144d489c10e420df495247b9868a25a2358c1ad254515662f4802f121607cc1a28d4b0ab24eac2b9c2e10e81156649482c5120d10563ce9277121607cc639419393da0c9472d8e6d2756238c46b8193017a28fc4e78527082a0fd451d419391ae39b49d588e30ab6064c20ac1dd0ab617a4017852705c215643a089b1138227144d487830d6e1c841c186b10e8626d4458882f0ae615fc4dc841513751d060f98345025a2ac41944559805e0f9c1f4816702da05ac4ed89a90ab20d1409692928327235c3a093ab07ce0fa41dd819302ce05b40b589db13d2273c2ac85270e361d844f283950f061b7495288a910e6196c97c89e28e830f941f485950b32166c5198a2b0a5a1fd20c9c3132756077446b80250bbe3a6443688a30a4e064c09181270f721d041148e928e83149c7468383024a29cc3a08a3a8f730f941f489e913ca275c19a86dd1f62146428841938bd2175c36788a307761ee40de87cd100e3a944f489e5072a4a0419a86dd1f62064c4e98519021a4b12752c19514fe0cd47a34e9987760c4c9d581dd004a177c3ea87d90246049c1148e93004a0c4c2ef82290a4e3a644eb83f514b93a662eb801d042a00941f283e90a2202142948ab7129e30c44a14e93804a175c00e8961042a021455b4e8d8a4e049c091927906de39e44eb812514b939e61f283e90a5a1442739c3e707d2272c7748a0e9cdb061c015801d016d396e0c3802b003a02dc720cdf113d924de4dd8cb714ad23361ce9372864b0c944714791a1620bcc89d4789919a05e4479432593da396c93b83248e631cc4539879114f11cc63c5878d14e10c963c48179078a17a4012802b0bca177c49b86670f4e1d448fe826f0e62) (ReplayFast.packedGroup 6 0x16361f183e9023a163427986ad02ce079c19f88088e471e3439147898aea34c234cc79d1ced06463c6872310c6492c0f0856102da10f417d81908c330f8c1f3858908690c76511831d143e0dd436d8a0a8b170d142bf451b87120cfc410431d8a36046c13980030a6628543c385e90bae1b3c50f858b114220bc30c84570162238c18e85b5100e286230cc78702360f8c1f48b450b5a34fc54f89ed0ab61e242798619023a16e42bf83990649162e08d8fb1065e0cfc19a89ed135a15fe2f4802f0afd161e1f383e910e6503438f85868aff1d0498693f28a37175c2f486cf07c60fa42bf83950726241c08e851a8aff1a642f485d70d9e15fc3d0858b13da05d42eb801d240e17a436780250bbe1f4496287d7068a05641158ab712991f5e4f681f3005617940ba826d0bae007490393f311121d8c3b087d710024aec42347d782364b9c62e908912061fec4ab47d1805617940ba826d09b6077a3d0c69913da17a42eb86cf0afe007490383e307ce0fa427584f30c3204340a7811d27e60ecc7748a1f0496255c4a9890303c21f8234cc5e90bae1b3c2bf801d240e00bc1f183e707d20f1c34c87a10ab613cc30c811d150e0ed477482e120ad1e8608d87d10552267c63689a28d3317a42eb86cf0afe1e843e882bb0d311f4608d85e90bae17942ef898118da26223d0c02b0bca0f8c1f383e90ab613cc08e8a871dd209bc71f46998236255c748833f12b918661f183e909d60544279457f87c60fa4299857f09d514762f485d70bca177c4c4851d130916961a187d086eb14a41ba459987ca0fa436d86dd126d151e2cc859714a90c5e1f283e7062d14c61f283e9136232dc515451d92ca0ef432e88770db61b744bc451b8b1613ca230cee913d102263c6811b07ca0fa438280890dba228a228c3e507d2263c65b899a87a30f941f48951196e24fa1e4c3e507d21b6c36e891e83bf046c001822f1845046e28c83750235059e93b89ec8237059c28c81df02361e8450a411b8236114450541678b4a212c1e4891502ce0dbc3f1838713d9059e0ef851907c60fa40b383d10d3213ac27686ad021a288c2b081e10f0e315a1e8ca0b0a3628140ef85191275059e0f083d102ce1e540a343d19416146c2d281df0a320f8c1f383e909d6291c7748d310aa2274c298861906960d244f694091369059e505851b03be059c69886c7148d059e0ef85190bd2175c1f183e90daa13b450781670ada288a0b3c10d0d5a0f9c1f48ee9158e15443eb81670e36435c23087cd0fa6202c458874313d232244e2411b90960fa428c81df07c613ac2f485d703ea046c2c086ce87930f24505851903be4fb41e8851b14290f461e88a0487930f4422883c887a3077c28c83e307d20f421e4c7f11036295a0efc1df08621a220efc3c903be212c50c814705922532228ca1f0a3a28120efc7f30792282c2ad851912c611442b88b230b0615fc53489ed14fe293c0b681df0a8e0e3c9db49638792282c28e857f140924ae49280f713bd211e2f4802f19760eca3f9c4311ab11fc6521852114b91a66505851b14090ede1db83bd02ea267a31ec3e507ce115c22c845f140227ec471458794c63ba44ef457d8cb6197451988d7133d111e16682b9088d14c653a851b14a511462c2892a888f05d44cd441991ae26621e4c51906e90e6e32e8a3886f709043d7437587ca0fa43fa425b839e1dfa12cc03f0c0a09620b4c0ad029a0f8c1f481691bc2129c25e919e82d30f8c1f383e9201e13b480b9021204e14f4251816884b32cf4423422f800609cc974400393ca000a0dcc36f06e905a61f383e9148e34c456381790aa2294c0df87610b7620f20a3c52713d9000e1bd836f04b217a401785d70bca0f8c2ef83e70006051c2c383a107520e9c2be858f05c226044be89ed08320b9c6c28e7c828f17a42eb83e307d2051c3f886d4828f0f8c1f483c9015a096c0a689be80070dec12c85e9005e175c00e80030242051c36a89be828f0dec12c8003003a00bc09089bf06f602b401283e3003a0f9c3a684510869000e05685e9005e00ac1f183e707d2000c399858909da13ac086874b029a051c21a80e511124ebc4f6839f05c20f8c0b4914f05ce448a0b4c2cf0f620cf4413844722ca49546ad4003893217a42eb83e307d208bc27684eb021a1ab43678531144628541b7891503c20f8c1f383e90ada1e1c5a381b9234e47548e38c570b621a64001848310c6492c0b4422f815a17a42eb83e307d208bc36784f1029a096e2f4802f07c60f9c12d830105ce44d48e491a905c21ec41a7835910462704884425b8bd200bc1f183e70fe6453c17087b1069e0d64411921f073508be2f4802f07c608bc12d84e7201e0bcc17f91230c7a453a12dc3e907c602b48d484f1029a0c048a7422f815a17a401783e307ce0fa416787b11046487c12d84f1029a08bc17082df069e0d643f3839b25ce0cf40ba422f804a177c86b82290fe608bc18090e68fe7444417a916684b702b42ef84e704b61fcc17382f31ff20d2481492b504663f423f9c0ad0bbe3f9417f9111069244c495a82332179096e2f4802f07ce0b8416f834f06b20d241cd82ff202e096c7ec439ba2aa096c87a437b84b217a401285d707c6177c1bd9169059e1ec44118827108a49541cd87f313e212644b186cf0a6228ec273900305e6)) (q (ReplayFast.packedGroup 6 0x6cc2c882e3864609c650584791ce5095609181ed8a7639ca0d9c3e307ce0fa48cc91c30952472a0bcc78d0b5905a608d83e72382472c2db91c8824b17a401782df19d5048e091881b02d1048e18e8a1f0322049448d86b50bd2175c09186cd069e00bc1f1801d07d20484170837d064a4afc3a083ae82d30c740928123069e287c0c885e9005e05a4492891b06ea27b41708741064905a618e819102d205e40f68a4914c6158c0d941ed82d205e418e8a1f032207b4523855f04aa0fd44da41ed82f2287c18e85e90bae064409186cd069e00bc01585e507c60fa435a856906ea4b2412a817505c609c489d910b06a2069c8c54169832228142ad857b02d2287c18e83e507d206cc0f686d9183507b61ba81750af6156c1bf81ed133a197c32e8a2f0f72299a1bfc37513da165435a87830e420ee408d83e507ce0fa443b887510e611f4417889d115216b459287430e7e115c197836f070219ec22785010f4e02bc05a8a1083db0dd44f681750d6a156c3c1872102360f941f383e90cb207b41bf844f08aa115c0e885ad0a2e21944318763113a224c5928743065e0dbc280437f887a0e6c4cb41ed82e20dd44f681ed0ab61c843dc837f06de4e121bfc7a70d6a1e0c08d880d0e86079445788b1113a20bc40a8b250b5a4cfc197843b1cee239a1bac72103ce31c20d9c31d143e09541fa89ba82d3095418e8a1f023605a40d98a570b32298c4dd83438832213478441b3863a287c12a816906fe0fd44db41698a8e287c18e87830e420ee40c8811b02d229245238a43136a0f340b88a270366207443b865f133205d41bb837484ab287c18e87830e420ee40c8811b07ca0fa465b854704aa05a45248a47148605c41e68a270366207443b865f133205d41bb88210686253a0d9c82f10a220542d885ad267e06cc21c8506879b046c46b83170f7226644758a4d0b6a197494c425587ca0fa465b8547143e0c743c187210bd2175c0c881230d9a0ee41f386b504aa295c2cc8a631e1211e440a91c5237221dc220857d14661ee45384255863a287c35a83e507d232dc18987830e420dfc52a8171079a0e04406874303ce22a40ba880b04aa11421e6c191023614e4001437f8a8e0c7450f837d1a521b6c35a87830e4220343a181e503ce22a44798175281a0c5c4ce865f145d0dd619c8820863b048c511416786462982092c12314460644092856f140904961c18a1f0f061c84091834f0322046c2f4802f02ce05a435282e10e86049445789b5113a1c1419f874113d9059e0c885e90bae048c3668721143e1e0c1c186b51c861d0c457889d02362d1c0c3834f004a0f8c2ef83e902ce4afc1d783b3078e05d418e857f25be08ac1e6899e863b0f1c0ba811b1252175c1f1801d07d20cbc0ac870516ce319410a92e70dba310c1e841678322061c1ba41238af20644091816726d211b418e88eb149a36e41668e40863b048c0b38a0f063a287c1bf846d0aca0c8c392859707722864505878b0cb61b6c45a88a686ff048c40d8914863b28040b384630245059e0b3812282d3287c0c883e507d216320b3c3e307ce160c21a4123943e046c091879902ce298c0b4800303220f941f484b082d31e3408d83e307ce05a44798471015e10d4491855b02d60dfc7834169858205d4155899c82cf048c1a78191005e009401585e50f72059c524831d08e2163c0ba89ed04e2034c1df816903be061429c81f32431163e0b3831d08e223dc3cc819102360f941f482c1000612c69fa8c1e863b287c0b385990e4a165c3cc834f07720f8c1f384350ab6163c18e878f12561f349a48872863b0f9c1f184350b1e00ac00e89ed063a02dc03887ea82cf059c223c1911409059e1a781910bd2175c01585e507ca0fa42ae81670b1e02d41378447183e1b4c96344478236000c1179105214a09ec8ef41698b1e064408d83e507d21dc46cf876b183e05a20b3c9150aba078408d8a1f088e1c8a091ca190e6206440918a4714c6046c0b3892303c215ac966844790c6492c618416782ce0b3416188f3016225f2091c1231429106623c8a9282471cc450f81910236048c47183170832196c32e8a27132e34a42ae81750a620ce480688650cee2e9220cc7310246238c50f819107ca0fa420c8459088e12c42c6c6db0dba3542258c7250b2e0ee408d88730fee218448d8b4512ee0e9c4f644478e62048c471841908b21c942cb83b9143e046c2ae85ad10c2218c439924b015e0f240f08c3088330c5c1dc8a1f0322046c5138d290a621b743fb80af122d048e0b887250b2e0ee450f81910236079422f85b510c2048c36d84b10831048e0918a1e883321cc32d865d0832289a091c597088e046c2da886d10c207941f283e90b1a1d5c43986d90a2e048c3ec80bb017a1ab23abc65b0cba1ab629888d708a1163608d85b510c21b74439865d132a0b340ba443d8cb6197c4d04375805e00740904191943e06441ba8a0a879717dc6b78613253d0c760f9835283230c742958a1507960c743c4811b005e0094015801d0b1a238c50781e50b1218645fe80b5122a10f41b787570d5a064440446198c320aac4ca4619858205d22c6c8e308b6117c50087b914310f2e18e83cb08ae18621e5c31d0a560f2c50a452b8f3614aa1e5c31d0f1a1e2408d8a0f0b1a24542b083cb13da1abc4b983912799) (ReplayFast.packedGroup 6 0x222092c1470111048e044894d067a05d497387e7066626b2044c169024a05e448a808903622862044c089024625cc35781eb13da0adc4ca41238236287c0b38a15024639cc3918863249607840c88a050aca05b418841b182ce064401585e507ca0fa423880b103621dcc3338c1f04da077a0d8c68b011105e609189ca82d302bc092c1670322046c1f283e902d205e40018539196e022409180b5024a25b20bcc61911c505a60b38191023600ac00e81690a72000c13980b682d305a44718a19059625320b4c3e507d204bc9fb851682cf0224091802b003a4da44e5881b1a8602da044ca230362287c08d85e90bae06443668167088e1ad4044856302d22e7a044c169088e287c35a8783011206cc2cd85e90bae0644366812307ca0f9c1f489df076e16647748a631c7246fc4548587088247320b4c169088e158c0d8416982f206c438f81688363048c7394169836a046c2f485d703221b340b38447143e1ad40f68169036606c422087830b361d0c45481b910e507b67988f3b0b6e3c3a0dcc44702ce17a42eb81910d9a287c08d802f07c600741f4881b02420f2449492c9022616dc80f41b182360f8c1f283e9036246f42db91b2836b111c50f86b50f0602240d9859b0246046c1f383e913be0edc2cc8ee914c61c7c3a188af115222742c38b250cbe267c19f817482f3111c50f86b50bd2175c0c886cd03da05e41b781b5071227b20dac08907d2287c2cc83b70f0606cc2cd84470322046c1f283c703e605d44cf865f0b0e2264592832f07aa1d8c60f41798bd2175c0c886cd088e287c35a81ed02f20dbc017838913da49f44f2815105be32ca0bcc17906de0e249cd89ec82f30f941f48cb7032214e2044c11b143e059c22380890ad205e4436881f10ca227419281230bd200bc1f383e90a3627b40da82df037226a477489b9166a1d4448541b98dba0cd459241b58236287c0b38447011215a40bc886d103e146c4f685e9005e0f9c1f481b51dd215ca0dac11b143e059c22380890ad205e4436881f0a3627b40ba88631126219444e882f064a1e340d9859b036a1d7438f8b250682254a0dac34503e61d0c1b7839307aa1e9c2c5851c81130c9422381670246287c08d83e707d227a47748a6d0aba05e4432889d01120d044b041b3888e287c0d986b5045e28fa0d9c1b3036a235c0dc899f062e1ee447b82b914e106e60da844702ce048c50f811b0f1a08bc2b481b902f2218c4498e391ce508be46b89a5062e1ee447f82b914f906e60918e730236287c0b384470ad205e4431889310ca22743c681b5036617a42eb81910d9a1c7c3a1836f03da06e422341ed8236000c1178285215506e650f819102360f941f383e9183e14e436c87630ee632dc5928455135a0cbc19c81c307aa27b20dac1b3088e059c0918a1f02360f9c1f48a3f139e28cc3c18ee90b2a15a40bc8a2f10ca2184431882f0e3e213c44e8857112638e43a1836f037214c436d84790a0a06d498541b98f06046c1dd86dd0e0221dc5928673065e0ce451c83d313d906ce0d98463140106ce191844702ce17a42eb81910d9a048c50f83e9144609c435a91ce82cf064450281b304aa059c0dc8191024607b42c841b3863a059c0dc81b308ae17a42eb81910d9a048c1f283e707d246e421c83510b223ba44ef89cf0bda27ec1714351943e288c3c183e5063a17a42eb81910d9a0fa48dc81b308723c7c0dc845702460f9c1918e7314022454505844d0db619645bc416783221a940dc85e90bae0644366837506a20fa40b391d886a3048c0c883e707d2105441e846082cf115c0b381b30bd2175c0c886cd06a210e41ba811b094637ec0c883e507ce0fa429c844f14010dd62f485d703221b3409183e906460c745118e731c36282a18ec31d143d0d461f283e906a212ec25491b686a30f941f491b9094646f20dcce4703221a940b385e90bae0644366835106ea04341f4811b23ae0f8c1bf8fa702b20eb41f481ad037245f21bfc3e507d246e402e91dd0bfa035c45d43758bd2175c0c886cd07d20d440d4902486a315ec2c28167036617a42eb81910d9a12ac1bf837508f20d421bfc3e5087206a480a416782ce391c2bd81910d4a17a42eb81910d9a0f8c1f491a502ce391c1f3845707ca465c1ba84790b0a0d461a887b914010d460c88a0108ae0f941f383e9062e113c477835114ad0dd622b819107ca0f9c1f48a2f0b0a0c5c3dc844f14c623cc1a8c45f14b5059e0d984570bd2175c0c886cd143e0f8c1f283e707d2059c1a8837506fe1ad449787c50aca46848ca8479087229842278a3e86ff0f8c1f491ad234a14f4491856f0f890dd62f485d703221b340918a1f07c627a44ed86b50ac646b21a8c5e90bae06443668123143e0f8c1f283e707d23ba477989e9139e1ad48cb41678bd2175c0c886cd143e0f8c1f48167063a46920b3c4570bd2175c0c886cd02460f8c1f283e707d2059c8cb82550b223ba44e789df062e1ee4171c8dd08be278a12ac12305c5059e0c88123143e0f9c1f486b513d23ba4536859108f2059a0d9c5e90bae064436683e307ce06cc352919a836717a42eb81910d9a0f9c192825507d2471425181b3095640640d59175023647240a881b922ad0c960c886a484ab287c12a831d8d6a288a12ac2550bd2175c0c886cd02460f9c1f491c50946))) (q (q (ReplayFast.packedGroup 6 0xeee0018ace8773000c36443b7800623521d6c0031c45045e0018116873f000c606439b80062ee21c0c0030b550dfe00193fc86f3000c9c7425f8006097a062c00301890dd6001936c86c7000c9d9435f80061fba1a8c00325390d3e001935c8687000c56b4135800604d219cc003240100c600180308667000c2f7433180060f145e68ab5275d0c961058205040e0c2c7b34323943a284c28f8a0884b7073412d42b78baa0ada12cc4a304b10c761b78cb2862f07cc2ac42998e4e2eda04ac299012906de13d81b6862300fc4b442e3868a200216ac12b1da902b604880ac858b000c14880b925d50b0e3c18d86856f177445b40958c7e0252135c27304d506de2ff81b6855b0a2c3dd42a987763702015c5eb005a124c0158a02854f02e415382b5057227e2153cb2d0171032e0659226837b0ad405c419f833e4dcc0de427181720aa415588de84ab1c6c38f8721128d08be1b883310f6907ae11781eb13f202e41488990845f02e4148893883d70abc05c41bd99aa06f20cfc205033e082414781bd9a5e02e20cfc20b041207ac05882551266067c1b387610379067e0f580b104aa02e411789330436082c103896b033e0b5485d422f83d64e4405881bf045d095612a81eb272202c405c8959054e260a12ac2ad017108be05c89bd055a259a0f5ccd503bf347405c41bf8416081c60141bd817217ac10582050bb2081c4c581f30fc60f544c386cf068a1adc4b3821b21864354176904a8173264c1038209111602e20dcd2d11279067e0cf837d072625aa0cfc98b06f2279a0b8c765272903461028207156d02e64c980d1017205c40de847482e3264c0df81711262067c0ef845b037a23e20b8c1b9132605c449888ce82e307ac0df81b91326082c1038209280a498414e87650eda072c0e1836d12b225044a283d702e2327c1d2890103db1f3c4af41eb8372264c16681bd12b1077e06882070412498451b41bf817206e44aa41bd840e082493041b99326081c1049261037106ee71d83aa8373264c0688931037206ec0cf88f908b628da0ddc205040e2caa0dcc993126202e453782cb11e9067e05c899301a206e40cf88f4837302e44c980d108be1174518419f88b22392093c20b040e08240e481cb1c390346068866d037502e640d8993280a0824103829d0386072c3b687650ffe17ac01680290bce06e405c84210ae215542dd852d092502e64c9893111c2264ca0287650412081c14e81c301721db40e585bb0a32155c3b9819f0372082c1b68127122626ac36f8a0d1406272420c8565109a229a0b8c2c501b5049e4c99405040e1ffc104829d038606e405c876d0396008c0e885eb005a155c24a81df148224740ee8993040e08249308a59118e082c14e81cb280a1db41b689d50ffe28a44988029003602dc139864714be0b3459789f28173264c4989405040e1ffc1049261053a070c3b9819f0372082c0e5876d06da07443b285eb005a008c10280290036156c0df85190b6e4d142b8849503be08bc12a80b704e60a3c1b780b91482297c4ea88c7123a09c452c40b993265014103820924c20a740e18773033e06e410581cb0eda0db432c80b913b207b448640b984e6166c4c99405040e0824930829d0172070c3b9819f037219641dc8171125a29ec4e18a6b03ba05ac0de86df024e1c9433f927282e30ee42cd8993280a1dcc0cf8209040e0a7405c865924c21c840f58a45149624644d981710f0a077498b41eb932650143b9819f040e082493081eb11922484532827183ba191a0f5c8a703d605c442e89090faa4ffa12ac8fd11b2236c47888e903d623b2117ca3d135e289451489cd03d628b20f6c9a713a227844f383bb0dbe1e145bc41bd83ba06f4528885914d506f60b583b903ba166c39087850e8a22c44548841037a21cc281869683d71b7c1a141df8ee637a20dfc4310cad06e63b2886a836b1d6c84041b3841608241cf8fbe83630e9466a419186ca06fc71a8366803b060c00e41798bb217ac36a417586d20d943208d9882d3188c058928282cf18bc1f685c51db5051e96b8626824b34345a785671a01048e30a85f9046618c2017c03d005d046e3b987650e1d022601e80f1005f1ecc1f9402b9f9e22e425b890e804b15942b7856b1a99007610582090e5e0db2001c003005602241618146800705a40b380030bd200bc1f483e71dd20b8429d855b0056048c044811b141639cc2b88a150c7a19bc432880507b2435c4d640038236000c0448537142a046c00180890a6a05a4092811b000600ac5058a0f140a11e431e8123011200942eb85df003a0fa48ac8159069208544a68229182105a66fa808882cf37fc092c11b0006022429b8a15005619c40b3847511ae23ec0924167824a115c091811b1cfa02c40578dd0805700ac4a680250bbe08a42eb801d02ce08541264167823600ac4a6816702ea132c001815900562534012816882cf05e4092816711a105e601285df04524b940ba89ed055e26520bac527011105a62ef82290bae007410a8ab6815b0a2c1af402b8112048c08d80250056179400e834921ae1f9c0968a1902d202b4001808504e64b9c0f89329019209bc1b18e2882d30224371834921ae1f9c09283e507d232dc091811b0bd200bc29b853525ce199c50a8a0505c20d3c609827114463a2c38c416797ea) (ReplayFast.packedGroup 6 0x24c21284290ba6178c6f78de30da6169c01e85fd0de237dc1f9870d104a00146d38ddb242600446de4271815e0a9c0d7859d0745083e0d780c1037e0a9c139836f0e6607bc0498deb1dee09ec71e8f8904e106fe19280af01660a9c0d7859f0b46083c1d483bd037e03041c28d1515e20c6422d87331bde07bc160842f1996378c70182ad007a17f41f989431ba506fe10781af037e083c1d48411015e0a9c0d783e31c0e095418c87371c050f8e98a81ae877b083c1d484110ab606bc3b787670b3a167c696853d070a06fc7918eb50e9e1cdc69b41bf8b42167c2479337037d0ea619281af094e0aac70280c11be50aae19282ab19210e161078411035e38140608254841f0a9c2ce859f070a0ea42b48563041e2f821d4c0af054e06bc2ce83a9077a0f8c1078bec87c716741d3820f17650ef62ce82c1041e2a5a1d4c325070a12cc05781af06de16742cf85a30aba0ea458083a705fe2b545708e7c87530a9c160855d054e167c1078bb1035e167c1d38be6870b02bc15381af070a0c641c28325015e0a9c0d7859d07460e841d483a7041e2f5a1d4c20f175d0e861b782ff05e6208440b880b0f920b0457b83a115950e8e5798d37074e0e8a1c2c2a70b3a0e141078bd087470b046664385854e167c2af820f179d0c9619283de8633167c5788d33074e0b0466542ab864a0aac25f84a7097a3c8c6af8ece8557372c25284bb1b6e357c6d642a7864a0a9c18c8563055606bc2ad87790ede1d9c2ce80af016a2abc62f83bd074e30a41668c5b0e9e38146db84bd1d7e10bc3454325834e06ba18cc2ab0b3a167c05a8c5485570a9c2ae81af05560ea42cf8c3685570a9c2ae85690b3e02d462c42a78b3e33b415382ab016a313a155c1af07520e9c61280af15520b1c5bd42a78abe167467741af8b3e02d415582a7035e0c64627855f188d0c662b4855d18b106be0e7855b038e06bc1558325054e0c641d185690aba1d9c0e3859f070a0f5c66b43a3839e156c0e381af05560c9415383190ece0e8c2af838507ae33421d1c59f072634ca18cce010b3e3a8c750842f084a3a6c74f84a30a7a33b2153c325016a16742cf83a3077a0c64750842f084a3a6c1538e9e877b16742d0859f18a2315423c8c4886330aac1d1839306310e8e19282ab0ab6071c0e781af1c0202d42ce8ea31dfa0ef421784251d7e3ad439e8c5f1a6e0a1425d8df327063c8a192c2ab0ab6071c0e781af1c0202d4057859d056a0c9475183bd074631241c98d36877b16742cf8c55072635321d1c59d0ac63432192c2ab015e0ad42ce8cef056a0c642ce859f0b46158c57043198b3a16842cf8d471a9a11e469b42b58b460ad42ae855f1a2e116c57b42b58b3e168c15a845b14690ad6578856916010aae2ad876f0ece1d52153c53d094634b2138ce9f1cca069c1798db084ab37ac29e8df283f737dc7258d9483db3bbc29e8f1683bf016c02941bf8b42167c7008b610d3e1bca0dec2f51bb506e673782f31bed06ce791830b1be506c60078dcb1b2a0bd46d0400f801e39fc1798e06833b13d457584ea832716842cf853d107104de02d805d00a504ce2fa85f91c0d044675f8b611cb9043e2c486c7258d02ee29092cc805b354c5f2401d87c604cc288401b80360074332868d003a1e9c09b40298e4e41ba011c20b040e06e200ec8e1003a02e415382b9037e26f200ec01d033e02e415382b9055629dc4c183a5073229ec1fa89e0803b149c153401b81720a44011802901a6007401688e10176285c08780230bc2102c2ce8457033e17ac10582050bb200a42f3801b13d627fc1df8cb502ca07ec5988afb0ae2067450186d5144210842de86bd0872082c102901922520bcc84c410f93fe116c50940bb837a2382016c01d11c211744ff401d803a00b405c82b3119d00b605c82b9003b067c05c802d032606c408881df003a27741cc82b513ed007605c819f03da06f400e83990562250200ec1e50b2a02e405d819f06de0ef446289ef138e197c00e81b313ea27f40b685611a7e1e1c12a810f15e907b60cf80b9121a0e6415a891083bf04440f680b903be0ad44b741ed822200b405c81ed055625fa0f6c193017204440d881ed055624120f6c0b903da0aac4b5801d12f507b60f28595017202ec0cf836f077a05b42b081df12d625d4461839d0cbe262c69f878715ea1c7c087c83f166a21841f387f90c7221cc35d810e83bf0aac05c41118362064c016819f06de02e41de88cb11ca230447a88db03c2166c061865f003a23c40b6856103be234c138839d11fa34fc3c38af50e3e20fc59a886107ce1fe4325864510e6043e35983250826044408786170631077e00e88f10ac205b40cf836f073206cc46f88fd0f2a1d1c59a83030ff106c60c9802d01722384158890112aa02e447082b103be04dc0d881ec8327064c09bc1370172237c15788ce8327067c1d181de805b02e401688f905622562016d347103600b209bc0b905220ac45f9402d8bb217ac01681930d9d00b61058205005a11b4434402d8f4a00b400d8137024109b619c815c8137026c321826c8877420c17b90588833079440644159aa60fa6395807287cf05b40f0854880f7017406b807b1ac10f9614082ce87c7143c5f286e505bd0f460788482879b1dcc3b28710842b382410a43c9806a01f2001c0031671)) (q (ReplayFast.packedGroup 6 0x942ad8de304fa13d20b3c02509320fac2ad808702ce13d40ce85d50b7e37dc703860107da20a44478691000a1bdc6da8e0282cf02cc003408782b2001c05980250ab61de43b787670b3a167c2d18087098a10a421786850e9e004c0578adb1e263bf47758e671e19024e2ad876f0ece07ba043c007016600942ad8167010e364477d810d05ee13cc5b08d70810f001c0598efb0072001c10c800500a6017401284990bee0fb441183dd0ab616842cf810d09e611dc5b0818b1cfe0c2c6eb808703da1eac07684970d22178c04983ca83df1d3c009409381260e8c31c83a083db093c4a440878432014c01284990bee0fb441192210806167c04381ed0746104c1278bbe83db156c3b787670b3e168c210874f0ba6004c05a925c8317001401284990bee0fb4412921300220bdc6c78f4882cf001c0598ecf02ce378c13e873b04e20bdc72e416786163bea059c2191b4d001e059815903de001c6e780b3056a37dc0c58de3000a00be6a08de7004a12642fb83ed104648842088df30c2203b43ed8d95104a484c017818700261ccc701823902cd062e00381ef016635046f382b51c8a06266f984f90b3a16842cf8cf719f209542d384231bdd02ce0f78007056a00940ea81c70312062c0598de2831707bc0038d671b9e001401284990185062600381ef1ace373c15a8025093213746f18005018706fc9f84007800e0012059c4e902b9001e15a80b30186009426e810d000e08cc0ea81c703da06240c541ed8b3e2efa0c5c2b50186009472284dd03da062c76c842907c610bc77e41ed885207b20c5c53d056a030c0038233031613e42148ed2831716845de41899a820572061c0b3021a0ad400381ef065e00942ad85a10b3e168c16884ed0b822d840768021081210f401d85f90466009424c83ed104620b4179922124161f2c730811500c2087c0cc885f0f5a06240c580c305510b4615a80070466009424c815905a20b3c9f882811b190b4615a8159016600ec2fc8007046600446bc805b00fa1f0c44184410c5d02ce15a802507be13a42708007046607bc16886f10b3a168460c80b285a300941ef84e9000e16742cf82d1034e004c36384439b4634121dec2390c610b4600285f90246220443e882b24aa1ec474d8ecb050a1cf41688b990779110633e8eca887b378c1798e5c882313e43d640138b3a167c09280130ac2157c5aa440785ea0c1c72c43e787ce359c1168d6a87cf08dc1208dce8367167c2d081b11bfa06cc6db43e38b3a16841f184391dde3bb42d384f919f10f8e2ce859f0b46339467185a703d90ef675c8d1b1c6d0ea628f8cfe86231a4c34a83111be50e9e31c863b1bd6346c6e943a38b42167c7328dfd1dd90e862d0859f1cf637f478e43858d221a4c5758df28633381c002855b0ef21dbc3b3859d0b3e168c2178def0e9e1a147018adb0e6e19ec0578ec686232d846eb42b595fa34ec002823903de0c442ad876f0ece1d3c15a8e030cfa1cdc5f842b59a7607643bc82a306220e140028319074208e401284990b3a16842d1847501aa02c405780e51b32176c6df840705023b946c6806105690e8669d8005047216742d18475016202bc6df8281074506de11c81b71c6e0f9472741b7847209d414982cf1d9643f40db941e863308e42ad859d0b4610d468d83a115b61a0c05880af1cc60c6470183a384ea393a1d0cebb1bde1c741674385800a156c3b787670b3a167c57e842f0e9e0c946f78f0d050219f439b8c631aaa353c05a856116d90c96217842903b216740e385a315b61a0c07580b1015e350473183191dee10fc77243198ece1dbc2ad874f0b3a167c14087371cea156c3b787670e9e380c33e873716d90c4600281331c0e0c447678afd0b3a168c2178f131e922b6c42d8281016202bc73143118486009424c844b105a1fa418882811e910b066ee8d6e856b3d2476585f528d90ab677c8e530cfa09e4149883a855707642ce81c70b4603ac56d8d7e854f14d41a64271804a156c2d0859f1bfa4a2c27941ef9a7609f4012855b0b42167c94581ef09ea1704107c609285907be945821302b2001401284990b3a168c57e80b108ea2b6c75d85a91afd059e33e8166835f07540e3816281673b046fb82cf05023cba02cc239000900960128da7000a08e405980590b3a167c0d741bf843236cc11e8d66835f2c4c5e88561179d02ce01281af0c0e02cc2538442835f02cc251849b094e00940ea87751b5a3b040a88e831b4e1cec10c8de3065647e41738e5c8167009470280b31d7e12f42578db71e2e0544745814f1b0200146d38ed11a4902ce0128e050c0e02cca148db681670094702847f15750096012855b0ede1d9c3a7402580b200940598b5a804b16742cf8025035e15742b18b68835f167c2ce802516ca15a45b140b380b216742cf80b316ae2d62059c59d0b3e15b42b38d2c80b306fc0d780591df20aac2ad87790ede1d9c3a78ef7000a1a1c39b867d1a7101660d781bf064a0a9c02c855b01660a9c13980930ba6481c0d787670ede1d3c21282ab015e380c6f78e070e6e0ad413840598616016413d8f48835f06fc1928e05035e129c25e8eed08523afa0d7c1af1c0a0c9405782a70b46083c1388319055a0e841408eb5012610940f78f0d074e2b4c22d8cc8855b06bc060820f04e206fc1928deb1c06) (q (ReplayFast.packedGroup 6 0x4c3ba832f0ece1c440ea82190656071c4448c928027003439d82e905f6086419782a90c121dd40ea832b0d4250b416f400d801a004c002823b1b4d004e1978767038e22240128013065e003419e83410eea1d9c0a78713198900be6f984f90c65004e012807701fa00341a08007001200bc70382fd1bbe00cc0d584db002500ce19781ae8027001c004859d0b3e1644090873300660144009402f860209146c84013800e00247248df31c0e378c1c284a9278d00360038009002601840128e4900ee03f40178df31c0e18cc17e8ddf0356003426d814f0242359c019805100ba378c03e84a907dd00360308025000e00240178e07002618cc7248df3065e1d9c2d08775001a1c4c27c86fb19f900be030802500ee03f400380091c92004c197830105f23c8c5af8eb30356024c00684f9005e12642728ecf0c0a00fc1f9882910a614946748004805f07540e3802e8127001c00484db1c2901de0f681ef1cfd01866d380138026018417f83de80c3004c6ca8025000e002419782550e9a018403b84e31bc600f46fb800500221bfc6e440778ece1dd438b86d080c30cbc12a8007001200943a6859d0b3e13640d68590804b009470383031b29009617f83011b95004e197877503aa0864195876700261c440038009195e0cbc3ba81d504320cac00980250019010e2728120805f04840218162804b0cbc3ba81d504320cac00981ed000e002472481c7000a1bfc01783011e4639fc0d480fd23da0b7c0b1849915f217747678bdf1ada0094773402f800a1bfc00380091c920cbc3ba81d504320cac0e38df31c0e375c24f81a901fa47b416f816315f217746f18bdf1ada379c012c87f2535004e1978007001247e468c8aef1bae0b946ef400d9e6a0c046fb4007800e00940ea81c70026024c086800d09ba057a006c007005e009424c800d000a004c6d3823301260bcc72a810d041a17e42cf85a11bfa3a2c07882550eea075410c832b0d420b741ac8e3107c200ec03b8d7303fa3a0c2258d41104620b4742920b0fd201840cc911704ae0052049c02f000e1dd40ea80131b4e08641958005001a17e40fe8011004a12642d083df09d251648fc8e831d1639541ed844b04b21a6c411847b1d0d00be003877503aa004c6d382190656001400682330022009401783df09d213848fc818b0dfe0b9c72e803f1b91004e006809305fe024c009800d00ee00942ad85a10b3e0f7c18082e71b2203b473f40938026003403b80071ae63a5c04983df02ce0bd472a4167804a156c2d0859f01db37f40a784ea8127009400380130ab604340c684f316c23952009c00d041a004c0038e97000a1de43b3842f1d121a14192401380260f7c017c2ff0019004e0098d41001a1dd400387670e22009426f8d27000a33a4017830105f2024c0d38eb2805f001c0ec81d5038e073c7428e8b1c5210a40c98e868027001c00680771ae60c046c8400d800e07540e380ed04fa056c00980ed04fa001c0ea81c7005e001c00980ed0e76003474180c105f63a6a009c0ed0e76003400380131d060c0c7674013800e156c3bc876f03b21d9c0e38169085e1a143a788890546004a076c00d00ee359c6f18319004a001c0ea81c709d200be637815e801b01dc0028025093217dc006803d0e76359c01783ed112a03b2017c3df0e7600140128da709c200bc6fb400d800a17dc012849907e620a4447800d01da059c6d340ed800e376c002802509321d9c2ce87750b3e1c4470386f906223414685855f23e10036002802507d601dc003855b03aa1d9c2ce87750b3e09f439d80ed001a369c38884f3031a2d8473f8e551ae20ca437c92e31a0a02d46d140ed8e7609f400285f7004a12641f983eb000e156c10c80ed09e62d8495c8d41031a087c72a418d800e0ba417b8e9681db001c3ba81d506561cec00285f7004a12641f9882d0f960fac076818d04c60944154426384fa00942ad85a10b3e37f413184ec8553030472c42638c12001c3ba81d50656081401287790b42073c2d186a105be0b7400c8021042e1024312833304c64aa429a805e81db045407680ef01e218445508e6a84a31cec00382e905de0304740421f904a484c411920b002208ec31886f91cfe3b9c18a821e82cf001c6ed80771ace00142fb802509320fcc41292131046482c008823b0c6235046f38335043d01de15483df0e7600140038025093201dc28c84df02ce3a0c0fd88a5007209245ae882d28ce370a0b3c02505520f7c03b84df0e760014008825102ce1be4180880f1bc5059e15483df004a01dc26f873b05a2001424c8ecf1c0e229401c8b5d105a519c5af407780ee059a168c077000e00940ea81c728e10ad612881df806a01f430781de8553071c0ea8077000e04340ad427184e200f401c8d6284e336b401a8d7884ab09541388da505f236a2138c2ff060a3a0212acddb1b2a0bec6ef41ef8602375a0f6c2eb05ce381a0cec4f9082220cc6cb4013802602bc58f418b85ce39ba0b3c007035d014e0298004816739741798dac810f101c75982ed1cfd001e0438007004a156c3b781d50ece059c0a680b3160607ba0c4cd9105ea35c20b3c167041a021c0038219004a156c6d3819c82cf001c10c8da702ce021c012855b03164a2c0c4819d89de11dc0d94189810e37dc00382190c66349c0c4418b810e) (ReplayFast.packedGroup 6 0x3c0308007001239bc6fb80571b7603f470a8d83000e002424c84e51d8200cc5ae8d2a8067001c00484e51d8212646c1803727a620b43e187af04920012007c043029a0f7c01287670eea1c3c007803300af009479a830b1bed00ce2ce85a11831003e012800f002a010c3be81d900b213f469d4025802a010c0038009099a32543a680250066024c02b80051b4e00440598df31bee378c255803d0bee0fcc411882d104a48843e192130822379c05e8bdf0ba2021a05ec1bf03be359a059c043002a001c0048d19192a030202bc061002a00cc00380091a32010c64a81d5038e015a049c033002a001c004874d1a32010c64a806103aa071c27186070daa1a8402bc0bf1bad00ce0038009085610c4219820d000a369c5a48011046600cc7658eb91d7619ec317887d24aa3102019c0331b4e00141198015000e00240d684330e9a10ac167827307660d640db40339b4e00141198011041a00540038009035a10cc5a4859f0b3a1d3421885910932009401d8d1900c202cc73d8e6907e619ec6e24025802a001c0048d1907bd0056021802500ae00541828ede802b024c6d3800500ae08cc021802502b2005401a8ea300663a9c75884a102ce048474d408780be1bc41de4057802a010c0498025010e00d46d381671be605646fb84a10b42168c6fc8df31bce380c6f184110bfa00f42e64025812600540308007001200946ba8d671ae20c146b184e70d5500960498015000e0024012805709b2139c75384c91bed015e0218061000e002402b80bd07be05443558e6e817b024c02183051c5e3a9a02bc093002a010c7178df6804b024c02180250c52021a012c0bd000a024c6d3823d0022010c03085f900ae043401280c30c6221e4441920b0fd2352421b8313050a1512061c23d0b3a16840a340bd800a024c6d3823d026e005400380090932139c27183df07921f0c41688a50b96378a049c0150126381c759830500c239fc6e580fd0086001c00480051c2a1264272814d1d9e36441248d89050a3d22049c093017901f601b805b046201f205ec0611cb200546ef830b1b5203f40218007001200140088e1502a213940a68ea71d3635d437b84b5274e1502049c0c30d2600540218307061236540b38de30c0212a40028093029a1bdc6b384b51c0620a439c8bda805f355c34980070b2618cc017805d25361204200852300f21bd407980f5017a116c0f292890b65030e00a80351be63c8c1838ea2806b001c0048477099a39240d9401580c2001c0048015006a13345b08e7e806b005413e8061000e00243b78767038e073c0618e7f1cd639641b4941d1ae200146d380351cba50dc21686891cf60f5c33e8196806b08f4008827d00c2368401a8114818700143b781cf01160dac00a8043000e0024061941d008a4ccc10a85f11e9234ec21582ac81871dbc0e7808b06d60054003800908660014008804304fa030c7918e531b223b3c96083e10096229410a8f49104638b49058c85047a4d3c348831305b9030e30480c2822b17dc25580ef98d22292061d42d19a5005639d8309011638cc100801481170a2410940158b3e168413e80c31bfa1cec1848eb11d4612b4078869307c200142fa801101de32143ee8823022a35d401a8137114a005474d808b08523a7a08ac59f0b4209f40618dfd0e760c2475184ad0d260f84002928b26663a6c2e883cb17be3a72077c63b1d61030e0308e5906123682021c00d01863a5c0218e81060e0c240774043801a010c08a92871bb5045600680c31d2e00142fa80110b3e16840308e551bfa3a2c34983e1000e00240fe81671d0612a42158e95089604547434167800e10cc00440438186003474b80611caa001c00481671bb6183418583fb1b4a03f40d5804282cf3a542e980050022167c2d08dfd1d161a4c1f0873b0c163a0c91c8823190a38c41438359248a009c13741159d5a208a061c00d00c23954003800903aa1dd435080051b4e086419591f905ba030c12a8ddb0e9a0d641198e31022a181c7418e9504f60b3a08ac6a1000e00243b3877500be1b5426c8716818700340308e550d421dd40ea8da704320cac10782de80c3003403082f105de0bb4061808701df1cec6ed40c39b9609f470340bfa83a0572043c00700121334002873b07be369c6f981511bee10cc6f1849d029a030c6b3406185a600340ea81c700c2043417b80871d0202fc759941d02ba001c00484d91c5d0306a0e85c8810f0184043800d05ee3a5c17980c11bb5021e03082f301de04341698007001216742cf8005262a06c464a84cd0e9a369c0dc8df30942067472b8d67037e00d402d83c90f7e1f0c918882d022a22940c38de309c61642030c2d300c2021c1ef412185023622076c3e700f9021e00380091a32003413e8087037a3a5a043c2d3010e0bd400380091a3200140088f49050205340c4843726fe363a043c007001209f472482031be61a6c04980070012346413e8e07000a04cc043814d1acd021e1278086812700340fd4087800e00247248df307c2004437b863110f201de43783a71c05018601980870e76377a019c00d1d0200966d481511d4e001c0048e491d4609f46d38ddf08663a6c24e814d16ba35d2009c63517d5003600680050e760c0c17d80131b4e12e4759828d25063b3c6b7882d0f86499c15a8d908027))))) (q (q (q (ReplayFast.packedGroup 6 0x224140827f04ea43e404d918d0bf2090c05b8f9b006e03b48b5842f1f3646348bb807b22de10a41f440ed816e3e6c8c685f9048603b406a84670b8601cc02e916e81db02dc060c29525ed02de14a83c500ce038c01a900901820bfc8a44089850209fc139827521f209ac344842f22d6026c14a83c5011100169d781e9000902268c685f9012210c48c480b7030e01bc80484bd05fe0bcc8a4911f01da02248bd406f812200bc0d1806f006902de05b93b90032402466782ff05e645242a1911e82eb224493c8ada82cf0aec15e8ad082af07a490c40cba2960c2c7f640bf848609047cc409b82ae09cc04d80bf04ee0a0c82a8f6921662f8c12780cb02ea059c5ff818c82eb09cc0ba40cb82ae02fc14190b301363da412786891e362f0a05fc09b02ae09cc83f8f5f210219f41278279209a2f8c05f8bff178502fe0ab908120fe17cc04d8f5f099e03540c4842f20e600e46928445017e2e4c83a903f08d601ca04dc15704e6066c13b828320aa026c5f18d99212e176c0d58bff0a1a03940658f1b213a2c3c21f90908337055c139907f210219f413c904d01362f8c6cc85db03562ffc28680e5019641e4587819b19cd06ae2678d23172506a613b828320a906761498000833741dc21c9074832f0e5c66341938bee384a0c5c141001d055e140827f02ae062c07293d9184e4e440c6cf271785062e140827504fe09cc87c817597c6133c5ff850c82af0a0413a827f04e606241df817503ee43e46cc9177231a176c12185f902ae3e6c39a803700f645ba0abc15703131a245c941758d1214320abc28104fe09cc032817501c64e4406e83d70eca114c0c4809b02ae45cc8bb916f156610e48f98bca83130a0413a827f21f105d69cb850c82af0104033815682db0c0c84141579b3202442ed815704d105560aa8143001d059e2388b9282af067c018822b02f60b5c0ba4153816202bc771413b876e155209bc7a70f8d04ce55c8ad1055e2a42098c54f04b504863938184822f2f6418582f32269045620f8552822330f461a851f187104262b6855f1699040e0bf817b006103e61e1812d001d03d60f880c9001d03ce358843b1f6d03c6242841c81df01bc035800e81db04243548d6481834204179911f063e0302061c045042d03068ff916f00ce08a431085dd044642048c68eaf05e60bfc88f9149113e0b743de8d6502b2054c28a917b02f6460c27c800f052a0a3c87c827504862df205fc24f0c2a31a205ec0530336003a004c3c5078600243e040b38e520e743a940938e420e0c5a3408d8ee6187c065840a800b00141984087800a1a8a03fc00510f5000e002800280fb00140ab4079800a16ba03bc00502610186002849080b7001408b4059800a023202bc0050c35014e0028cb88087001409d403b800a1f7a01ac00506bd00ce0028102805f00143db4025800a428a00ac0050d1d004e00280f8802300143bf400f800a076a006c01317a9002664c821b18f9001e0b687f8800b00140b3800904fa009403085a10b3e001c73f8dfd2581001e004827d07be018425684c1022100160028779000e1d9c3428011001209f41ef81d90b3a071c2d1800d24ce4a0c0758adb05563c341608eba801b00541468009808600340a8800d004a00541b781b30066003c7038d95005e1bc40028133006a37bc003c0070862002201ac01101e212b46ab83110076378c6b7882310522094422888f24260f4424086bf0c5a13fc01a403b800e00242d184d7084e337c21c8dea806b1e1438f80070b2619d433d841a805f00940d9800f1b2a381c256803307fe003401a8043000e00242ce8775183e135c0ac82711bc6359c300805d07e620b43e18079000e002406b84311bdd003e007830b07bd003e01983ff001a00d40128043000e00242ce87751b9600ec00784d7000a04cc60f86f102b200bc12492ae801f00946e5803b0066003401a8043001e4b04302815900fa00ba019c00d006a00942d085a300a600cc95e8d411a7600141ef802f04620044099830b0076015c00792c101dd015e00380090b42168c02b4053804a06cc1f0800d000e00242d085a31c0e0c446f386331b2a350425680051ace04cc0298823114a378c02bcdc709ae174403f4053802207fc03b4033804a36bc1858ee6805f00946c8830b1ac5003e0128ecf061636b2006c033001e00d40128007001207540e3815d00ae12642728053001a381c6f98de31ace180401c83f3104620b44149221108a1f0c4298411005d00360ea81c702ba001c00484e5093200346bc8ebf006e016494d805b10a9016601280591d9d00360ea81c702ba12640868025002a0dbc030800d007e18141f988231052488442980871e460c3c6c884f906364a6c3fe805d0a461e3444d84050c2e1c0a043c4990c0a00fc1f9882910a6021c6c080592535021e24c8605007e01f61f9882d00b71f0c1bd405383aa071c007815d000e002402b84e5093200cc012805b00a63b3c6c88b5d16bd014e0ea81c702ba001c00484e500a635e427d807d0f86220c04340538c06126401f83f3104a484c0498b5d00a5024e6be8087800a1bdc091405b83aa071c007815d000e002402b84e5006600942d085a31c0e378c6f38d670c6600e495e84b500b620b43e180ec80b31bdc0024057806600943b3859d0b421dd43878c3e8067) (ReplayFast.packedGroup 6 0x41b4179911484f70cb40bf8cd28263096c44540878262021a131d01b04f6098a13fd3330c121c5213ec0db266a028a13dd01b140e12f48f24093978e2e8c5e08093162109e60348dd884ef1dac3b0870e845708ac5dd4271800a2fe414d8b7684d709c4135423f847e24d213ac27505660b2c5604275960e0ac4646427184e20acc1658abe84e3322c1588b0484d72a6c5f74269a776097a131d1b1097e46aa12dd41300ce504406482a083ab075418282ed1fcd075688e82f3200d048e09181d484b350141dd4257800a20da12ac5e3056d0946002941e848b09041a14217809e085a0c0c1e124c504560c0811481eb0f1407a40b38f3a02ca120c9310035009610c802480ff0efc03f4079878a01e211dc6b7058508ce376840c81b7001406d4231860a0c1c800422b98f60abc65e413382660ac41638c74817f02fc7af824f20fd087e45e821e844f0a642ba84d50aa1087ea058cc684372a3c7d44187830e081c19342179b3a195210ac38125ed083e7cb824f230d023e143808e820b0414007420d837a2f043a38bac80df0434239806e84072c445e3838f175908068628239228d07f65ce8bed17d60fd45d341f983f22d4a0b9cd0d169e33040b981fc83ff2b14801907b05e644620fecb4f06ae32a2078c0f11a1907ee08d834c801300245e041f996762d541fa8b3683df344c5a987cf19590766640821b193905e627680330b8100ae0bc802a810f00cc04340e981d2038400741a9984207640924011835200420f6c0c5243107560ea8aff185d07a644b81f101de03d411341e58f321d520efc667190d07761ad83b283b7093c1218f6283b30e1c59340bb8f1a1ae438380ba83af30cc61c8521187907561c483871665073e0198494838f05ec1bc41bb83760ed204cc0f901320de20e2cc07185a0cdc60741038782040a0dfc219044a00963e08024824b308473e8c38805b00b441a4037808200dc0184109824a04245aa85611a0d06f65e38bc10ada2c42081c10302a904d61e181350062003c082832c8373012402941b7a5da4212009c013006613c20c9c03f0c2a08cc0c9418d831a0e7a0dac3390062004c0af41b38a524fe20d8c2210061061e0c38328835f07cc6a54199812e3c0a0cbc09704dd0636024816082fb02ac050839a828f11bc0fc4037867200da002c00504e6051c70b8a8b00e31e9c29380710d0d051e0029367209d043e3978bb481e332a40cc8c98801b051c00640e381de088a05bc0ad00b20612056c0e701be003a002c005015a199c9948bff01c502b61358c79000a09cc99a8197069601c2044c3c5053e1d6403581aa805301ac114400584e602dc014852703e601c400283450e8222243b19089052a03e404b810500820eb2002c273016e149c0388bff04d609cc05b852700e207cc01480050192020c0ba82a3256a176c3264017803e005a02dc10f02f900a605b829101720014139852703e601c40148317068a0b8c09693bb1112016c0c64029816e09cc293807117fe09ac00280ad012209cc05b852700e207cc1e280c901120a8c0d7879d073a00ec00881ab004a193401085d30bc6061437780f10da600a20d7c273016e149c03880c90546484422b8213000a024404480ad17fe07cc1e283b306ba00ec1e787a9049606b65e18bc7178a2c444218bc0816f02dc0d640a7975a39f45e04089852202e40d080a7011106b61398891015e00140d68273075506b60f880c9015605d20d5c025045103b60f081dd152d00763de801c802f005c07641a986aa1ba419941a3866a204a08bcbd9022e2a04855419b83ca10643ae8b4a83330fd46854197a66a1d9473b418d8f3a0eca0c4c42f0381061e37586e7066505d614880b9078a09941ae8339001d059e14880b90cd619a41dc811a81ab1e2c3c68d0881830d741d54005800a09cc10940b7a6ce038a04dc24f032502261e2833901e901ee0e281d701d5017602e807b231e1bec8c0407b8df21bfc8c2406f827e052c007405da296451c37b9142807b0f34a01403782f6003a002c09b006e1ffc139800500ba022491781c3270a038a01bc0c104e6026c1e2805d016e0a54037807b006e001421780d520e600f414b8bff20fe059c3388465032601cc309907481ab026c05b829701aa0302071c1671a69035697c8bff0f323792060c26b00bb001404d80c900ba0a8c073876507ae4b9463c405d800a11c400280e5006e01747af908120fe093c33e8bc280bb001407280d5006e0a0c7b490b3049e119c0399091085e01745a485c32119001605b8091013609cc0c380c1000a1ffc07193af10361a2456d40ed80420eb2002c0c1008202dc048809b033e09cc14a829700ce0014071c689018200dc78d80e318f216e493c83d71a121d8c3d180651a1e05645d08a9501d903060c380c102ea1a2404d87ff15b649e42074187806e41e4141909c82eb3adc04d40c18d1209ac05b80c10135048e09181971685048e1c6838b16a903b601b90a9050641ea05bc037035206d203dc0371f8e0a0c7db406f812201bc9dc4037850209fc04d829104e6463412180370ffe434c03d80c9054601c437880b7241621e409140b79ca206647cd8d1f22dd01ee140827f04e6026c01b87ff21a601ec217916b007e463430a8243032619c4044ce1f112101ee13f828104e645dc3448174806f)) (q (ReplayFast.packedGroup 6 0x138c27481f100be0d2c36083491c1605bc0a08153033e04ec945823481cf3aa4802815701cd08d608482cd04f608d2166d3671712055c0648c2a8277138c26893ef0d4e04ea0e3c17f038d05be26e84e903e2017c360834905864a2c2718e0b09a20d2c04683f902a6067c136811502de042411a416f843e328c091415380be0d2c0a9413b89a213a4a1f81f1115605bc1bc405f811a181c367870b09ba138c26884e9028e4a2c30386cf0d3a17ac02f82cd0102020c09d82dd02120ab2166c6070d9e17ac166408d815e0232166c1f1009a0c0a09acc191a1218ac685408da5161b1c17f82df03e213742c084d109d202341a682cd025a05740408083026a0b760588110826b0d349b382dd04160c7c190813501922e4216ed367117e3422046c4dd09a213a40f8808d09d2137436381f10b020bfc16f93670d5e1b0c16e81112516001445f8c5a85ff138c26887270852154216fc1f109ba160436186c709c6134427483f905be1abc94182ff05ba0ab4088808d8dc21fd49fc86e9161e01a404642dd868a0b7217fc4e909a2138c26e86c70d8607c42c083f905be1abc9419367068a0bfc04082dd06020bf437087f50dd22c3c046c4670852023216ec8cd05b90c0645f8d0285ff4d9c1a281f127f20b0c18042fd85fa110a16fc60703e24d9c16f814126660204166830506020ab45558a990cfa0bfa182c34d04160c7c19080dd026b0f0c09a43019a06110c45f82fd8a3e2f2216fc60703e24d34947815d01f204a409582df05fa02c418082ad03e24fe4088c00502210c0618081f126ce249c181c0a104d90c060f880b10c0e0574094812b05fa00140f893f9022222fa17fd0af20620bcc89c42fd840a0d3c90342fb97522e2c15c8a8c857b0af421a42f983964c6a00ecbe500390b16162839316390bde3b9875885eb08b4874426984d22aaa176d14520d60bb488942d19f3208dc8684235a00a039e83e82f32235002e11c800a802300445564037878200da05bc0e7016d02660f88098817b012405e4201846a080205dc5210175026e01c809a84632e1c584823117090b161ca8391170d08c635b82d082db0b141a887588197032c17a823102da3eda118c2fd05f63f22065c0cb046241c41848fb480231d8c00842f585fe0be4180900a8433086462542f18f2240ca14ac117050a306212fc3c3034a0d32043c50b0a12021a111d41304460a54019825e853b0efc1e28b1e84eb09d45cb8bf105722a72039c4eb05e2125a036d31900da01cc2e88f9082e30a740b8829e85e32c8427a42ef96162c6a175cbc717f62f02158cc7705960ac463f42e9858a0a72173c239049e3dfa134c24f04863d92122c6bd178d069e65281a680db4c64039824500da0a720b3c16704930b143ac423d872a0b9a10cc26904920bc410c903b047a4182173c37d16190b965488bc308be2f0216dc12109e50b4e1b88b3a818f031c1b142699896092413442d1872a420c167916c84930bb41838f8d049244f2166c513246a0d32161c6d705be04a40ae42bd820e1532134cf6b216a08f482542199ed60bc47ad41218f7a03ca008c76b0ee61ddc008402584d2194200fc2190f82089411180e3004a007c0108120857733748d190230952404215bc019004e105c90342b397822e8c5e38c0116210abe0028b76841b06bc10682598f3e0962106c20d016a0aba106c1af041a1e6412cd2f904b108360d7868927ee115c23690891926336c101c2030419071600281c4855f06bc9b393f7211234f46498cda84d3495c1f84259a6ce04ca117c6c30d960cca099c13318cd07d6333826883c3199c12c402f856e2eb419f8bc4801b00bc00681f502c604ac15e928d01f251d496f889105520b0c15041c5838a33620d3ca91175a0b345e141a3978619245e3415782020b7a006c1a302c2069c00681a302c24a348fb82bb05a21c5494b91f906d200145ba8b71045e2dca006c1a302c2069c0d18d9f02c24bb408e82bd28ea4a340ab82bb0fc61b4400682b3055d068e0b081a30e2a149c0f092ab02520b4c7718d5c85a707840f8819f031b02840c641e18346149c0f041a383460b6c16182d285b7068c0f0c02f1121068e0b082d125da0dbc01782bd057604340f987ed248222243ce81a305864bdc22b81e117022c2427b8b8683c3306461141a3800a2e045c28b8316122dc45be8a890a3e16d422f8865100a068c5c3839d16e60cd41ec41a38dba07840d142278e4e089a168c02f27e60b44169889085af0a8415442d3805e51d415e82d5255604b41508bdc85a34fcc01782c3112100be0b082bd26ce00bc98d81af15150b0e1048161255601240488338805f082402480911c560ce401742c1978a0cd45cd42bd83864c1a15dc16125da092a15bc33d06823312043c087001d03be00f818501dd0ad691a91ff0a1e14443108f2085672eac83d82fd2155032e0659066855f41a48a1830722cd07de0fb87a307a909ee13d8cc7072a2d0a156d12f204e0bcc85242ab978e2eb41bb8ba284f70e2416d4135826a009c13d800e81e70c7407941d583aa41fa082c00502090aa69b380a301b614ba0d2c7770ed21c3a0d0c1a50342003a151c3c30202474214dc5d125f5041605c89330566260a080c10102090a5e5cd8bf717890a1631b824304723e02141cb77187a18ac61d42819ffa) (ReplayFast.packedGroup 6 0x1c2c36b8007005a12649b3803b06964dcc978876317424a448ff84d501aa045a021c457002a001c9b3814700760d2c9b980350222048201dc007069a00ec09186c71ba900ee0038015069a115c197814700b602fc101401f814202ac19c4015800e067c0f88015023e046406280eb002a001c0a885350a66146422b85b91926045200ac213000e067c0be8535005a14cc00381f1028a0a9c9b992f10eca007c5418014803f4d9c22b8035106202b406f8059003e2adc07984d9098e0a6c1128759009a04241344035835a2dda00fc0d108620b6a003c007003e046401d8081262a00d4145834f04b6054a01ac01f00764c5406e8081000e07c402b83bf0d32010c01a82a1076609344a581c680af03741d583c1006a0b5a01dc0b1000e003401d801f000e0dbc28c85330a6a4bb434c824b037a2f1c1608bc1178a2c4411d8180807707c4003801f0232047c1b783b50a56003497685190a6a00ec075824b1296031200fc0b1000e007c02b869900ea07c40af81c901ba020c9b383b300f209c203ac007003e015c34c80dd010602049b381290765015e0038057000e092c4a5817c803f02c400f4057840a05f201dc45704960714053401fa6ce0eac00f808301ba00ec03c80a28077007c06e80830102001c0f89367039204d40af401f800e4aec093817c802b4d9c0a280f504e1001e058800701924d9c1384007805a07c49b38007010203940a09267029a20c402c818b02b2005400f83b3020a00da00fc39d0b120af44c64015876a162401d400781420dbc01681f126ce007c0868151027a047c08c8147262a03ac22b8431084a119c01d83bf06960f3c00a807507662af41ae836100ae1c2c03e84d5056a001a03ec60d00fa081c0b681be80fb4d9c003cab7000d01d61df839d044e02da01dc34d076a0eac77180b2803f07c400f928f005a4c5408d803b0696055c0f8815d025600b441882a103e206cc9b38ab700ea051c60c407598460a0c0c7403b805a4c5441881f1069a0ed41d587970e5200ec154401f805a07c40d99315106201f40a28535054e007c0cc80950bb6178c377807e803f02ac0f881b3054e0f3c0759367005a4c54418807d028a119c02b83b3020a017c150801f004203bc3ac837f025d015e1e7936706c205ec02b8105006201d40df80db0111055e10480ab04d901e60f880f902ea01e20a9c24d129504ee19383290c422e3209ac3ab03d6040a097c2991579001e5e28b11177e001c5e040d584320b14118400781aa001a08dc15d025a0954161411798962ddc0d1908122d63e6c5ae90d282170eac1ae817b02fe0d6c0d88e1c81a307340e581011541017e55b82ae805b02bc0688083023602c49b3802d01a2017c0828081021602841b1410ba6ce020c0f880a102be041419c405f81624d9c01680d1020a020406e808303e20284018805f025e504c080405f81420fdc068808101ba131426f814309ae020c016805f03e200dc018810b026a176c097808d26961d0408b80ca826b061c046812f849a0aba094c105020503460f8802d03120342093c209041606ec0cf40d182c6137c0ad402d815e00b408f811903e2053421780eb018a03444a5412183b6086a026d3ef254e09bc3968550805b0134016811b8c16275a016c02d02b210bc026807b150607c490680eb098a051408d8ab7040e038c42480c4823702c41574117824e0ed41d585cf02ea05ec0d882a4822b00140d440e7a6ce4834051402d83e200b49a68f9281671ca4712402d886600b204bc033011b504495a825b01ea176c0cb403380660bd48564033848608e4822402d80be13bc945802d00660d140904033805a067c019805f09de05041a6825f011a020c0f8848917ca03141bc921902fe025c0368232811b017c277928b011a03ca016c0332516017c27781f101ce160401680b3068a0e9492881170222438c002828516ed00b6073803300be13bc0418141069a097c08a84870912046c016883501ea081c1bc809f02fe0eaa08dc1f104160b841ad81ec822b07c42c0928b00be13bc046811b011a4d9c08b8637064604d408a82fc82374a2c9b382ad18322aac17881350dee2a641648cc481cf00cc945805f09de07c407383450cf21ef408d848521c604241568aab05e21bdc1428bc4823713bc3de8679010602040f8811b07660a5495a861d0446096a08dc6790732044408b40e781620ed2046c20b022a37f2019c05f09de05041a5808d033e02040f881a5022a0374050818b01ce00cc0c2411583e21234455837881cf037402c8036811b017c13b8e2500be0ed41d7811b26ae31aa02fc0af0c0e1374274805f09c61344073808d02c2020c0f8815f033e0ce408a8147025a04bc0949367283a2a8409d8ed719260a0417681ff05fa04d2046c08d01ce181c26e84e900be138c34c813b83e2057c094812d15420584a0e8147025e074c0e4829b0d9e07a4245810902a604ec1238aaa811b039c30384dd09d2017c046415398320ab2046c1f102be04b40e9816101060b54046874b0e9206ac05882a8827741ac88982f31ff50236094812d15421b3c34e808c81cf1374274805f02c2051c0f8815f025a04a40e881c909c6134436386c104fe4a5c5508555027607dc1b4821f0212039a09dd2970106149c046c1c9076a0ebc1b6820904c20ce202fc0af011a))) (q (q (ReplayFast.packedGroup 6 0x69a01ec2e9163d0076144828d003a01341e98dcd06ce4c1401e92c3016a01ac0a78623043e080402e8bc480d7013400e93f726b60a24106807300d64c6c86d4073845217443f2404d851a00741448689016a10c4212814d1b9a0d9c9cb81e5043e1a242368457065e080c10781090aae072c03d401d85120a3402480fd003a4e5c2df804d05d204ca00ec07d05120a34024807f0d1202d42189305042e4a2c3f2853f100637b42ea801d00e501fe03e928d051a0a246e6836b042d01f614683d301fa0a2400d80790092053c09f814b00b200c4106806b00f74c6c09940798ef61da43438007053901de0e181d102bd01d65738adf0a3e2b8a037c28b24f1019e0338063808200aa030c0670055017e217868880af00e402b40258bfa009202bc67d0be6001404d85c5004901560028c1c80a70b9c70c404d8baa17442e340438cf6009201bc21f02e61d1c40c4035987e0d8c9a6402d800a0b3a015c0070109006600c80210109007e03180d2802705dc021400d85a2093c11c8f708013023c1da4007815e007c0f88013005a1da432b8055000e00346b48008801b00340418013005a001c0a6802b034a506ca1288308057007c0f88013005a1da432b8055000e02c40154009982a1f041e183c5077e00240ec8521045500b60f8800d01020afc0648083002600b414880b9036a009c01a800700a6057c096813104ce09943264035852202e41a7402d816200340a082bf0522032407a80b9038e00b41a4808d10e100b60068141057e03d414880b9038e03240589267029a07c49b3805910e20de40468101068a01fa006c00d0162007c109832f0026001c9b3802d0696059401b402d816207c4073801f8162007c1e283bf013900ae00281d6803f039400f800d802602c4006401f885e007c0a080e901c200ac22b8141000e4d9c01683450696499c026819f24f24dcc1c081c70b22042404b8034809b499c1a58345029a004c003936705b200144b88283009a071c31b86790e9a0eca026c28303ae063a016d2670282053400981f126ce00b40cf81c706e60aa4046831f1a8a01f2016c0c1005900de00281d70506048401b401f81be001c0f881b9002600ac0f8815d26ce041400f402b81ca004c00381f126ce037c04f80a9037209b49fc824100561abc615402380ae0e1c16940158c7600ea009c0b10026499c00a93670046032429380a2804707c400a80050026053c0a181590106020402f8103004620c402c837900ee02341268b768047004c041808102b2001402f8103002a149c0038e0f0142174c137802c802b004c0ac9367002a4b7c552801302b24d9c002805f0506005496f852d029e020c0408519000e040c011804d01864a0c92e82bb263e098a02fc20700bd008e0f880150046004c0418143029e01bc418934526ce0014141815925be14b40408519000e040c10a804d00c21b4415d406f802a008c009815925be053c0418081000e07c470793450bb2040c1d88c6f019501366268c1716f630945948709188900560098023028605640038539002a0014154805f01ba004c0ac8e770ec60efc0a181f102aa0164026405f840a0934499404d86f2041c0328516802b020c0f88207002a03240628f0b28222c6409d4015a826081c0408381002a08a48ff85dd0c42013428b4015a826081c00381f1248e005408080990829013600381f10702073a016d36704f9008e0728012802b0c34923401383e2004c29380e70026001c0f880df002a00b410294652842008a016c01501be115c00985270a6e14640039367049600145ba8b7b16122e0c5c081e70f261b142b58863249603dc5b983c100de24cc0be401588ae004c29385370029004e009802d009a07040db404d88de004c016800703e24bb4261402d8026092c15740138426004c54181f1241a01ec016834501c6017a016c1f101ce004e109846f000a051401683bf015a07c402c834526ce037c0a8832f000e10bc2188539050600dc55b80db1866098c00986d101a208a4112879d18a600840778759010e013201bcb8516f62c2405d8b80805b115c197851908de0452011c1b902f9005619785190229004e2e88e0c800f02bc01681f1000e0f0c0968059002a020404180dd01ca008c1028031006e040403a807902b25074009407986520bdc09d407585120ada011c01501ba001c09681f10786016403a8079010602041e181f1036a081c0114079802a001c0f880dd010204b41e1805926ce05341a4834500f2081c18f8037016201fe1d5837300fb0754002828280f302c41a282a880eb005406e8007025a07c41e1805902b2008c103801501ba07c40408007025a0f0c02c803702b203940418031020204ec3a0814f0a6a03e40588373021600bc5b74023862607c4151824d00460de200ac0b126ce041403a8119023e001c0f880c501f200541a287410d3207742dc401580ea07c4003812d0786016400a836280eb001c0f8812d02ba14cc28c8e11065e0b8c08a845701cd00569b382a90442028a003c0b1002a03740418081000e067c0f88075012200dc19c808d19c101d600a9367026209c200ac0b10029016e3b292f280af2b645a140439f5a08dc876403b8bf62bb200ac007033e07c400a818d002a001c0cf81f10076070497b807b02ba0164063403b842607c400a804327f2) (ReplayFast.packedGroup 6 0x4eac6f88038802b00c400282cb00560ac49d58ac925be1bf459f8ae315d22a1400a8253027222ca00acb3f150a1bf457492df15c64eac564931915b61f3a002c03f000a30ec6618bc30a4e0ac49d58cab002a4c640208d1100864b7c59f8d0915b61f3c5a840439a1e0fd41a28c9a80830e9493a81c3051e1d64025941b1681005601f8cc3000a30ec00a8df11a21005601f8cc3000a30ec5e182b1275632ac1be803f1986001461d8bc305624eac655825300820054408404186ae010200ac03f1986001461d8bc305624eac65587d3002a02d45a887cf00de342200ac03f1986001461d8bc305624eac6558ae508ae036400a8041816a2d4200ac16b1aee065400a8d08807f0f1c0d3403b987e14e4000403995862b9c56483f515d100d60f78d0a80670974087402d848a2eea014c34525bd009605a802a803f146401a401d808a013c0b040018056001c139801d20d200048a7823f059d0006217801d20d245942ff801b04e6007c7c780fb22b6458c11f80a5085245546208639111a221c3f49153115a01a41fe83630001007600f8f8f008a01848b190c70c2a0a248b290f500b2007200fd16322ca007c8ad867b004a02c43448346803f007c217914e804b009422b895b01b6001461d8bff27161d7c0144025a2b6035c002802d00a9007e02b916480172b9c5748ae315a216945424001804a3fbc7ff80331f6a00047fa8ffd00ae007c7a6888501ca188c90f920b1f96002c0458fd6806700147f7803f1ffa007c121854b1c99007e0008ff5000a19f400f4025800210bc7fa400180023fbc22b803a80033ffc34080011fae3ffc0128f4d00560a247da83e5045a019c7e540259ffe015c7fe4001800a3ffc0008fb5007e0092000c0331e9a3ffc2fe863b000a1944442921f1ffa3ffc31d85fd07d60004021921b05223a3a019c005007200cc7ff40019fde3f2c02d8fb50cf60004144800d033a3f5a000cfcb0c2a3fbc33d800d003a000443e8291052649547eb82510122087200fc01f084a3fca01dc03b1e9a011c02080610019010601d8f4d1ffa10a47ff8ff5000a3fcc31c888700ca3fc201dcffd1fea1a0c06b868900aa02c4572402da6ce2a9a015c00516ee001401582cb000e2a9a015c02b001e001461d402b800e00b2014c653024900762f9800d249900562ad8cb4802704b4001400d801a010400380190026003c15882e9011600340078007003201043ff802b05d2005403780da802b2b6c23a8b2a8027001c00c804c801b004c55b800d002a007401d84c10096506c029401d802a004c0068ab70096506c029802909823d4a00ac01d00272adc009824f046e4a2c86c4013956e004c11c928b1ee5004e55b928b1f3d003655b801d002a0034009803b00523d4a01dcab7047200a47a54015a62a2ada009c01d000a2adc01d804b0026506c029808b0e7200547c1403b803a001455b85f7047235bc41392550116004c72f8f6c803b001455b824f046e012c98a90d121da48a4a0d808b00a642dc39c863b003a00ec7e9405b8cf6064a02cc879243e482c00540258c760092014c00700510076003801c80130be40044037821200da019c63b0065014665e8bbb058e2b72019c681004900b60028d2116ed007e2fe82108023001c099400f80be07cc67893970a4e1e9c97c868917fe19940ef801100a204dc0d7814d028200b41df9367262a0164020801f0862003c33c82d917a60d4c3688294805b1a245ff845703be199433086630f4e4be41df936700364c5402c8041003e10c400781a10cf213d40bc8bd3045e060c139802d10ce00cc0fc80f103de15b41d4402d805a2dda028ccf10a4e4e5c0f9931517fe077c3d38ab704ae00b61a98399052d00463d38011193e095a008d39700220e64038401197fe1984331868927ee4e5c0f99367003600b400885290dc22e8413c81b300a2135498a860c805b2ffc3d381f30cca198c9fb81af154601740a8806b0a4e4e5c67883b304e61b4402d81f91906044c016406b9be2095a02ecba127f248ec566405b986633d46798c9707320fd4653405180a2134c980402da07200b47aa903700be015c809402d805a017c809402d80ba016c0168fc880bb40dc02d82431f91016e02d92668057005c015403d800e00f4099405ba072016c02e9012807b001c0228623003200f202ed0370cfa17cc00282891fba35ec442921f2416002c0b48fd480b7001481b85f700b6407c81c867d01ca0a247ee8d7b110a487c905800b0c463f5202dd039206e1a0c2fb8005008a0a247ee8d7b110a487c905800b00c23f52026c133007b07840d340298426007600e804d005200c61a281a6805301e40268149027a00f405e85bf0ba205449828289051a00a4018817103f60a7a018c04d02a2053403c8149027a00f405e805900360a34144801d260a16fc2e885d50dae00a47388375009200c407f81cb06ca2c7c9b992f124f21f8c13a876304d64a4435b803500a6024a01ec04d02a20a241468049023200f402e90db02ce016c124405d809a16fc2ea803d0dae0a349828049023a375408c814d003a0a241748b1f04ea4bc493c87e303221e0413586b700a60bec0fe82ef01da08f40b587210ada2daa01ec04d0092046400e8289068a00f4026834500f2052409e805900360d8c00e8221163d013614693f3003a)) (q (ReplayFast.packedGroup 4 0x115c05f801c8027009400880050cce4e2c00280110cce2fd4000834d2776000c015801b075e2f34145935500da49849a68be5063e0d8c01980130da211240848591003e4782001c0050022199c00b80628003001400886670056006c000922f24c20744067825304ba0064344800d08ae0aac00e8bf50ebe000c0178519014d007622482b28033004450d8004802b2b8c5e082c719810006002801108920054000401380a200b435e8012802b09640024013998e0b1c57440018002146400880051436004c2948051005e009413d800b15222f145e3819b1781004e0178001000a004450d851903c60094005c00b058e11a466240018022001400d8bf5002600040138021003205841b180ff005e0ad401d4013800a11240084001802200145fa802b0052004c6498001002a30641638074802b47fc00a4013800a00ac34484570cce4e2c5fa801b03ea4eec024801d002601dc0b0931b26aa01941298be505660b1c03a823e80531a2422b866727162fd400d8bad198a331c6608029191e07d49dd8049002601dc5a193550f9e3282014c313067647fc000864f002b4fdc5d04005834e001400a8a91006200a4172802b05722e3c9d580b5005637c417540318a4e00ac00a800515220ae45c793ab1be20a5a00ac02b000a149c15882cb002a) (q (ReplayFast.packedGroup 2 0xf4197801b04060034005831f00124dbc01a852100a2004c12980370aee01d4163864e8027146433393bb00da4c6c5f280cd003d0026143800880070014008802b143602d4001851900020cbc00280110cce1a245fa875f08ae002c101400380260094002802b00220a3c12e82530006199c011938b0d12) (ReplayFast.packedGroup 1 0xe001400780050022199c3af80050022199c9c58025002a001401580110002000c344845727ee373497c8bf5069a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31896 : (runProg 6 (evenMask 217) (s31896,get4 s31896 0) p31896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h84 h88 h90 h100 h102 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7117,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4560 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),Z5325,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2549 49),(R Z6226 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3799,(R Z7246 u118 118),(R u76 Z172 76)⟩,⟨(R u24 Z1089 24),(R Z4751 u84 84),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2107,(R (R Z5471 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u24 Z2875 24),Z6452,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4122 u84 84),(R Z7459 u118 118),(R u65 Z446 65)⟩,⟨(R u26 Z1303 26),Z4897,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2204,(R (R Z5779 u36 36) u100 100),Z2204,Z2204⟩,⟨Z3092,Z6636,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z659 79),Z4300,(R Z7724 u116 116),(R u79 Z659 79)⟩,⟨Z1509,(R Z5204 u84 84),Z1509,Z1509⟩,⟨Z2386,Z6008,Z2386,Z2386⟩,⟨Z3264,Z6786,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,Z7158,(R u65 Z25 65)⟩,⟨Z960,(R (R Z4586 u36 36) u100 100),Z960,Z960⟩,⟨Z1923,(R (R Z5363 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2635 113),Z6276,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3863,Z7278,(R u102 (R u70 Z277 70) 102)⟩,⟨(R Z1179 u88 88),Z4786,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2140,(R (R Z5653 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u113 Z2947 113),Z6508,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4170,Z7587,(R Z510 u90 90)⟩,⟨Z1371,Z5075,Z1371,Z1371⟩,⟨Z2254,Z5833,Z2254,Z2254⟩,⟨(R u63 Z3128 63),Z6670,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z705 70),Z4360,Z7755,(R u70 Z705 70)⟩,⟨Z1536,(R Z5245 u84 84),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6120,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z6847,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3686,Z7181,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z982 24),Z4650,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1989,Z5393,Z1989,Z1989⟩,⟨(R u113 Z2744 113),Z6330,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3895,(R Z7329 u116 116),(R u15 Z318 15)⟩,⟨(R u24 Z1196 24),Z4812,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2156,(R (R Z5713 u36 36) u100 100),Z2156,Z2156⟩,⟨Z2994,Z6552,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z599 76),(R Z4206 u84 84),Z7633,(R u76 Z599 76)⟩,⟨(R u26 Z1409 26),Z5137,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2303,Z5856,Z2303,Z2303⟩,⟨Z3199,(R (R Z6704 u116 116) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z743 79),Z4464,Z7802,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6158 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,Z7048,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z7224 u116 116),(R u1 Z104 1)⟩,⟨Z1057,Z4692,Z1057,Z1057⟩,⟨(R (R Z2056 u36 36) u38 38),Z5415,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6416,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z386,(R (R Z4010 u36 36) u100 100),Z7382,Z386⟩,⟨(R Z1286 u90 90),(R (R Z4863 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2178,(R (R Z5762 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u127 Z3050 127),(R Z6592 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4252 u84 84),Z7678,(R u76 Z615 76)⟩,⟨Z1483,Z5182,Z1483,Z1483⟩,⟨Z2352,Z5958,Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6757,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4502,Z7845,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5303 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6194,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z7098,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R Z7126 u118 118),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4566 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R (R Z5342 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2576 113),Z6236,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3813,Z7253,(R u1 Z212 1)⟩,⟨(R u70 Z1108 70),(R Z4768 u84 84),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2113,Z5504,Z2113,Z2113⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6468,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4138,Z7482,(R u65 Z452 65)⟩,⟨(R u26 Z1307 26),(R Z5057 u84 84),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2218,(R (R Z5783 u36 36) u100 100),Z2218,Z2218⟩,⟨Z3096,(R Z6644 u116 116),Z3096,Z3096⟩⟩,⟨⟨Z678,Z4308,(R Z7728 u118 118),Z678⟩,⟨(R u26 Z1513 26),(R Z5209 u84 84),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u102 Z2391 102),(R Z6020 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3268 63),Z6811,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7164 u116 116),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z4626,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5369,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2656,(R Z6288 u118 118),Z2656,Z2656⟩⟩,⟨⟨(R u70 Z285 70),Z3873,(R Z7285 u118 118),(R u70 Z285 70)⟩,⟨(R u24 Z1184 24),Z4792,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2144,(R (R Z5668 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z6518,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4180,Z7611,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1390,Z5081,Z1390,Z1390⟩,⟨(R u76 Z2272 76),Z5841,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3154 127),(R Z6678 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4424,Z7762,(R u70 Z715 70)⟩,⟨Z1546,(R Z5255 u84 84),Z1546,Z1546⟩,⟨Z2466,Z6128,Z2466,Z2466⟩,⟨(R u127 Z3300 127),(R Z6875 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3703,(R Z7186 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z4660,Z986,Z986⟩,⟨Z2004,Z5399,Z2004,Z2004⟩,⟨Z2768,(R Z6338 u116 116),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),Z3955,(R Z7340 u116 116),(R u79 Z334 79)⟩,⟨(R u24 Z1200 24),(R (R Z4839 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2166,Z5725,Z2166,Z2166⟩,⟨Z3005,(R Z6562 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z603 76),(R (R (R Z4213 u36 36) u84 84) u100 100),(R Z7641 u118 118),(R u76 Z603 76)⟩,⟨(R u76 Z1430 76),Z5147,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2319,Z5861,Z2319,Z2319⟩,⟨Z3210,(R Z6712 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4474 u36 36) u100 100),Z7811,(R u79 Z747 79)⟩,⟨(R u24 Z1617 24),(R Z5286 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2516 49),Z6166,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3417,Z7052,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,Z7233,(R u65 Z118 65)⟩,⟨Z1070,Z4704,Z1070,Z1070⟩,⟨Z2065,Z5436,Z2065,Z2065⟩,⟨(R u127 Z2847 127),Z6424,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z397,Z4022,(R Z7392 u116 116),Z397⟩,⟨(R u26 Z1291 26),(R (R Z4867 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2182,(R (R Z5766 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u127 Z3061 127),Z6602,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4264,Z7692,(R u15 Z619 15)⟩,⟨Z1496,Z5189,Z1496,Z1496⟩,⟨Z2360,Z5966,Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R Z6762 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4512,(R (R Z7852 u116 116) u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5307 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6202,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R Z7105 u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R Z7134 u116 116),(R u1 Z12 1)⟩,⟨Z887,(R (R Z4573 u36 36) u100 100),Z887,Z887⟩,⟨Z1871,Z5351,Z1871,Z1871⟩,⟨(R u49 Z2596 49),Z6248,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3830,(R Z7263 u118 118),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1129,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1129,Z1129⟩,⟨Z2131,Z5601,Z2131,Z2131⟩,⟨Z2912,Z6480,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z476 26),Z4146,Z7573,(R u26 Z476 26)⟩,⟨(R u26 Z1314 26),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2237,(R (R Z5787 u36 36) u100 100),Z2237,Z2237⟩,⟨(R Z3119 u116 116),Z6650,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z693 u6 6),Z4326,(R Z7732 u118 118),(R Z693 u6 6)⟩,⟨(R u26 Z1517 26),(R Z5218 u84 84),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2397,Z6028,Z2397,Z2397⟩,⟨(R u63 Z3272 63),(R Z6826 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7168 u118 118),(R u65 Z34 65)⟩,⟨Z973,Z4634,Z973,Z973⟩,⟨(R u102 (R u70 Z1965 70) 102),(R (R Z5374 u36 36) u100 100),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R Z2671 u36 36),Z6304,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3878,Z7289,(R u102 (R u70 Z289 70) 102)⟩,⟨(R u24 Z1188 24),Z4796,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2148,Z5700,Z2148,Z2148⟩,⟨Z2971,(R Z6528 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z550 79),(R Z4189 u84 84),(R Z7624 u116 116),(R u79 Z550 79)⟩,⟨(R u26 Z1395 26),Z5086,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2280,Z5845,Z2280,Z2280⟩,⟨Z3175,Z6685,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z726 15),Z4440,(R Z7767 u116 116),(R u15 Z726 15)⟩,⟨Z1550,(R Z5263 u84 84),Z1550,Z1550⟩,⟨Z2477,Z6140,Z2477,Z2477⟩,⟨Z3322,Z7037,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z7197,(R u65 Z70 65)⟩,⟨Z990,Z4670,Z990,Z990⟩,⟨Z2027,Z5404,Z2027,Z2027⟩,⟨(R Z2776 u38 38),Z6346,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3984 u84 84),(R Z7350 u116 116),(R u79 Z346 79)⟩,⟨(R u24 Z1205 24),(R (R Z4849 u36 36) u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2170,Z5737,Z2170,Z2170⟩,⟨(R Z3014 u90 90),Z6570,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4232 u84 84),Z7651,(R u76 Z607 76)⟩,⟨Z1452,(R (R Z5154 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2342,Z5868,Z2342,Z2342⟩,⟨(R Z3225 u118 118),Z6742,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4486,(R Z7828 u118 118),(R u79 Z751 79)⟩,⟨(R Z1653 u88 88),(R Z5294 u84 84),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2525 113),Z6174,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,Z7063,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,Z7237,(R u65 Z129 65)⟩,⟨Z1075,Z4712,Z1075,Z1075⟩,⟨(R u102 Z2072 102),Z5447,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2859,Z6434,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z4030,(R Z7421 u118 118),(R u1 Z415 1)⟩,⟨(R u26 Z1295 26),Z4884,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2186,(R (R Z5771 u36 36) u100 100),Z2186,Z2186⟩,⟨Z3071,Z6616,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4274 u36 36) u100 100),Z7707,(R u15 Z634 15)⟩,⟨(R u26 Z1501 26),(R Z5195 u84 84),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2376 102),Z5980,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3256 127),Z6768,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4528,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5311 u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2541,Z6210,Z2541,Z2541⟩,⟨Z3519,Z7109,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7151,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4580 u36 36) u100 100),Z917,Z917⟩,⟨(R Z1896 u38 38),Z5359,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,Z7271,(R u65 Z238 65)⟩,⟨Z1171,(R Z4781 u84 84),Z1171,Z1171⟩,⟨Z2136,(R (R Z5613 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u49 Z2929 49),Z6494,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z489 76),Z4162,Z7583,(R u76 Z489 76)⟩,⟨Z1363,(R Z5070 u84 84),Z1363,Z1363⟩,⟨Z2242,Z5823,Z2242,Z2242⟩,⟨(R Z3123 u116 116),Z6660,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z697 u6 6),Z4344,Z7744,(R Z697 u6 6)⟩,⟨Z1528,(R Z5236 u84 84),Z1528,Z1528⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6108,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6836 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z7172 u118 118),(R u1 Z39 1)⟩,⟨(R u24 Z977 24),Z4640,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1978,(R (R Z5378 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u49 Z2706 49),Z6314,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3882,(R Z7305 u118 118),Z300⟩,⟨(R u24 Z1192 24),(R (R Z4803 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2152,Z5705,Z2152,Z2152⟩,⟨(R u26 Z2981 26),Z6540,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4194 u84 84),(R Z7628 u118 118),(R u79 Z557 79)⟩,⟨Z1401,Z5127,Z1401,Z1401⟩,⟨(R Z2289 u100 100),Z5851,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3195,(R Z6696 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z734 15),Z4452,Z7786,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5267 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2502,Z6150,Z2502,Z2502⟩,⟨Z3327,Z7043,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7216,(R u1 Z90 1)⟩,⟨Z1046,Z4682,Z1046,Z1046⟩,⟨Z2038,Z5411,Z2038,Z2038⟩,⟨Z2806,Z6408,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z373 24),Z3998,(R Z7359 u116 116),(R u24 Z373 24)⟩,⟨Z1277,Z4857,Z1277,Z1277⟩,⟨Z2174,Z5747,Z2174,Z2174⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z611 76),(R Z4242 u84 84),Z7667,(R u76 Z611 76)⟩,⟨Z1478,Z5174,Z1478,Z1478⟩,⟨Z2347,Z5890,Z2347,Z2347⟩,⟨(R Z3229 u118 118),Z6749,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z755 79),Z4494,Z7839,(R u79 Z755 79)⟩,⟨(R Z1657 u88 88),(R Z5298 u84 84),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2529 113),Z6186,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,Z7077,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3793,Z7241,(R (R Z163 u12 12) u36 36)⟩,⟨(R u24 Z1080 24),Z4724,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2084,Z5461,Z2084,Z2084⟩,⟨Z2870,(R Z6442 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R Z7442 u118 118),(R u65 Z434 65)⟩,⟨(R u26 Z1299 26),Z4889,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2191,(R (R Z5775 u36 36) u100 100),Z2191,Z2191⟩,⟨Z3086,Z6628,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),Z4292,Z7718,(R u79 Z648 79)⟩,⟨(R u26 Z1505 26),(R Z5200 u84 84),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u102 Z2382 102),Z5992,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),Z6775,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4542,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1756 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2545 49),Z6218,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3547,Z7113,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7123,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4562 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),Z5326,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2550 49),(R Z6228 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3800,Z7247,(R u76 Z178 76)⟩,⟨(R u24 Z1091 24),Z4752,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2108,Z5491,Z2108,Z2108⟩,⟨(R u24 Z2878 24),Z6456,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4124 u84 84),(R Z7472 u118 118),(R u65 Z447 65)⟩,⟨(R u26 Z1304 26),Z4899,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2209,(R (R Z5780 u36 36) u100 100),Z2209,Z2209⟩,⟨Z3093,Z6638,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),Z4302,(R Z7725 u118 118),(R u79 Z660 79)⟩,⟨Z1510,(R Z5205 u84 84),Z1510,Z1510⟩,⟨(R u102 Z2388 102),Z6012,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3265 63),(R Z6790 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7160 u116 116),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z4588 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1951 102),Z5365,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3864,Z7279,(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1180 u88 88),Z4787,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2141,Z5656,Z2141,Z2141⟩,⟨(R u113 Z2952 113),Z6512,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z4172,Z7592,Z512⟩,⟨Z1375,Z5076,Z1375,Z1375⟩,⟨(R (R Z2264 u12 12) u36 36),Z5835,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3136 63),Z6672,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u70 Z708 70),Z4364,(R Z7756 u116 116),(R u70 Z708 70)⟩,⟨Z1540,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1540,Z1540⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6122,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6866 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7183,(R u65 Z63 65)⟩,⟨(R u24 Z983 24),Z4652,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1990,Z5394,Z1990,Z1990⟩,⟨(R u113 Z2745 113),Z6332,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3911,Z7331,(R u15 Z320 15)⟩,⟨(R u24 Z1197 24),(R (R Z4828 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2159,(R (R Z5714 u36 36) u100 100),Z2159,Z2159⟩,⟨Z2997,Z6556,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z600 76),(R Z4208 u84 84),Z7638,(R u76 Z600 76)⟩,⟨Z1412,(R (R Z5138 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2304,Z5857,Z2304,Z2304⟩,⟨Z3200,(R Z6706 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),Z4466,Z7804,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6160 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,Z7049,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R Z7225 u118 118),(R u65 Z115 65)⟩,⟨Z1058,Z4696,Z1058,Z1058⟩,⟨(R u102 Z2058 102),Z5416,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2837 127),Z6418,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4012 u36 36) u100 100),Z7387,(R u70 Z390 70)⟩,⟨Z1287,(R (R Z4864 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2179,(R (R Z5763 u36 36) u100 100),Z2179,Z2179⟩,⟨(R u127 Z3051 127),(R Z6594 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4254,(R Z7679 u116 116),(R u76 Z616 76)⟩,⟨Z1490,Z5183,Z1490,Z1490⟩,⟨Z2354,Z5960,Z2354,Z2354⟩,⟨(R u127 Z3249 127),Z6759,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4504,(R Z7848 u118 118),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5304 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6196,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z7100,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7127,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4568 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z5348,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2577 113),Z6242,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3816,(R Z7254 u116 116),(R u1 Z213 1)⟩,⟨(R u70 Z1110 70),(R Z4769 u84 84),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2115,Z5506,Z2115,Z2115⟩,⟨(R (R Z2909 u88 88) u118 118),Z6472,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z455,Z4140,Z7485,Z455⟩,⟨(R u26 Z1308 26),(R Z5060 u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2219,(R (R Z5784 u36 36) u100 100),Z2219,Z2219⟩,⟨Z3097,(R Z6646 u118 118),Z3097,Z3097⟩⟩,⟨⟨Z684,Z4310,Z7729,Z684⟩,⟨Z1514,(R Z5210 u84 84),Z1514,Z1514⟩,⟨(R u102 Z2392 102),(R Z6022 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3269 63),(R Z6815 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7165 u118 118),(R u65 Z30 65)⟩,⟨Z969,Z4628,Z969,Z969⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5370,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2665,Z6290,Z2665,Z2665⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3874,Z7286,(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1185 24),Z4793,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2145,(R (R Z5669 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2961,Z6520,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4184,Z7617,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1392,Z5083,Z1392,Z1392⟩,⟨Z2274,Z5842,Z2274,Z2274⟩,⟨(R u127 Z3162 127),(R Z6680 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,(R (R Z4430 u36 36) u100 100),(R Z7763 u116 116),Z716⟩,⟨(R Z1547 u90 90),(R Z5256 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2467,Z6130,Z2467,Z2467⟩,⟨Z3317,(R Z6878 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3713,Z7187,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z987 24),Z4662,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2009,Z5400,Z2009,Z2009⟩,⟨Z2771,(R Z6340 u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z335 79),Z3978,(R Z7341 u118 118),(R u79 Z335 79)⟩,⟨(R u24 Z1201 24),Z4842,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2167,Z5733,Z2167,Z2167⟩,⟨Z3008,(R Z6564 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u76 Z604 76),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7642,(R u76 Z604 76)⟩,⟨(R u76 Z1439 76),(R (R Z5151 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2326,Z5863,Z2326,Z2326⟩,⟨Z3216,Z6732,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4476 u36 36) u100 100),Z7814,(R u79 Z748 79)⟩,⟨Z1629,(R Z5289 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z6168,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,Z7056,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7234,(R u65 Z126 65)⟩,⟨Z1071,Z4706,Z1071,Z1071⟩,⟨Z2066,Z5440,Z2066,Z2066⟩,⟨(R u127 Z2850 127),Z6428,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4024,Z7394,(R Z404 u88 88)⟩,⟨(R u26 Z1292 26),Z4877,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2183,(R (R Z5768 u36 36) u100 100),Z2183,Z2183⟩,⟨(R u127 Z3062 127),Z6604,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4266,(R Z7695 u118 118),(R u15 Z621 15)⟩,⟨Z1497,Z5190,Z1497,Z1497⟩,⟨Z2361,Z5968,Z2361,Z2361⟩,⟨(R u127 Z3253 127),Z6763,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4514 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,(R Z5308 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6204,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,Z7106,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z7136,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4574 u36 36) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1886,Z5352,Z1886,Z1886⟩,⟨(R u49 Z2597 49),Z6252,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3847,Z7264,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1130 24),(R Z4776 u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2133,Z5606,Z2133,Z2133⟩,⟨(R u49 Z2920 49),(R Z6484 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4150 u36 36) u100 100),Z7574,(R u26 Z478 26)⟩,⟨Z1341,(R Z5066 u84 84),Z1341,Z1341⟩,⟨Z2238,(R (R Z5788 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3120,Z6652,Z3120,Z3120⟩⟩,⟨⟨Z694,(R (R Z4330 u36 36) u100 100),Z7736,Z694⟩,⟨(R u26 Z1518 26),(R Z5219 u84 84),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2401,Z6102,Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z6827 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7169,Z35⟩,⟨Z974,Z4636,Z974,Z974⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R Z5375 u36 36) u100 100),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R Z2673 u36 36),Z6308,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3879,(R (R Z7290 u116 116) u118 118),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u24 Z1189 24),Z4797,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2149,Z5701,Z2149,Z2149⟩,⟨(R u26 Z2972 26),Z6532,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4190 u84 84),(R Z7625 u118 118),(R u79 Z551 79)⟩,⟨(R u26 Z1396 26),Z5087,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u76 Z2281 76),Z5846,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3177,Z6686,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z727 15),Z4442,Z7781,(R u15 Z727 15)⟩,⟨(R Z1551 u90 90),(R Z5264 u84 84),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2478,Z6144,Z2478,Z2478⟩,⟨Z3324,Z7040,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R Z7199 u116 116),(R u65 Z71 65)⟩,⟨Z1023,Z4672,Z1023,Z1023⟩,⟨Z2028,Z5405,Z2028,Z2028⟩,⟨(R Z2777 u38 38),Z6348,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z349,Z3986,(R Z7351 u118 118),Z349⟩,⟨Z1235,Z4852,Z1235,Z1235⟩,⟨Z2171,Z5739,Z2171,Z2171⟩,⟨(R Z3015 u90 90),Z6572,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4236 u84 84),Z7655,(R u76 Z608 76)⟩,⟨Z1469,(R (R Z5155 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2343,Z5869,Z2343,Z2343⟩,⟨Z3226,(R Z6745 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z752 79),Z4488,(R Z7832 u118 118),(R u79 Z752 79)⟩,⟨(R Z1654 u88 88),(R Z5295 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2526 113),Z6176,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R Z7065 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,Z7238,(R u65 Z130 65)⟩,⟨Z1076,Z4716,Z1076,Z1076⟩,⟨Z2076,Z5451,Z2076,Z2076⟩,⟨Z2860,Z6436,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z421 1),Z4032,Z7423,(R u1 Z421 1)⟩,⟨(R u26 Z1296 26),Z4885,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2187,(R (R Z5772 u36 36) u100 100),Z2187,Z2187⟩,⟨Z3082,(R Z6618 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4276 u36 36) u100 100),(R Z7710 u118 118),(R u79 Z645 79)⟩,⟨Z1502,(R Z5196 u84 84),Z1502,Z1502⟩,⟨(R u102 Z2379 102),Z5984,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3257 127),Z6769,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4530,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1736 u36 36),Z5314,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2542 49),Z6212,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,Z7110,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7155 u116 116),(R u65 Z22 65)⟩,⟨Z922,(R (R Z4581 u36 36) u100 100),Z922,Z922⟩,⟨(R u102 Z1899 102),Z5360,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2632 113),Z6264,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R Z7275 u116 116),(R u65 Z239 65)⟩,⟨Z1174,(R Z4782 u84 84),Z1174,Z1174⟩,⟨Z2137,(R (R Z5614 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u49 Z2932 49),Z6496,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z496 76),Z4164,Z7584,(R u76 Z496 76)⟩,⟨Z1364,(R Z5071 u84 84),Z1364,Z1364⟩,⟨Z2243,Z5824,Z2243,Z2243⟩,⟨Z3124,(R Z6664 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u70 Z702 70),Z4348,Z7747,(R u70 Z702 70)⟩,⟨Z1529,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6110,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6837 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,Z7175,(R u1 Z43 1)⟩,⟨Z979,Z4644,Z979,Z979⟩,⟨Z1980,(R (R Z5379 u36 36) u100 100),Z1980,Z1980⟩,⟨(R u49 Z2707 49),Z6316,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,Z7321,(R u15 Z308 15)⟩,⟨(R u24 Z1193 24),Z4807,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2153,Z5706,Z2153,Z2153⟩,⟨(R u26 Z2983 26),Z6544,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4196 u84 84),Z7629,(R u76 Z593 76)⟩,⟨Z1403,(R (R Z5128 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨Z3196,Z6697,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z737 15),Z4456,Z7790,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,Z6152,Z2503,Z2503⟩,⟨Z3351,Z7044,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7218,(R u1 Z91 1)⟩,⟨Z1048,Z4684,Z1048,Z1048⟩,⟨Z2039,Z5412,Z2039,Z2039⟩,⟨(R u63 Z2814 63),Z6410,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z375 u6 6),Z4002,Z7361,(R Z375 u6 6)⟩,⟨(R Z1282 u90 90),(R (R Z4860 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2175,Z5750,Z2175,Z2175⟩,⟨(R u63 Z3024 63),Z6584,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4244 u84 84),Z7668,(R u76 Z612 76)⟩,⟨Z1479,Z5177,Z1479,Z1479⟩,⟨Z2348,Z5918,Z2348,Z2348⟩,⟨(R u63 Z3233 63),Z6751,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4496,(R Z7841 u116 116),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6188,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7080 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3794,Z7243,(R Z164 u36 36)⟩,⟨Z1083,Z4726,Z1083,Z1083⟩,⟨Z2095,(R (R Z5466 u36 36) u100 100),Z2095,Z2095⟩,⟨Z2871,(R Z6444 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z437 65),Z4040,Z7443,(R u65 Z437 65)⟩,⟨(R u26 Z1300 26),Z4890,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2197,(R (R Z5776 u36 36) u100 100),Z2197,Z2197⟩,⟨Z3087,Z6630,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z656 79),Z4294,(R Z7721 u118 118),(R u79 Z656 79)⟩,⟨(R u26 Z1506 26),(R Z5201 u84 84),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2383 102),Z5994,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),(R Z6776 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4544,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1757 102),Z5320,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2546 49),Z6220,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3563,Z7114,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7124,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4564 u36 36) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1789 u36 36),Z5340,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2551 49),Z6230,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3810,Z7251,(R (R Z190 u84 84) u100 100)⟩,⟨Z1094,(R (R Z4758 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2110,Z5502,Z2110,Z2110⟩,⟨(R (R Z2906 u116 116) u118 118),Z6460,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4126,Z7479,(R u65 Z449 65)⟩,⟨(R u26 Z1305 26),Z4901,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2212,(R (R Z5781 u36 36) u100 100),Z2212,Z2212⟩,⟨Z3094,Z6640,Z3094,Z3094⟩⟩,⟨⟨Z669,Z4304,Z7726,Z669⟩,⟨(R u26 Z1511 26),(R Z5206 u84 84),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u102 Z2389 102),Z6016,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),(R Z6791 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z7162,(R u65 Z27 65)⟩,⟨(R Z965 u84 84),Z4622,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5366,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R Z2645 u116 116),(R Z6282 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3866,Z7283,(R u102 (R u70 Z283 70) 102)⟩,⟨Z1181,Z4788,Z1181,Z1181⟩,⟨Z2142,Z5660,Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6514,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4176,Z7604,(R u15 Z524 15)⟩,⟨Z1376,Z5077,Z1376,Z1376⟩,⟨(R (R Z2266 u12 12) u36 36),Z5838,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),Z6674,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z711 70),Z4368,Z7758,(R u70 Z711 70)⟩,⟨Z1541,(R Z5252 u84 84),Z1541,Z1541⟩,⟨Z2454,Z6124,Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z6867 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,Z7184,(R u65 Z64 65)⟩,⟨Z984,Z4654,Z984,Z984⟩,⟨Z2001,Z5397,Z2001,Z2001⟩,⟨Z2762,Z6334,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z328 79),Z3931,Z7332,(R u79 Z328 79)⟩,⟨(R u24 Z1198 24),Z4832,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2164,(R (R Z5715 u36 36) u100 100),Z2164,Z2164⟩,⟨Z3002,(R Z6558 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z601 76),(R Z4210 u84 84),Z7639,(R u76 Z601 76)⟩,⟨(R u76 Z1426 76),Z5145,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,Z5858,Z2313,Z2313⟩,⟨Z3201,(R Z6708 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),Z4468,Z7807,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6162 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R Z7050 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z7226,(R u65 Z116 65)⟩,⟨Z1063,Z4698,Z1063,Z1063⟩,⟨(R u102 Z2059 102),Z5417,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2840 127),Z6420,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z392 70),Z4018,(R Z7389 u116 116),(R u70 Z392 70)⟩,⟨(R u26 Z1289 26),(R (R Z4865 u36 36) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2180,(R (R Z5764 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u127 Z3056 127),(R Z6596 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z617 76),Z4256,(R Z7680 u118 118),(R u76 Z617 76)⟩,⟨Z1494,Z5186,Z1494,Z1494⟩,⟨Z2355,Z5962,Z2355,Z2355⟩,⟨(R u127 Z3250 127),Z6760,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4508,(R Z7850 u116 116),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5305 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6198,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,Z7102,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7131,(R u1 Z9 1)⟩,⟨Z864,(R (R Z4570 u36 36) u100 100),Z864,Z864⟩,⟨(R Z1815 u100 100),Z5349,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6244,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3817,(R Z7255 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1119 70),(R Z4772 u84 84),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2116,Z5507,Z2116,Z2116⟩,⟨(R (R Z2910 u88 88) u116 116),Z6474,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z459,Z4142,(R Z7488 u118 118),Z459⟩,⟨(R u26 Z1310 26),(R Z5061 u84 84),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2224,(R (R Z5785 u36 36) u100 100),Z2224,Z2224⟩,⟨Z3113,(R Z6648 u118 118),Z3113,Z3113⟩⟩,⟨⟨Z690,Z4312,(R (R Z7730 u116 116) u118 118),Z690⟩,⟨Z1515,(R Z5211 u84 84),Z1515,Z1515⟩,⟨Z2393,(R Z6024 u118 118),Z2393,Z2393⟩,⟨(R u63 Z3270 63),Z6817,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7166,(R u65 Z31 65)⟩,⟨(R u24 Z971 24),Z4630,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1961 102),Z5371,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2668 u36 36),Z6292,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u70 Z287 70),Z3875,(R Z7287 u116 116),(R u70 Z287 70)⟩,⟨(R u24 Z1186 24),Z4794,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2146,(R (R Z5670 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2965,(R Z6524 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4186,Z7618,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1393,Z5084,Z1393,Z1393⟩,⟨(R u76 Z2275 76),Z5843,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3164 127),(R Z6682 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4432 u36 36) u100 100),Z7765,(R u70 Z717 70)⟩,⟨(R Z1548 u90 90),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2475,Z6132,Z2475,Z2475⟩,⟨Z3318,(R (R Z6881 u116 116) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3718,Z7191,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z988 24),Z4664,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2024,Z5401,Z2024,Z2024⟩,⟨(R Z2774 u38 38),(R Z6342 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3980,Z7346,(R u79 Z340 79)⟩,⟨(R u24 Z1202 24),Z4843,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2168,Z5734,Z2168,Z2168⟩,⟨Z3012,Z6566,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7646,(R u76 Z605 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5152 u36 36) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,Z5865,Z2339,Z2339⟩,⟨Z3222,Z6736,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),Z4482,(R Z7817 u118 118),(R u79 Z749 79)⟩,⟨Z1644,(R Z5292 u84 84),Z1644,Z1644⟩,⟨(R u49 Z2522 49),Z6170,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3451,Z7058,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7235 u116 116),(R u65 Z127 65)⟩,⟨Z1072,Z4708,Z1072,Z1072⟩,⟨(R u102 Z2070 102),Z5441,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2852 127),Z6430,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z4026,(R (R Z7395 u116 116) u118 118),Z406⟩,⟨(R u26 Z1293 26),Z4880,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2184,(R (R Z5769 u36 36) u100 100),Z2184,Z2184⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4268,Z7696,(R u15 Z622 15)⟩,⟨Z1499,Z5191,Z1499,Z1499⟩,⟨Z2364,Z5970,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z6764,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4516 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5309 u84 84),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2539 113),Z6206,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,Z7107,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7144,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4576 u36 36) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1892 u38 38),(R (R Z5353 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2598 49),Z6254,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,Z7267,(R u65 Z232 65)⟩,⟨Z1167,(R Z4777 u84 84),Z1167,Z1167⟩,⟨Z2134,Z5607,Z2134,Z2134⟩,⟨(R u49 Z2921 49),(R Z6488 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4152 u36 36) u100 100),(R Z7575 u116 116),(R Z481 u12 12)⟩,⟨Z1343,(R Z5067 u84 84),Z1343,Z1343⟩,⟨Z2240,Z5818,Z2240,Z2240⟩,⟨(R Z3121 u116 116),Z6654,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4332 u36 36) u100 100),Z7737,(R Z695 u6 6)⟩,⟨(R u26 Z1519 26),(R Z5220 u84 84),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6104,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),Z6834,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R (R Z7170 u116 116) u118 118),(R u1 Z37 1)⟩,⟨(R u24 Z975 24),Z4637,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z5376 u36 36) u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2700,Z6310,Z2700,Z2700⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3880,(R Z7291 u116 116),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u24 Z1190 24),Z4798,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2150,Z5703,Z2150,Z2150⟩,⟨Z2977,Z6534,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),(R Z4191 u84 84),Z7626,(R u79 Z555 79)⟩,⟨(R u26 Z1398 26),Z5100,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u76 Z2284 76),Z5848,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3191,Z6688,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z731 15),Z4444,Z7782,(R u15 Z731 15)⟩,⟨(R Z1552 u90 90),(R Z5265 u84 84),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2479,Z6146,Z2479,Z2479⟩,⟨Z3325,Z7041,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3732,(R Z7200 u118 118),Z88⟩,⟨Z1025,Z4676,Z1025,Z1025⟩,⟨Z2029,Z5408,Z2029,Z2029⟩,⟨(R Z2778 u38 38),Z6404,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z353,Z3988,Z7352,Z353⟩,⟨(R u26 Z1236 26),Z4854,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2172,Z5740,Z2172,Z2172⟩,⟨(R Z3016 u90 90),Z6574,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4238 u84 84),Z7662,(R u76 Z609 76)⟩,⟨Z1470,(R (R Z5156 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2344,Z5870,Z2344,Z2344⟩,⟨(R Z3227 u118 118),Z6747,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z753 79),Z4490,Z7833,(R u79 Z753 79)⟩,⟨Z1655,(R Z5296 u84 84),Z1655,Z1655⟩,⟨(R u113 Z2527 113),Z6182,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z7067,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7239,Z139⟩,⟨(R u24 Z1077 24),Z4720,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2081 u100 100),(R (R Z5454 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2865,(R Z6438 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z424 1),Z4034,Z7429,(R u1 Z424 1)⟩,⟨(R u26 Z1297 26),Z4887,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2188,(R (R Z5773 u36 36) u100 100),Z2188,Z2188⟩,⟨Z3083,(R Z6620 u116 116),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z646 79),Z4282,Z7711,(R u79 Z646 79)⟩,⟨Z1503,(R Z5197 u84 84),Z1503,Z1503⟩,⟨Z2380,Z5988,Z2380,Z2380⟩,⟨(R u127 Z3258 127),Z6772,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4534,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1737 u38 38),Z5315,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),Z6214,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3525,Z7111,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7156 u118 118),(R u65 Z23 65)⟩,⟨Z940,(R (R Z4582 u36 36) u100 100),Z940,Z940⟩,⟨(R u102 Z1905 102),Z5361,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2633 113),Z6268,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3860,(R Z7276 u118 118),(R u70 Z275 70)⟩,⟨(R Z1176 u88 88),(R Z4783 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2138,(R (R Z5615 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u113 Z2943 113),Z6500,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4166,(R Z7585 u116 116),(R u76 Z498 76)⟩,⟨Z1366,(R Z5072 u84 84),Z1366,Z1366⟩,⟨Z2245,Z5825,Z2245,Z2245⟩,⟨(R u63 Z3125 63),(R Z6668 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z703,Z4352,Z7753,Z703⟩,⟨Z1530,(R Z5243 u84 84),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6112,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),Z6842,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7176,(R u1 Z44 1)⟩,⟨Z980,Z4646,Z980,Z980⟩,⟨Z1983,(R (R Z5380 u36 36) u100 100),Z1983,Z1983⟩,⟨(R u49 Z2719 49),Z6320,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,Z7327,(R u15 Z309 15)⟩,⟨(R u24 Z1194 24),Z4810,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2154,(R (R Z5710 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u26 Z2984 26),Z6546,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4202 u84 84),(R Z7631 u116 116),(R u76 Z594 76)⟩,⟨(R u26 Z1405 26),Z5131,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2300,Z5854,Z2300,Z2300⟩,⟨Z3197,Z6700,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z741 15),Z4458,Z7793,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2504,Z6154,Z2504,Z2504⟩,⟨Z3352,Z7046,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7220,(R u1 Z92 1)⟩,⟨Z1051,Z4688,Z1051,Z1051⟩,⟨Z2040,Z5413,Z2040,Z2040⟩,⟨(R u63 Z2815 63),Z6412,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z380 70),Z4004,(R Z7380 u116 116),(R u70 Z380 70)⟩,⟨(R Z1283 u90 90),(R (R Z4861 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2176,Z5751,Z2176,Z2176⟩,⟨(R u63 Z3025 63),Z6588,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4248 u84 84),Z7673,(R u76 Z613 76)⟩,⟨Z1481,Z5178,Z1481,Z1481⟩,⟨Z2349,Z5934,Z2349,Z2349⟩,⟨(R u63 Z3237 63),Z6752,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4498,(R Z7842 u118 118),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6190,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7081,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3795,Z7244,(R (R Z165 u12 12) u36 36)⟩,⟨Z1085,Z4728,Z1085,Z1085⟩,⟨Z2096,(R (R Z5469 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u24 Z2872 24),Z6446,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4046,Z7445,(R u65 Z440 65)⟩,⟨(R u26 Z1301 26),Z4892,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2198,(R (R Z5777 u36 36) u100 100),Z2198,Z2198⟩,⟨Z3088,Z6632,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z657 79),Z4296,Z7722,(R u79 Z657 79)⟩,⟨(R u26 Z1507 26),(R Z5202 u84 84),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2384,Z5996,Z2384,Z2384⟩,⟨(R u127 Z3262 127),(R Z6777 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4550,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1762 u100 100),Z5323,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2547 49),(R Z6222 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3564,(R Z7115 u116 116),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R Z7125 u116 116),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4565 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z5341,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2575 113),Z6232,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z194,Z3811,Z7252,Z194⟩,⟨Z1107,Z4766,Z1107,Z1107⟩,⟨Z2112,Z5503,Z2112,Z2112⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6464,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4128,(R Z7481 u118 118),(R u65 Z450 65)⟩,⟨(R u26 Z1306 26),Z4902,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2214,(R (R Z5782 u36 36) u100 100),Z2214,Z2214⟩,⟨Z3095,(R Z6642 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z671,Z4306,(R Z7727 u116 116),Z671⟩,⟨(R u26 Z1512 26),(R Z5207 u84 84),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2390,(R Z6018 u116 116),Z2390,Z2390⟩,⟨(R u63 Z3267 63),Z6792,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z7163,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z4624,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1955 102),Z5368,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2654,(R Z6284 u116 116),Z2654,Z2654⟩⟩,⟨⟨(R u70 Z284 70),Z3868,(R Z7284 u116 116),(R u70 Z284 70)⟩,⟨(R u24 Z1183 24),(R (R Z4789 u36 36) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2143,(R (R Z5665 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z6516,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4178,Z7607,(R u15 Z531 15)⟩,⟨Z1388,(R (R Z5078 u36 36) u100 100),Z1388,Z1388⟩,⟨(R (R Z2268 u12 12) u36 36),Z5840,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3153 127),Z6676,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4422,Z7759,(R u70 Z714 70)⟩,⟨Z1542,(R Z5254 u84 84),Z1542,Z1542⟩,⟨Z2465,Z6126,Z2465,Z2465⟩,⟨(R u127 Z3299 127),Z6873,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R Z7185 u116 116),(R u65 Z65 65)⟩,⟨Z985,Z4656,Z985,Z985⟩,⟨Z2002,Z5398,Z2002,Z2002⟩,⟨Z2764,Z6336,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z331 79),Z3951,Z7338,(R u79 Z331 79)⟩,⟨(R u24 Z1199 24),Z4836,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2165,(R (R Z5716 u36 36) u100 100),Z2165,Z2165⟩,⟨Z3003,(R Z6560 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z602 76),(R Z4212 u84 84),(R Z7640 u116 116),(R u76 Z602 76)⟩,⟨Z1427,Z5146,Z1427,Z1427⟩,⟨Z2318,Z5859,Z2318,Z2318⟩,⟨Z3203,(R Z6710 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z746 79),Z4470,Z7808,(R u79 Z746 79)⟩,⟨Z1606,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2515 49),(R Z6164 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3415,(R Z7051 u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,Z7227,(R u65 Z117 65)⟩,⟨Z1065,Z4700,Z1065,Z1065⟩,⟨(R u102 Z2060 102),Z5432,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2841 127),Z6422,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z394 70),Z4020,Z7391,(R u70 Z394 70)⟩,⟨(R u26 Z1290 26),(R (R Z4866 u36 36) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2181,(R (R Z5765 u36 36) u100 100),Z2181,Z2181⟩,⟨(R u127 Z3057 127),Z6600,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,Z4262,Z7681,Z618⟩,⟨Z1495,Z5187,Z1495,Z1495⟩,⟨Z2358,Z5964,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z6761 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4510,(R Z7851 u118 118),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5306 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6200,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R Z7104 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z7132,(R u1 Z10 1)⟩,⟨(R u26 Z875 26),(R (R Z4572 u36 36) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1817,Z5350,Z1817,Z1817⟩,⟨Z2594,Z6246,Z2594,Z2594⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3823,(R Z7262 u116 116),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4773 u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2130,(R (R Z5598 u36 36) u100 100),Z2130,Z2130⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6476,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u26 Z465 26),Z4144,Z7567,(R u26 Z465 26)⟩,⟨(R u26 Z1311 26),(R Z5062 u84 84),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2236,(R (R Z5786 u36 36) u100 100),Z2236,Z2236⟩,⟨(R Z3118 u116 116),Z6649,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z692 u6 6),Z4320,(R Z7731 u116 116),(R Z692 u6 6)⟩,⟨Z1516,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1516,Z1516⟩,⟨(R u102 Z2394 102),Z6026,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),Z6824,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7167 u116 116),(R u65 Z32 65)⟩,⟨Z972,Z4632,Z972,Z972⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5372,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R Z2670 u36 36),Z6298,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3876,(R Z7288 u118 118),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u24 Z1187 24),Z4795,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2147,Z5694,Z2147,Z2147⟩,⟨Z2966,(R Z6526 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4188,Z7623,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1394,Z5085,Z1394,Z1394⟩,⟨(R u76 Z2278 76),Z5844,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3166 127),(R Z6684 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z720,Z4438,(R (R Z7766 u116 116) u118 118),Z720⟩,⟨(R Z1549 u90 90),(R Z5261 u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2476,Z6136,Z2476,Z2476⟩,⟨Z3320,(R Z6882 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7195,(R u65 Z69 65)⟩,⟨(R u24 Z989 24),Z4668,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2025,Z5402,Z2025,Z2025⟩,⟨Z2775,(R Z6344 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z343 79),(R Z3982 u84 84),Z7348,(R u79 Z343 79)⟩,⟨(R u24 Z1203 24),Z4847,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2169,Z5735,Z2169,Z2169⟩,⟨(R Z3013 u90 90),Z6568,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4228 u84 84),Z7647,(R u76 Z606 76)⟩,⟨Z1447,(R (R Z5153 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2340,Z5867,Z2340,Z2340⟩,⟨(R Z3224 u118 118),Z6738,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4484,Z7822,(R u79 Z750 79)⟩,⟨Z1645,(R Z5293 u84 84),Z1645,Z1645⟩,⟨(R u49 Z2524 49),Z6172,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7062,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7236 u118 118),(R u65 Z128 65)⟩,⟨Z1074,Z4710,Z1074,Z1074⟩,⟨(R u102 Z2071 102),(R (R Z5444 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2855,Z6432,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z4028,(R Z7396 u116 116),(R u1 Z414 1)⟩,⟨(R u26 Z1294 26),Z4881,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2185,(R (R Z5770 u36 36) u100 100),Z2185,Z2185⟩,⟨Z3068,Z6612,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),Z4270,(R Z7703 u118 118),(R u15 Z630 15)⟩,⟨Z1500,(R Z5193 u84 84),Z1500,Z1500⟩,⟨Z2367,Z5978,Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z6767,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4522,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5310 u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2540 113),Z6208,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,Z7108,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7147,(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R Z4578 u36 36) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1894 u38 38),Z5356,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2608 49),Z6256,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R Z7270 u118 118),(R u65 Z237 65)⟩,⟨Z1168,(R Z4780 u84 84),Z1168,Z1168⟩,⟨Z2135,(R (R Z5610 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u49 Z2926 49),Z6492,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z486 76),Z4160,Z7577,(R u76 Z486 76)⟩,⟨Z1362,(R Z5069 u84 84),Z1362,Z1362⟩,⟨Z2241,Z5822,Z2241,Z2241⟩,⟨(R Z3122 u116 116),Z6656,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z696 u6 6),Z4340,Z7740,(R Z696 u6 6)⟩,⟨Z1520,(R Z5221 u84 84),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6106,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),Z6835,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z7171 u116 116),(R u1 Z38 1)⟩,⟨(R u24 Z976 24),Z4638,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1977,(R (R Z5377 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u49 Z2705 49),Z6312,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u70 Z294 70),Z3881,(R Z7304 u116 116),(R u70 Z294 70)⟩,⟨(R u24 Z1191 24),Z4802,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2151,Z5704,Z2151,Z2151⟩,⟨(R u26 Z2978 26),Z6536,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4192 u84 84),(R Z7627 u116 116),(R u79 Z556 79)⟩,⟨Z1399,(R (R Z5117 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u76 Z2287 76),Z5849,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3194,(R Z6692 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4448,Z7783,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5266 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2491,Z6148,Z2491,Z2491⟩,⟨Z3326,Z7042,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7215,(R u1 Z89 1)⟩,⟨Z1026,Z4680,Z1026,Z1026⟩,⟨Z2030,Z5409,Z2030,Z2030⟩,⟨(R Z2779 u38 38),Z6406,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3992,Z7356,(R u24 Z372 24)⟩,⟨Z1273,Z4856,Z1273,Z1273⟩,⟨Z2173,Z5746,Z2173,Z2173⟩,⟨(R Z3017 u90 90),Z6576,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4240 u84 84),Z7666,(R u76 Z610 76)⟩,⟨Z1471,Z5173,Z1471,Z1471⟩,⟨Z2345,Z5886,Z2345,Z2345⟩,⟨(R Z3228 u118 118),Z6748,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z754 79),Z4492,Z7836,(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),(R Z5297 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),Z6184,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,Z7070,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z7240,Z141⟩,⟨(R u24 Z1078 24),Z4722,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2083,Z5460,Z2083,Z2083⟩,⟨(R u24 Z2866 24),(R Z6440 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4036,Z7437,(R u1 Z426 1)⟩,⟨(R u26 Z1298 26),Z4888,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2189,(R (R Z5774 u36 36) u100 100),Z2189,Z2189⟩,⟨Z3085,(R Z6624 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z647 79),Z4288,(R Z7716 u118 118),(R u79 Z647 79)⟩,⟨Z1504,(R (R (R Z5198 u36 36) u84 84) u100 100),Z1504,Z1504⟩,⟨Z2381,Z5990,Z2381,Z2381⟩,⟨(R u127 Z3259 127),Z6774,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4538,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1755 102),Z5316,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2544 49),Z6216,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3546,Z7112,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7157,(R u65 Z24 65)⟩,⟨Z941,(R (R Z4584 u36 36) u100 100),Z941,Z941⟩,⟨(R u102 Z1906 102),Z5362,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2634 113),Z6272,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3861,Z7277,(R u70 Z276 70)⟩,⟨(R Z1177 u88 88),Z4784,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2139,Z5639,Z2139,Z2139⟩,⟨(R u113 Z2946 113),Z6504,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4168,(R Z7586 u118 118),(R u76 Z500 76)⟩,⟨Z1369,Z5073,Z1369,Z1369⟩,⟨Z2248,Z5831,Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z6669,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,Z4356,Z7754,Z704⟩,⟨Z1535,(R Z5244 u84 84),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6118,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6845 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z7177,(R u1 Z45 1)⟩,⟨(R u24 Z981 24),Z4648,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1984,(R (R Z5381 u36 36) u100 100),Z1984,Z1984⟩,⟨(R u113 Z2739 113),Z6324,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,Z7328,(R u15 Z315 15)⟩,⟨(R u24 Z1195 24),Z4811,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2155,(R (R Z5711 u36 36) u100 100),Z2155,Z2155⟩,⟨Z2986,Z6548,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z595 76),(R Z4204 u84 84),(R Z7632 u118 118),(R u76 Z595 76)⟩,⟨(R u26 Z1407 26),Z5135,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2302,Z5855,Z2302,Z2302⟩,⟨Z3198,(R (R Z6702 u116 116) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),Z4460,(R Z7796 u118 118),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2505,Z6156,Z2505,Z2505⟩,⟨Z3355,Z7047,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,Z7222,(R u1 Z103 1)⟩,⟨Z1052,Z4690,Z1052,Z1052⟩,⟨Z2050,Z5414,Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6414,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z383 70),Z4006,(R Z7381 u118 118),(R u70 Z383 70)⟩,⟨(R Z1285 u90 90),(R (R Z4862 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2177,(R (R Z5761 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u63 Z3037 63),(R Z6590 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4250 u84 84),Z7677,(R u76 Z614 76)⟩,⟨Z1482,Z5179,Z1482,Z1482⟩,⟨Z2351,(R Z5942 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z6753,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4500,(R Z7844 u118 118),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5302 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6192,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7096,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3797,(R Z7245 u116 116),(R (R Z167 u12 12) u36 36)⟩,⟨(R u24 Z1087 24),Z4732,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2105,(R (R Z5470 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u24 Z2874 24),Z6448,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4048,(R Z7451 u118 118),(R u65 Z441 65)⟩,⟨(R u26 Z1302 26),Z4896,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2203,(R (R Z5778 u36 36) u100 100),Z2203,Z2203⟩,⟨Z3091,Z6634,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),Z4298,Z7723,(R u79 Z658 79)⟩,⟨Z1508,(R Z5203 u84 84),Z1508,Z1508⟩,⟨(R u102 Z2385 102),Z6004,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3263 127),Z6778,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4558 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,Z5324,Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6224 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z7116 u118 118),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31896 ok31896)
