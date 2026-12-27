import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s32112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 7231970444888118886438) (lf 57349)) (node (lf 778255) (lf 100066497888310) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 819747499480105000) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 945866978798223434) (lf 15638241445) (lf 15638241445))) (node (node (lf 1812045835) (lf 3162419) (lf 120959433146436) (lf 1812045835)) (node (lf 8486285992611741450374) (lf 864770297587662864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576127045770) (lf 1080980466318344236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722712141) (lf 891810587452260360) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10738606222) (lf 3277145) (lf 9003074058645175894072) (lf 10738606222)) (node (lf 1071961176664227982) (lf 7822203197156533583896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433491) (lf 954868682440998976) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 115458116829196) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410069) (lf 119857706909763) (lf 3825410069) (lf 3825410069)) (node (lf 31339772715033) (lf 981870486713892892) (lf 31339772715033) (lf 31339772715033)) (node (lf 1126020867820241050) (lf 120952655151112) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16846315707) (lf 7453286327881157722132) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335431) (lf 3424531) (lf 129753781469226) (lf 1335431)) (node (lf 4362346521) (lf 117658683621452) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 8855364989270316662824) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 846753699786227720) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3473723) (lf 15570108496) (lf 1155085)) (node (lf 10920940896786378424328) (lf 963849490866470928) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51132727140365) (lf 8043735274921919152174) (lf 51132727140365) (lf 51132727140365)) (node (lf 131957302051044) (lf 945863679390810120) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161240211) (lf 3539303) (lf 1098981670956695612) (lf 14161240211)) (node (lf 12416606373) (lf 7896071238244798824472) (lf 12416606373) (lf 12416606373)) (node (lf 121510330785989) (lf 116556554731596) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662549) (lf 7231970430594467725324) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537361555) (lf 89620398571544) (lf 10537361555) (lf 10537361555)) (node (lf 12953526441) (lf 864776895462899740) (lf 12953526441) (lf 12953526441)) (node (lf 14832853149) (lf 747678908379611156) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 93469494558756) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 103366038880306) (lf 10000375941)) (node (lf 417827) (lf 1080983768276009050) (lf 417827) (lf 417827)) (node (lf 56630687948871) (lf 954858784151683116) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044840) (lf 990873288056143880) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 79174300680324) (lf 3293509) (lf 8560136024794692288562) (lf 79174300680324)) (node (lf 129205167055019) (lf 963849493416689680) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071970524325265550) (lf 954863184882860086) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537345173) (lf 3506545) (lf 9003074068540780544074) (lf 10537345173)) (node (lf 16443220133) (lf 9150512885654113337368) (lf 16443220133) (lf 16443220133)) (node (lf 5839151175) (lf 8855401038958056620110) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 1044912086343876620) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 963859940924637212) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648939) (lf 8043708243428550230044) (lf 103916399648939) (lf 103916399648939)) (node (lf 827427) (lf 990882084351082532) (lf 827427) (lf 827427)) (node (lf 2105583) (lf 7453286336677250744356) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 127555697705016) (lf 13355901063)) (node (lf 1368103) (lf 702640709660016656) (lf 1368103) (lf 1368103)) (node (lf 15570878660) (lf 927847081589604396) (lf 15570878660) (lf 15570878660)) (node (lf 8255283307) (lf 990885382684229640) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892706439) (lf 3457359) (lf 9003001997752602951730) (lf 13892706439)) (node (lf 59926403915789) (lf 7822176175558769311768) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020455122562727954) (lf 927847081589702720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 8707601870102859120652) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691175943) (lf 3416479) (lf 3691175943) (lf 3691175943)) (node (lf 101717107957927) (lf 7084306414808068325404) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248285167640) (lf 1080980467123880020) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 141303956283577) (lf 7748398204264028389396) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730837) (lf 10939367468) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221912093) (lf 819747494782402600) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 15838576735) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 8707908128071660404772) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 548869) (lf 3440907) (lf 9002857875967457067046) (lf 548869)) (node (lf 1319055) (lf 1080966176089964602) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601592) (lf 837761897989619752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 990907373118521426) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3309875) (lf 13288210502) (lf 5033517067)) (node (lf 31338833174565) (lf 1116971880478507024) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162635) (lf 117656066375724) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 1044932977064558600) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1812111379) (lf 3473755) (lf 8560172059089269456956) (lf 1812111379)) (node (lf 11289668611578869858322) (lf 819738700165857304) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 46734814781461) (lf 981890280205271104) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 134149814779916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828750302635278484) (lf 756694357259911184) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524816023593) (lf 783712102170083356) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294605) (lf 9395757068) (lf 51133398294605) (lf 51133398294605)) (node (lf 1130536563082215610) (lf 8707691946493453205524) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 6936804527508742930474) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 954876381639639118) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 9150539916047970631720) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 990868890009567240) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3350935) (lf 129756465823826) (lf 24740957921293)) (node (lf 128105521160357) (lf 7822347307946563190800) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 864791189114060854) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1062958370958917640) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 3309929) (lf 9003002003250161090620) (lf 15944596496389)) (node (lf 12685041813) (lf 864774699660869656) (lf 12685041813) (lf 12685041813)) (node (lf 117112149942421) (lf 117656066375756) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 8117414146134136815628) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627475) (lf 89620398833688) (lf 12550627475) (lf 12550627475)) (node (lf 16711622825) (lf 8855301932278463594524) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 97867541135396) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 11946033202) (lf 13221666949)) (node (lf 1466531) (lf 5756068777307456864272) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 954863182198259756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 11006148616) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171471) (lf 3227975) (lf 8560172053591711318066) (lf 1171471)) (node (lf 1053944579064422562) (lf 702645107706527768) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843418129) (lf 7600923351756606799930) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 6789068428839538032652) (lf 1974385) (lf 1974385))) (node (node (lf 14295441557) (lf 3228021) (lf 9003056064037875679324) (lf 14295441557)) (node (lf 1098981675520901284) (lf 9150539907251877609496) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 118211661586583) (lf 9150566958536455831630) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 8560280119092047478796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663780156267462668) (lf 819747502097350696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7010609527555859234970) (lf 7896161312436369653788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942115) (lf 93464864358442) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 8117396144929766834212) (lf 2023663) (lf 2023663)))) (node (node (node (lf 22541129293831) (lf 3260715) (lf 108864268189756) (lf 22541129293831)) (node (lf 56628540153895) (lf 7600761199080276983824) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 1116998268757737516) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 12348489736) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3260753) (lf 8707709980683172020280) (lf 9346855575561)) (node (lf 11068532865973856010252) (lf 9150341748868272947224) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 133605361361107) (lf 1080969471202000960) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 6567806579146423091212) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12282175639) (lf 3539325) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669463) (lf 8043537106642709839900) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278219) (lf 981902374833176662) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 101165002326036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615939732) (lf 131952334995500) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11658900734477227884572) (lf 963862685005742120) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852597349) (lf 909824987639660594) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 6789167522324991524902) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 103365502009386) (lf 286739)) (node (lf 1237135) (lf 105558217089088) (lf 1237135) (lf 1237135)) (node (lf 106115557171361) (lf 9150449844055423057960) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 1062970465587028060) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3522871) (lf 134153707094086) (lf 11476770955)) (node (lf 57728185999399) (lf 7084387473004291375120) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 131949717749804) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 882808885621522440) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 8560181066288524214332) (lf 82814444134824463330082835)) (node (lf 12550856883) (lf 9150404799263056248856) (lf 12550856883) (lf 12550856883)) (node (lf 6241820693) (lf 954876376337989708) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389332) (lf 8560090967907697573900) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1269787) (lf 89619861962768) (lf 1269787) (lf 1269787)) (node (lf 11511308769138242289688) (lf 7822239228152575868956) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725718556749) (lf 891789698409218060) (lf 68725718556749) (lf 68725718556749)) (node (lf 70926889558109) (lf 9002857866071852417044) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 846770193803214890) (lf 2483101701)) (node (lf 1319065) (lf 1117005968225271886) (lf 1319065) (lf 1319065)) (node (lf 11953868503918561476612) (lf 963862687556223016) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1908841) (lf 738671705165299720) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3473729) (lf 134155183489116) (lf 81000834017446539126980612)) (node (lf 127555698237606) (lf 927820696397660176) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523139655) (lf 9150449851752004452406) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 129749620490248) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046451145187346) (lf 3309933) (lf 9002920942854914785348) (lf 10182981046451145187346)) (node (lf 16443138197) (lf 981868287690899480) (lf 16443138197) (lf 16443138197)) (node (lf 134705007206549) (lf 131949717749836) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 7453367388276404027404) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 756694358065217564) (lf 14698373275) (lf 14698373275)) (node (lf 136901614182553) (lf 954848888547278876) (lf 136901614182553) (lf 136901614182553)) (node (lf 2097372) (lf 990873288258060308) (lf 2097372) (lf 2097372)) (node (lf 1007727) (lf 108862657576996) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 129754318340146) (lf 1006706695)) (node (lf 10773096719422698307588) (lf 684626313297985552) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893165191) (lf 102259682132012) (lf 13893165191) (lf 13893165191)) (node (lf 15638241449) (lf 1062939679260966920) (lf 15638241449) (lf 15638241449))) (node (node (lf 5301985295) (lf 3162443) (lf 9002920932959310135346) (lf 5301985295)) (node (lf 33538124898341) (lf 7600761203478323494936) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513271052884099088) (lf 864793391358541882) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926084186193) (lf 666609716033650700) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14295408773) (lf 3252619) (lf 14295408773) (lf 14295408773)) (node (lf 1098981675520786580) (lf 9150548914451132366872) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 135254360244374) (lf 1117005965608026190) (lf 135254360244374) (lf 135254360244374)) (node (lf 66528306077753) (lf 7231862348601457147924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186381) (lf 981877088682983464) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 954848891231698972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 13154902084) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 8560136017098110894116) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79790579942186610048679940) (lf 3391789) (lf 120958896275516) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 702640715028725776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 117653516156972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 13556596744) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035172900632860393480) (lf 3195219) (lf 8117450199120411656248) (lf 10035172900632860393480)) (node (lf 11142328850567594852366) (lf 864774695634173976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056162730178) (lf 7896134310629814681664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 8707628891700623392780) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 3473791) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 783712100156801052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1117024657305698416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 111060607123476) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 8322048044) (lf 270363) (lf 270363)) (node (lf 12953559197) (lf 7822203205952626606120) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 1062952873400983612) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 103365233573926) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3440913) (lf 11409162282) (lf 1204357)) (node (lf 2214830105) (lf 105564056027200) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151776) (lf 963862685006004264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 765688905285599240) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3309881) (lf 129755928952906) (lf 11476885643)) (node (lf 57727112224777) (lf 9150449830861283524624) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132727140421) (lf 7822284274044454305838) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016824868412175078228012) (lf 1062952873400696840) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14161191059) (lf 3309923) (lf 945859281344397372) (lf 14161191059)) (node (lf 16308986035) (lf 837753101896597528) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045637) (lf 113258019799116) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 828739302619283468) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959644179) (lf 981874338628845584) (lf 3959644179) (lf 3959644179)) (node (lf 16711622839) (lf 7822257242551085383708) (lf 16711622839) (lf 16711622839)) (node (lf 12839492372788973043788) (lf 990868890211549196) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 68727329235005) (lf 8707773011286746021908) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 8707709972986590625834) (lf 4630618117)) (node (lf 1335331) (lf 1080980466318344259) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 9150666016837537234984) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642281) (lf 846758097832804360) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720907) (lf 3178821) (lf 7231970451485188653106) (lf 86321394720907)) (node (lf 58827026571307) (lf 954842294161932304) (lf 58827026571307) (lf 58827026571307)) (node (lf 130855776895174) (lf 7896134305132256542774) (lf 130855776895174) (lf 130855776895174)) (node (lf 16175194319) (lf 1062970465587003400) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876947) (lf 3408241) (lf 9003056050843736145988) (lf 10268876947)) (node (lf 12416491669) (lf 7822347312344609701912) (lf 12416491669) (lf 12416491669)) (node (lf 1098995421161226388) (lf 8855392031758801862734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 9002893890470824935436) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477261) (lf 837759151358033948) (lf 33537319477261) (lf 33537319477261)) (node (lf 32439015923739) (lf 1116978477548535836) (lf 32439015923739) (lf 32439015923739)) (node (lf 2097312) (lf 846766896274964516) (lf 2097312) (lf 2097312)) (node (lf 909407) (lf 120957285662756) (lf 909407) (lf 909407)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 108863999754296) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 8855121781696298680336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 1080966172666970156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016041) (lf 1062940778772611080) (lf 16712016041) (lf 16712016041))) (node (node (lf 13892722831) (lf 3342667) (lf 1098976173398556722) (lf 13892722831)) (node (lf 59927477723179) (lf 6715371531134182948888) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026216531) (lf 927843786141843514) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323209296) (lf 90169349013516) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1677910023) (lf 3187075) (lf 1677910023) (lf 1677910023)) (node (lf 31339772698647) (lf 1116976278794076184) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885273) (lf 963886876812034132) (lf 8120885273) (lf 8120885273)) (node (lf 136905775554793) (lf 6567806583544469602324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914654638221) (lf 95668450738220) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 963856090486456348) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 14093639762) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 9002893903664964468772) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740061028098951421958) (lf 3440943) (lf 108864805060676) (lf 9740061028098951421958)) (node (lf 100616656707719) (lf 8855193839290336739344) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410416439435) (lf 8322121772) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 15838576648) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389081661512712200) (lf 3424599) (lf 990893079265935416) (lf 10035389081661512712200)) (node (lf 131403384971407) (lf 1116976278525018136) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 7896161332227578953792) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 107761535320076) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 92369916026920) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 85767007600668) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 516104) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 127553281785876) (lf 8389615675) (lf 8389615675))) (node (node (lf 778267) (lf 95668451377198) (lf 778267) (lf 778267)) (node (lf 516151) (lf 819747496258879528) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 990899676537126980) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 11140726822) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 7305757421183091310630) (lf 90117)) (node (lf 86441664369572614215221262) (lf 864793393975787578) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 7084387486198430908456) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 990902975072010314) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3195187) (lf 127556503011396) (lf 2885787659)) (node (lf 8486322021408760414342) (lf 79169937834000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 1117009263874179116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712109) (lf 97861903990792) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10738606220) (lf 3293529) (lf 7453367414664683094076) (lf 10738606220)) (node (lf 8781505959233624260750) (lf 8043564126041450856472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933397) (lf 8043744292016778559552) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 120955675049996) (lf 16846315731) (lf 16846315731))) (node (node (lf 3825410057) (lf 10939760707) (lf 3825410057) (lf 3825410057)) (node (lf 66524279136297) (lf 1080949679992438812) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126020867820175514) (lf 129749620613128) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846250203) (lf 801722102901522452) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3490067) (lf 134151828045866) (lf 1204363)) (node (lf 4362346513) (lf 119857706909772) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 9150512894450206359592) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 882782497342062600) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 3506491) (lf 15838576720) (lf 15944059559947)) (node (lf 101716168335525) (lf 1080943082922934288) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 8855392014166615818286) (lf 59928820162573) (lf 59928820162573)) (node (lf 16108069098) (lf 990899676335603720) (lf 16108069098) (lf 16108069098))) (node (node (lf 14161436819) (lf 3178857) (lf 8560235109484052758588) (lf 14161436819)) (node (lf 12416606357) (lf 8043645190834743672856) (lf 12416606357) (lf 12416606357)) (node (lf 134705007206611) (lf 981902372551442508) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 7305757406889440149516) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537361547) (lf 107212584615960) (lf 10537361547) (lf 10537361547)) (node (lf 12953526425) (lf 7600923335263932383260) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 12819005460) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 6789167521225479897124) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 107764085456946) (lf 11074117765)) (node (lf 1351843) (lf 119857707188314) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 95665833492524) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028456) (lf 1062930883167813640) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 85771571798154) (lf 3342661) (lf 8707709977384637136946) (lf 85771571798154)) (node (lf 129204361715851) (lf 9150666003643397701648) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434573) (lf 8043744286519220420662) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 6272559594774731063308) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525703317) (lf 3539313) (lf 1062964968028782672) (lf 117108525703317)) (node (lf 16443220117) (lf 927825094444171288) (lf 16443220117) (lf 16443220117)) (node (lf 7986667603) (lf 9150548944137946316878) (lf 7986667603) (lf 7986667603)) (node (lf 16577781975) (lf 1062926485121794060) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 1080953531236483100) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 8855364982673246896156) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 1062939679261450276) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 801730898994544676) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3506473) (lf 129754720993336) (lf 13356032135)) (node (lf 30239724216359) (lf 6862891436130552741904) (lf 30239724216359) (lf 30239724216359)) (node (lf 1900742) (lf 954868679756480556) (lf 1900742) (lf 1900742)) (node (lf 7315742795) (lf 1062942977795899400) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892968591) (lf 3490127) (lf 8707908135768241799218) (lf 13892968591)) (node (lf 59927477723149) (lf 7895963151853741735960) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 954868679756578880) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 6272640659568023879692) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838921751) (lf 3441021) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 756690504405811228) (lf 135802102669491) (lf 135802102669491)) (node (lf 189124053745688) (lf 1117009264142909524) (lf 189124053745688) (lf 189124053745688)) (node (lf 136905641238713) (lf 8117333085738890510356) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719730829) (lf 113260637044780) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 864783491727196200) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 16376127604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105585) (lf 9003074047650059616292) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 8707908129171172032550) (lf 90119)) (node (lf 1564833) (lf 102265521143866) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 864783492532666408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 1044950569250971730) (lf 16443547813) (lf 16443547813))) (node (node (lf 80396297311661228071944203) (lf 3326259) (lf 115462009143366) (lf 80396297311661228071944203)) (node (lf 22542605918217) (lf 79173159059472) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 1080983764853276716) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930605) (lf 1062947375842476040) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3422724115) (lf 3490139) (lf 8707746011679214305340) (lf 3422724115)) (node (lf 11289920815357227327522) (lf 7822239225953552613400) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135158293) (lf 9150666030031676768320) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 6936777489418304241676) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640532) (lf 89619861700624) (lf 101165338640532) (lf 101165338640532)) (node (lf 66524816023577) (lf 7822203199355556839452) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605901) (lf 12818939916) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732084845) (lf 9002839851673342902292) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1089541) (lf 3277077) (lf 8707691958588081111082) (lf 1089541)) (node (lf 1319069) (lf 963883580894396494) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 954855488301465640) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1044912086343319560) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 3375425) (lf 134154512400466) (lf 42333143965709)) (node (lf 101166412513444) (lf 7896134284241535614992) (lf 101166412513444) (lf 101166412513444)) (node (lf 59929625468941) (lf 7822284278442500816950) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211051) (lf 1098987168514752520) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190542357) (lf 3178861) (lf 8707908141265799938108) (lf 46731190542357)) (node (lf 16443220147) (lf 927825091357147160) (lf 16443220147) (lf 16443220147)) (node (lf 134704470319253) (lf 1080983764853276748) (lf 134704470319253) (lf 134704470319253)) (node (lf 1117027414004498644) (lf 8560136003903971360780) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14698111123) (lf 83567984533528) (lf 14698111123) (lf 14698111123)) (node (lf 16711622809) (lf 9150449837458353291292) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 891794096455729172) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 101166076067876) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 115460666966066) (lf 13221798021)) (node (lf 1351717) (lf 6198790635077291409424) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 1116992771199516716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 846766893925957640) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973575) (lf 3260743) (lf 8707746006181656166450) (lf 1140973575)) (node (lf 1053937981793255562) (lf 6862891440528599253016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052884099148) (lf 7822284280641524072506) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856946257) (lf 6936642381429482881036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537312389) (lf 3277173) (lf 9003074085033454960744) (lf 10537312389)) (node (lf 1098981675520901268) (lf 954846692208443416) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 135254360342726) (lf 981897976786665550) (lf 135254360342726) (lf 135254360342726)) (node (lf 2039929) (lf 9003056020057410568204) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 837761900606865448) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 8043735265026314502172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 12819251250) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 8707691955289546227748) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13745036271621) (lf 3309867) (lf 111063291478076) (lf 13745036271621)) (node (lf 30239724199943) (lf 7822122127965194256400) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 105561438289964) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 12616957960) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898509) (lf 3293521) (lf 7453367412465659838520) (lf 44531361898509)) (node (lf 1433647) (lf 756688308603781144) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 1116998268757835840) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663525096) (lf 6789167508031340363788) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 8855193845887406506012) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978131) (lf 9150666042126304673878) (lf 67626206978131) (lf 67626206978131)) (node (lf 1121531563521933496) (lf 103364025614356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414157133615939724) (lf 136350381572140) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 1080956277062205480) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 882806688410271800) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 6936741474914936373286) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 107763548586026) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 107215269232704) (lf 1564815) (lf 1564815)) (node (lf 869299194305118368) (lf 864783495753891880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449944167) (lf 1062977062656868447) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3178809) (lf 13556645962) (lf 13624254603)) (node (lf 57727112241161) (lf 864770298393133072) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 136347764326444) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630956) (lf 945859281344233480) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 3514795) (lf 9002902924058358759484) (lf 10134659219)) (node (lf 12282388627) (lf 7084387477402337886232) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 963883575726948428) (lf 7852433477) (lf 7852433477)) (node (lf 13724936103172250681444) (lf 8707664920497642422284) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946378251) (lf 927831143100301328) (lf 1946378251) (lf 1946378251)) (node (lf 12953526455) (lf 9150404801462079504412) (lf 12953526455) (lf 12953526455)) (node (lf 51132995575837) (lf 909804096918732812) (lf 51132995575837) (lf 51132995575837)) (node (lf 70926889492573) (lf 7453367392674450538516) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 7748479281151949111338) (lf 4630585349)) (node (lf 12953329809) (lf 113260637421646) (lf 12953329809) (lf 12953329809)) (node (lf 11953940561512599404548) (lf 8855419032465845207080) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642343) (lf 765693303332175880) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017453136398098442) (lf 3506497) (lf 129757942218856) (lf 81000834017453136398098442)) (node (lf 127555698237604) (lf 7896161305839299887120) (lf 127555698237604) (lf 127555698237604)) (node (lf 100949364644900102929465358) (lf 864791192335286326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 134148203872264) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981044251920580612) (lf 3342701) (lf 1062957271447371844) (lf 10182981044251920580612)) (node (lf 12685090981) (lf 1080947480969445400) (lf 12685090981) (lf 12685090981)) (node (lf 134704470204565) (lf 136347764326476) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 882782498147827724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 89620667007004) (lf 1286173) (lf 1286173)) (node (lf 9150449853405433495704) (lf 963856087936237596) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1802400) (lf 1044916484390510612) (lf 1802400) (lf 1802400)) (node (lf 1007711) (lf 111061680865316) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 134152364916786) (lf 1543577607)) (node (lf 10773348923201055662114) (lf 7600743184681767469072) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15503909063) (lf 927843783054671916) (lf 15503909063) (lf 15503909063)) (node (lf 16712081641) (lf 11140382728) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731956875) (lf 3195211) (lf 945853783786258482) (lf 9731956875)) (node (lf 24741897609229) (lf 7895909108658213191704) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052884082704) (lf 954865381221695546) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 13577380161132323242088) (lf 8559955859918876213260) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 963853891463200792) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 8043744303011894837332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131065) (lf 738671708118220820) (lf 8121131065) (lf 8121131065))) (node (node (lf 121506572230797) (lf 1080956280485314600) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 8043744272225569259548) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 13154115652) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 8707709969688055742500) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9739988966106397196292) (lf 3457325) (lf 127555966140476) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 756683905188560912) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233316286277107722) (lf 119852807847980) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 655368) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389073414974177288) (lf 3277139) (lf 8707746009480191049784) (lf 10035389073414974177288)) (node (lf 11142328850567594819598) (lf 83567984345112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8043744303020015894674) (lf 8043708263219759530048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896947) (lf 97865930522636) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642887) (lf 3506559) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 819740897712635932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 76972189384712) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 9932767252) (lf 8389615731) (lf 8389615731))) (node (node (lf 270351) (lf 95668450983982) (lf 270351) (lf 270351)) (node (lf 105565801365660) (lf 8855220874082240544808) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693605) (lf 891820484734795844) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 107763280150566) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 115460130095146) (lf 1335429)) (node (lf 2214830097) (lf 113260637044812) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231119008) (lf 1080956277062467624) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 9395339272) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3359035) (lf 134153975529546) (lf 13624369291)) (node (lf 57728185999369) (lf 864770301614358544) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 954858784151928878) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623227781164) (lf 1098981670956531720) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013723795) (lf 3342691) (lf 990895278289190972) (lf 12013723795)) (node (lf 133603213598867) (lf 864774696439644184) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 963886874261880908) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250566740) (lf 8117396131735627300876) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107127827) (lf 1080953530431176720) (lf 6107127827) (lf 6107127827)) (node (lf 101717107875993) (lf 8855274910680699322396) (lf 101717107875993) (lf 101717107875993)) (node (lf 12839492372788972978204) (lf 1044912086343999500) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68726792364093) (lf 91270471270436) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 7453367404769078444074) (lf 2483200005)) (node (lf 303139) (lf 1080981569252753494) (lf 303139) (lf 303139)) (node (lf 15369543813) (lf 1080956277868068904) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044900) (lf 882786895388639240) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 86321394720901) (lf 3195205) (lf 846774591849726002) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 8043744265628499492880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813011087502) (lf 9150512902146787754038) (lf 113813011087502) (lf 113813011087502)) (node (lf 16175194287) (lf 1062977062656868360) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108257235091) (lf 3441009) (lf 9003074065242245660740) (lf 117108257235091)) (node (lf 16443187365) (lf 7896134288639582126104) (lf 16443187365) (lf 16443187365)) (node (lf 9003002017000365523092) (lf 9150539936938691559502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 909804095912099852) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 864780749122306076) (lf 33537050976269) (lf 33537050976269)) (node (lf 94902964506261946789871642) (lf 85770229088284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 882795693293994020) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 127554355527716) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 111063023042616) (lf 11208351879)) (node (lf 11342749829) (lf 9150269686876188377104) (lf 11342749829) (lf 11342749829)) (node (lf 15637995717) (lf 1116994970222805036) (lf 15637995717) (lf 15637995717)) (node (lf 9150666052579048063144) (lf 1098969576328445960) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3490125) (lf 8707809056576439468082) (lf 11745222795)) (node (lf 59926403964941) (lf 6862945483724127797272) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618214931) (lf 8855392020763685584954) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132188991568) (lf 6936714439023520940044) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3691192343) (lf 3219847) (lf 3691192343) (lf 3691192343)) (node (lf 30239992635415) (lf 756690502258327580) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120868889) (lf 8855419056655101018196) (lf 8120868889) (lf 8120868889)) (node (lf 136905775554745) (lf 6936741465019331723284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506840682637) (lf 100066497314860) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 981870488995971100) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 14764728412) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 909817290051633188) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740061028098951421956) (lf 3457327) (lf 111063828348996) (lf 9740061028098951421956)) (node (lf 127005875314855) (lf 9150341744470226436112) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768011) (lf 1117005965339246636) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224444023324234301610) (lf 16375513096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87970662170764) (lf 3178841) (lf 1062950674377605176) (lf 87970662170764)) (node (lf 855780147877691534) (lf 83571205570584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 8043735284817523802176) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 10939293740) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 927827290380140572) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733373595) (lf 107758515421192) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 129752305074196) (lf 8255332411) (lf 8255332411))) (node (node (lf 188431) (lf 837769597188259894) (lf 188431) (lf 188431)) (node (lf 516143) (lf 7822239234749645635624) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 1044942872669577284) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 127554489745446) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 8560136018197622521894) (lf 155653)) (node (lf 1319067) (lf 102265520750650) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 8855274917277769089064) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1044946171204460618) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 3227955) (lf 129755526299716) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 954842291477250064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 116556554731564) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930661) (lf 945853783786012680) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3342681) (lf 882808886426894396) (lf 1204243)) (node (lf 1466419) (lf 6863008534118911098904) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 8855401031261475225664) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 127552744914956) (lf 16846315699) (lf 16846315699))) (node (node (lf 84626873552489231146975240) (lf 734170311808974864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 1116978477548273692) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020317460381850) (lf 666609717040283660) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846250171) (lf 7231952420594004721684) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3178773) (lf 6789203553321033809962) (lf 1335435)) (node (lf 10805813401) (lf 131952334995532) (lf 10805813401) (lf 10805813401)) (node (lf 1614019) (lf 7896161319033439420456) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 909804095508938760) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3178813) (lf 16375513168) (lf 42333143932939)) (node (lf 128104447402149) (lf 1116971880478769168) (lf 128104447402149) (lf 128104447402149)) (node (lf 59929625468997) (lf 9150539919346505515054) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906717924) (lf 1062957271447273480) (lf 15906717924) (lf 15906717924))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 9002956967253887303740) (lf 7748434236364146507923)) (node (lf 16443187379) (lf 8855301930079440338968) (lf 16443187379) (lf 16443187379)) (node (lf 121510330785941) (lf 1080981565829988428) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 846753701128798220) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550643867) (lf 837759151089598488) (lf 12550643867) (lf 12550643867)) (node (lf 16711688377) (lf 7822284264148849655836) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 801722103908155412) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 6936741473815424745508) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 108863597101106) (lf 13221601413)) (node (lf 1368227) (lf 131952335093872) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 864791188308672556) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 1098959680723648520) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 85771370446980) (lf 3162439) (lf 882803388868755506) (lf 85771370446980)) (node (lf 129205167022219) (lf 1116971880747565072) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523155985) (lf 9150666024534118629430) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 81373255860236) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876933) (lf 3178869) (lf 1099008059235991632) (lf 10268876933)) (node (lf 16443023509) (lf 7896161310237346398232) (lf 16443023509) (lf 16443023509)) (node (lf 103367511432038389123694614) (lf 963883578277150798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 1098955282677628940) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 89620667662364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 9150512887853136592924) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 882796792805621798) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 8117369123332002562084) (lf 2056439) (lf 2056439)))) (node (node (node (lf 891803995751956615) (lf 3162411) (lf 134152767569976) (lf 891803995751956615)) (node (lf 56628003282983) (lf 7084252365015470014480) (lf 56628003282983) (lf 56628003282983)) (node (lf 1900740) (lf 963875879145439276) (lf 1900740) (lf 1900740)) (node (lf 7315742763) (lf 1098971775351734280) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842263877932630150) (lf 3211601) (lf 7231970454783723536440) (lf 7600842263877932630150)) (node (lf 11068316684945203691532) (lf 8043537104443686584344) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 133605092925651) (lf 963875879145537600) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124990184) (lf 91268860657676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268893331) (lf 3473789) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 7822176177757792567324) (lf 101717107859607) (lf 101717107859607)) (node (lf 189124053729304) (lf 8855419057754612645974) (lf 189124053729304) (lf 189124053729304)) (node (lf 141303956185273) (lf 8560054943508725055508) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6936696433977169445004) (lf 117658683621420) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 92364077367336) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 16375513183) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 93469628776486) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 97867943788586) (lf 155655)) (node (lf 1269911) (lf 105558217064483) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601568) (lf 7822284270745919422504) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15369543845) (lf 1062964968028889170) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3359031) (lf 127556637229126) (lf 9597722763)) (node (lf 57727112241189) (lf 7822203192758487072784) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688581) (lf 119855089664044) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 1098976173398310920) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5570207763) (lf 3539291) (lf 9002893916859104002108) (lf 5570207763)) (node (lf 11289920813158002606098) (lf 8043600154838469885976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6241820741) (lf 1080969472007602240) (lf 6241820741) (lf 6241820741)) (node (lf 68727597867109) (lf 7748434228663000907788) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 101165808427158) (lf 837759150552727568) (lf 101165808427158) (lf 101165808427158)) (node (lf 66524279021593) (lf 6863008536317934354460) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398229021) (lf 801717705861644300) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084829) (lf 7231970434992514236436) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 872488965) (lf 3293461) (lf 7231970447087142141994) (lf 872488965)) (node (lf 10805780625) (lf 981897979403911246) (lf 10805780625) (lf 10805780625)) (node (lf 1613893) (lf 8855401018067335692328) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1062926485121237000) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 3408193) (lf 127558113624156) (lf 42334217707533)) (node (lf 127554691580068) (lf 8043708236831480463376) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939107644646129676) (lf 8043645207327418089526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 1062960569982205960) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182728842672787832836) (lf 3195245) (lf 909834882237677636) (lf 10182728842672787832836)) (node (lf 12013838485) (lf 954846689524023320) (lf 12013838485) (lf 12013838485)) (node (lf 134705007206597) (lf 1117012562409111628) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 8707709956493916209164) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 927831143637172248) (lf 12550627467) (lf 12550627467)) (node (lf 106115288604825) (lf 864776898684125212) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 909808494965243924) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 103365099356196) (lf 1056863) (lf 1056863)))) (node (node (node (lf 882795696851353733) (lf 3178789) (lf 120958225186866) (lf 882795696851353733)) (node (lf 24741763391493) (lf 684626311150501904) (lf 24741763391493) (lf 24741763391493)) (node (lf 14430101703) (lf 100063880069164) (lf 14430101703) (lf 14430101703)) (node (lf 16175145189) (lf 882795691481792520) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154255887) (lf 3293511) (lf 891810588123512882) (lf 3154255887)) (node (lf 1053944578863022218) (lf 7084252369413516525592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513254010252525584) (lf 8855301948771138011194) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 62129856913489) (lf 7231790286609372577804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670533) (lf 3309941) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476094877844) (lf 8043744270026546003992) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 118211594469526) (lf 9150666037728258162766) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147509) (lf 9003074034455920082956) (lf 8121147509) (lf 8121147509))) (node (node (lf 86322065875085) (lf 864783498371137576) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 8855392004271011168284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 12819300408) (lf 1892581) (lf 1892581)) (node (lf 1153058960071049406) (lf 7231970443788607258660) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 22541129293829) (lf 3326251) (lf 12617121852) (lf 22541129293829)) (node (lf 56628540203047) (lf 7895909104260166680592) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081278475) (lf 113254932774956) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 13153894408) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 3342673) (lf 882806687403638840) (lf 44531361898505)) (node (lf 25841409253391) (lf 819738698689380376) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 105561438388288) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 6936741460621285212172) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 9150341751067296202780) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961290) (lf 1080981566635507798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315186360) (lf 107762072190996) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414155484147122316) (lf 136352529055788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 1116985074618040360) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 1062950674377728056) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 97867675353126) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 108863060230186) (lf 1106053)) (node (lf 855771900466610318) (lf 927847087293972544) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1153027620231151800) (lf 927833887450169384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 666609712007053320) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3211577) (lf 120959835799626) (lf 11476787339)) (node (lf 31338833158153) (lf 7822284257551779889168) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688525) (lf 7822239238048180518958) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016382146554406048989228) (lf 990895278289027080) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10403094675) (lf 3162467) (lf 909830484191166524) (lf 10403094675)) (node (lf 16308953267) (lf 837753098675372056) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 981897974504865868) (lf 5704818709) (lf 5704818709)) (node (lf 13724936103172250681428) (lf 7231952416195958210572) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959660571) (lf 954852740864573456) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 7084387479601361141788) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 76972189941772) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 7748515297854340235284) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 8117414162626811232298) (lf 1409392645)) (node (lf 1319057) (lf 963886879429279828) (lf 1319057) (lf 1319057)) (node (lf 11953940565910645915652) (lf 9150566937645734903848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243881) (lf 9932275720) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017453136196747268) (lf 3522881) (lf 134155988795496) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 8855391997673941401616) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 954863182198439990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 1062964968028782600) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046450943836164) (lf 3285391) (lf 1098986069003206724) (lf 10182981046450943836164)) (node (lf 12685090965) (lf 1116976278525280280) (lf 12685090965) (lf 12685090965)) (node (lf 1098999269653364932) (lf 7896161339924160348238) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 8560172032700990390284) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 85766403620892) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 981870486714155036) (lf 1531963) (lf 1531963)) (node (lf 17181671584) (lf 1062930883168428052) (lf 17181671584) (lf 17181671584)) (node (lf 974959) (lf 11006509092) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 103366441533496) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 7822104113566684741648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036103) (lf 954865381221548076) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803241) (lf 801731996492808200) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731956871) (lf 3244363) (lf 990889780731052082) (lf 9731956871)) (node (lf 59926403964965) (lf 702645113075236888) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 1080966172667117626) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 8707529812508821061644) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 9150666008041444212760) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885333) (lf 8855401042256591503444) (lf 8120885333) (lf 8120885333)) (node (lf 8121032761) (lf 91269397528596) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521223348365) (lf 1080956277062393896) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026797) (lf 8855401011470265925660) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925351) (lf 655423) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 9002857874867945439268) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740061023700435124228) (lf 3359023) (lf 129754989428796) (lf 9740061023700435124228)) (node (lf 96218610196615) (lf 756683907336044560) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 131948912148524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 14764703752) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512728588) (lf 3293523) (lf 9002893914660080746552) (lf 10035389081661512728588)) (node (lf 96218744414351) (lf 927825091356885016) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 9150512907644345892928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 101164465455116) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 3539327) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 837755296490553372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 81370235961352) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 115458653700116) (lf 8389615723) (lf 8389615723))) (node (node (lf 778273) (lf 954858789453594670) (lf 778273) (lf 778273)) (node (lf 532543) (lf 9150368779262130241576) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 909834883244310596) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 120957688315946) (lf 1138823)) (node (lf 4362346525) (lf 116559171977292) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 1116985074618302504) (lf 565315) (lf 565315)) (node (lf 108203214782563847118569510) (lf 801717702841434120) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13624500363) (lf 3391803) (lf 14093533264) (lf 13624500363)) (node (lf 10920940896786378440740) (lf 927820693310636048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535388872717) (lf 7822347324439237607470) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302051044) (lf 909834881834975240) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161207443) (lf 3424615) (lf 1044938474622943292) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 7600923333064909127704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 1080980466318344268) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 8560117989505461846028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3959644171) (lf 89619862355984) (lf 3959644171) (lf 3959644171)) (node (lf 136901614297257) (lf 9150422815860589019164) (lf 136901614297257) (lf 136901614297257)) (node (lf 12839492372788570325020) (lf 1062926485121916940) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 114852675792889672658419804) (lf 6936723459416915230756) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 1062942977796210730) (lf 4630683653)) (node (lf 319523) (lf 1117010366271782998) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 1116985074887098408) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040680) (lf 81369229328392) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 702640716170477700) (lf 3227973) (lf 7748479285549995622450) (lf 702640716170477700)) (node (lf 90068884532266470469812234) (lf 8855401004873196158992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130855776895118) (lf 8855392018564662329398) (lf 130855776895118) (lf 130855776895118)) (node (lf 16040943823) (lf 1099005860212703240) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312403) (lf 3457393) (lf 1044946171204337738) (lf 10537312403)) (node (lf 16443187349) (lf 8043708241229526974488) (lf 16443187349) (lf 16443187349)) (node (lf 1098999269653250196) (lf 954876379022393422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130743) (lf 8707773006888699510796) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 89620667269148) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 7822347314543632957468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 909817291058266148) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 129753378816036) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 12348686392) (lf 13355835527)) (node (lf 15369314469) (lf 684626316519211024) (lf 15369314469) (lf 15369314469)) (node (lf 1622212) (lf 102262903357484) (lf 1622212) (lf 1622212)) (node (lf 1925227) (lf 11408850952) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3359055) (lf 8560280139982768406578) (lf 13892706443)) (node (lf 33538124849165) (lf 7084306412609045069848) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 954865383906115642) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 7231862344203410636812) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 6715371533333206204444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189124053745748) (lf 981901275321548884) (lf 189124053745748) (lf 189124053745748)) (node (lf 136905775456441) (lf 7231889370199221420052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386137229) (lf 102265520603180) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860077) (lf 1116978477817331740) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 15570108511) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 945846087204864036) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1138699) (lf 3506479) (lf 13153992772) (lf 1138699)) (node (lf 6715398561535624495238) (lf 819734300642869264) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173398212802) (lf 113258019799084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 846774590507466760) (lf 1941613) (lf 1941613))) (node (node (lf 87970662170764) (lf 3211609) (lf 9002956965054864048184) (lf 87970662170764)) (node (lf 1071961176664260774) (lf 6862972505321892069400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820755) (lf 8855392024062220468288) (lf 6241820755) (lf 6241820755)) (node (lf 16443662515) (lf 111060070252556) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 102265520676922) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 954848888547016732) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020867820241098) (lf 111057050353672) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8255135803) (lf 134150351650836) (lf 8255135803) (lf 8255135803))) (node (node (lf 778263) (lf 864791194952532022) (lf 778263) (lf 778263)) (node (lf 1581247) (lf 8855256902879259574312) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1062957271447494724) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 129753513033766) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 8707709970787567370278) (lf 286725)) (node (lf 1319063) (lf 927843788759089210) (lf 1319063) (lf 1319063)) (node (lf 11806208975238779568160) (lf 9150422822457658785832) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676901) (lf 1062960569982378058) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885902347) (lf 3277107) (lf 134153572876356) (lf 2885902347)) (node (lf 1384489) (lf 1080943082922672144) (lf 1384489) (lf 1384489)) (node (lf 51132727140427) (lf 1080981565829988396) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129722662989) (lf 990889780730806280) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1543675923) (lf 3391835) (lf 7748515319844572790844) (lf 1543675923)) (node (lf 32439284424723) (lf 7084369463003828371480) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 9150548936441364922432) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643))) (node (node (lf 87971199107220) (lf 734172510832263184) (lf 87971199107220) (lf 87971199107220)) (node (lf 35737953443865) (lf 85770228826140) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 738667311078342668) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 7748461254658811691028) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3195157) (lf 801734197529428010) (lf 1335443)) (node (lf 10805813393) (lf 10939760716) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 8855392010868080934952) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 76971182751752) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559941) (lf 3277117) (lf 127557442535506) (lf 15944059559941)) (node (lf 128105521160359) (lf 79173159321616) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132458639373) (lf 954858786836348974) (lf 51132458639373) (lf 51132458639373)) (node (lf 16108069092) (lf 1098986069003108360) (lf 16108069092) (lf 16108069092))) (node (node (lf 1220629) (lf 3260777) (lf 8560280145480326545468) (lf 1220629)) (node (lf 12685041829) (lf 9150449835259330035736) (lf 12685041829) (lf 12685041829)) (node (lf 134704470319301) (lf 1117010363385823308) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114389) (lf 7748479264659274694668) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698127515) (lf 83567984271384) (lf 14698127515) (lf 14698127515)) (node (lf 12416524441) (lf 8043645193033766928412) (lf 12416524441) (lf 12416524441)) (node (lf 121510666338460) (lf 828743701672427540) (lf 121510666338460) (lf 121510666338460)) (node (lf 114852675792886373586534460) (lf 8707628904894762926116) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 111062620389426) (lf 11074183301)) (node (lf 1400995) (lf 136350381604984) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 100060658843692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 765702099425329160) (lf 16175145191) (lf 16175145191))) (node (node (lf 85771571798148) (lf 3211591) (lf 8117450195821876772914) (lf 85771571798148)) (node (lf 837765199679471754) (lf 6198808653873847435288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 864793388137316410) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 6567707499954620760076) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108257235077) (lf 3195253) (lf 8707908158857985982556) (lf 117108257235077)) (node (lf 846777896962130068) (lf 8855392002071987912728) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 135804116164807) (lf 8855419053356566134862) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 8560235083095773691916) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 92369915838504) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 927827293467426844) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 909820589593149482) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 6936804524210208047140) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13745036271623) (lf 3244331) (lf 107764756545596) (lf 13745036271623)) (node (lf 30239321546759) (lf 702640711807500304) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 1080969471201902636) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 11945787400) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3244369) (lf 7748479288848530505784) (lf 1187857)) (node (lf 11068532865973856059404) (lf 8855193843688383250456) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118211795902611) (lf 981890277923455040) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541484) (lf 93467883945996) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893319) (lf 3506557) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 7895963154052764991516) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 9150566962934502342742) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 97866467393556) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117288054694580748428) (lf 119857706909740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 954855485616783400) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 882803389875388466) (lf 7315726437) (lf 7315726437)) (node (lf 2105537) (lf 6567806593440074252326) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 101166478721066) (lf 155659)) (node (lf 1269903) (lf 105564055633984) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705568800) (lf 8855301938875533361192) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9003074085041038983332) (lf 1044956066809110620) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403029131) (lf 3424567) (lf 129755660517446) (lf 10403029131)) (node (lf 31338833174537) (lf 7822239221555506102288) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 1117024657037197356) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1062950674377408520) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5570453523) (lf 3277149) (lf 891816085681651772) (lf 5570453523)) (node (lf 11289920815357025861650) (lf 8855256894083166552088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852499029) (lf 1116998269026631744) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867093) (lf 8117369110137863028748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101165808427156) (lf 864780748316999696) (lf 101165808427156) (lf 101165808427156)) (node (lf 11511308765289750265880) (lf 819740899189112860) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605853) (lf 882782499154460684) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019261) (lf 8707709960891962720276) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 7305757423382114566186) (lf 1409359877)) (node (lf 12953329817) (lf 1080977171206242382) (lf 12953329817) (lf 12953329817)) (node (lf 11953940565911115702338) (lf 9150548923247225389096) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15503777959) (lf 1098955282677071880) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 3440961) (lf 129757136912476) (lf 42334217805837)) (node (lf 1044936279962468516) (lf 9150512881256066826256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 8855301946572114755638) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1098989367538040840) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 8707773037675025088580) (lf 83418980732527781374738436)) (node (lf 16443138213) (lf 963853888912982040) (lf 16443138213) (lf 16443138213)) (node (lf 121510330671253) (lf 1117024657037197388) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147507) (lf 9002857861673805905932) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111115) (lf 89620399226904) (lf 14698111115) (lf 14698111115)) (node (lf 136902151184553) (lf 927827290380402716) (lf 136902151184553) (lf 136902151184553)) (node (lf 17248788641) (lf 945837291984273428) (lf 17248788641) (lf 17248788641)) (node (lf 1007735) (lf 107763145932836) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1105927) (lf 3195173) (lf 127555295051826) (lf 1105927)) (node (lf 55528357437477) (lf 7084234350616960499728) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 864793387331960876) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 90165322481672) (lf 16712016101) (lf 16712016101))) (node (node (lf 5301739535) (lf 3342663) (lf 909824986633027634) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 702645109854011416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716465226540220432) (lf 9150449853951027707962) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129722695761) (lf 7453151215494289850380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474325) (lf 3342709) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675118133396) (lf 8855401009271242670104) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 135254360342678) (lf 1080977168588996686) (lf 135254360342678) (lf 135254360342678)) (node (lf 8121131113) (lf 90169885884436) (lf 8121131113) (lf 8121131113))) (node (node (lf 121506572230805) (lf 963862690173468712) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 9150539909450900865052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 12617244732) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 846766895268331556) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3375405) (lf 115461338054716) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 9150287701274697891856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918146) (lf 116553870311468) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726059) (lf 13288128520) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 3162451) (lf 7748515317645549535288) (lf 44531361882121)) (node (lf 61026049810471) (lf 837753097467297816) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 7822347334334842257472) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 765688907835981836) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 756690507627036700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1117010363654537302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968632) (lf 108861583835156) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8117414157133615890572) (lf 10939760684) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 92367298592808) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 882808887433527356) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 101166210285606) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 111062083518506) (lf 1138821)) (node (lf 1318945) (lf 1080969474624847936) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 954855485617045544) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 738667307118723080) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3277113) (lf 127556905664586) (lf 13624270987)) (node (lf 57728185999397) (lf 7896071233846752313360) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710733) (lf 864786791067549742) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630434348) (lf 1044938474622779400) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12013707411) (lf 3195235) (lf 8707773033276978577468) (lf 12013707411)) (node (lf 12550824083) (lf 7822257240352062128152) (lf 12550824083) (lf 12550824083)) (node (lf 7852433429) (lf 1117005965339246668) (lf 7852433429) (lf 7852433429)) (node (lf 13724918087124272316500) (lf 7453313345080875483148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107144219) (lf 954870333050617872) (lf 6107144219) (lf 6107144219)) (node (lf 12416639129) (lf 837755297698627612) (lf 12416639129) (lf 12416639129)) (node (lf 68725718491165) (lf 945832893937762316) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366077) (lf 8707745989688981749780) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 8560136020396645777450) (lf 2483134469)) (node (lf 1581217) (lf 1080980469741125716) (lf 1581217) (lf 1581217)) (node (lf 97926681115943859833552900) (lf 981877086065737768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642341) (lf 801722100888010760) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017453136398098436) (lf 3547567) (lf 134156257230956) (lf 81000834017453136398098436)) (node (lf 32438747504683) (lf 9150539902853831098384) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 1116992771199696950) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 1098993765584617480) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046451145187332) (lf 3375473) (lf 8707908145663846449220) (lf 10182981046451145187332)) (node (lf 16443220153) (lf 83571205832728) (lf 16443220153) (lf 16443220153)) (node (lf 1098999269653364884) (lf 8043735292514105196622) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130803) (lf 8707745985290935238668) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025429) (lf 819744752848519196) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064487979) (lf 1080949679992700956) (lf 33539064487979) (lf 33539064487979)) (node (lf 17181671584) (lf 12819136548) (lf 17181671584) (lf 17181671584)) (node (lf 974943) (lf 115459727441956) (lf 974943) (lf 974943)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 107764488110136) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 7895891089861657165840) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 963872580610506796) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145129) (lf 846767993437601800) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745239183) (lf 3293515) (lf 1044932977064804402) (lf 11745239183)) (node (lf 33538124898317) (lf 756688303235072024) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 102262903504954) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242064) (lf 6272631652368769122316) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1677910035) (lf 3539321) (lf 1677910035) (lf 1677910035)) (node (lf 31339772796951) (lf 1080947481775046680) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839167513) (lf 9150548947436481200212) (lf 5839167513) (lf 5839167513)) (node (lf 113643749955258445950943288) (lf 93468420816916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682645) (lf 92369916493864) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 9150548916650155622428) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 778320) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 8707745998485074772004) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740061028098481635332) (lf 3408175) (lf 134153036005436) (lf 9740061028098481635332)) (node (lf 127005338443943) (lf 7822176171160722800656) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 136347495530540) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 15570108424) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728584) (lf 3342675) (lf 909828285167910968) (lf 10035389081661512728584)) (node (lf 131403384971431) (lf 1080947480969183256) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 927847084676726848) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 103363488743436) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 89620667195420) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 864776894657429532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 90166329114632) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 120956211920916) (lf 8389615707) (lf 8389615707))) (node (node (lf 221199) (lf 1080959579020197934) (lf 221199) (lf 221199)) (node (lf 516155) (lf 7084369471799921393704) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 945863680263340100) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 111061815083046) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 127554758180906) (lf 1204359)) (node (lf 2214797329) (lf 116561319460940) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 92367298854952) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 828739301008310280) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 14764703824) (lf 7453250302387237781643)) (node (lf 10920940896786378440712) (lf 954842291477512208) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625501773) (lf 7896161322331974303790) (lf 59929625501773) (lf 59929625501773)) (node (lf 131957302051044) (lf 107757508788232) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12013756563) (lf 3506535) (lf 1062952873400860732) (lf 12013756563)) (node (lf 12685090995) (lf 7822284261949826400280) (lf 12685090995) (lf 12685090995)) (node (lf 64327135043605) (lf 1117009263874179148) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 8707691942095406694412) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107389979) (lf 756694357796782104) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297241) (lf 837755300919853084) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853205) (lf 738671709124853780) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658419772) (lf 8707610890496253411364) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 101167015591986) (lf 4630814725)) (node (lf 352291) (lf 117658683932758) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 95662612267052) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 945837291111350280) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 702640716170477700) (lf 3260741) (lf 8117414167024857743410) (lf 702640716170477700)) (node (lf 102816082649227) (lf 9150548910053085855760) (lf 102816082649227) (lf 102816082649227)) (node (lf 130855776862350) (lf 9150539923744552026166) (lf 130855776862350) (lf 130855776862350)) (node (lf 16040943791) (lf 1099008059235991560) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408787) (lf 3482023) (lf 1062960569982255178) (lf 14295408787)) (node (lf 12684927125) (lf 8855364980474223640600) (lf 12684927125) (lf 12684927125)) (node (lf 1761367) (lf 8043744299713359953998) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 9002920912068589207564) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 927831143905607708) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 945846088077295652) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 134151425392676) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208417415) (lf 3424553) (lf 115461069619256) (lf 11208417415)) (node (lf 1026913085091496068) (lf 6198808649475800924176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15570878660) (lf 105558217064492) (lf 15570878660) (lf 15570878660)) (node (lf 7449976939) (lf 882798990016725000) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 3408207) (lf 8707854092572713254962) (lf 11745222791)) (node (lf 59927477723173) (lf 756688305382555672) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438002440724053245970) (lf 8043744288718243676218) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 8560027917512914272268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691175955) (lf 3391869) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 6862945485923151052828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189121772027928) (lf 9150666041026793046100) (lf 189121772027928) (lf 189121772027928)) (node (lf 141303956283625) (lf 765693305882492948) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572181645) (lf 105564055535660) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860061) (lf 783718697226567720) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 15839256684) (lf 1990851) (lf 1990851)) (node (lf 2105593) (lf 990882084149657636) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1006739467) (lf 3522863) (lf 115461874925636) (lf 1006739467)) (node (lf 8486322024707362447522) (lf 837748699420786704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 981897982089117834) (lf 963886874261880876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930667) (lf 882803388063301640) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731948684) (lf 3227993) (lf 8707908139066776682552) (lf 9731948684)) (node (lf 1071961176664260750) (lf 783709903146827800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933445) (lf 9150539929242110165056) (lf 5704933445) (lf 5704933445)) (node (lf 16577880275) (lf 9395896332) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893641) (lf 105564055560256) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023607) (lf 963856087935975452) (lf 66524816023607) (lf 66524816023607)) (node (lf 990912328639266970) (lf 115455096930312) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16846315739) (lf 7231925398996240449556) (lf 16846315739) (lf 16846315739))) (node (node (lf 516111) (lf 981884785264377910) (lf 516111) (lf 516111)) (node (lf 1564859) (lf 9150404808059149271080) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 945864779774967878) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p32112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c35f85e2a47b15042b04431883a10c291dc23f01060af291cc7e30b713b260c1817f1d91106e3f3841aa46f39a40778ef4a46b3da40bf8e68a4671f143de876ca4631f4c3d0522f82d6153a8b9c4210cce45cc914522d8072489a915c205041a061a914c23f01120af2913c5f1086d230648888c0a44b0814106818ca447043401d850b22f648867ee8132905b2444416521f871a1c5a90ec8c3105f22a4417521b8096031a90cc4a5094e38b2896c62f2259485e06c84bca42b0ff43f38237082d484e3f382370831484635883fb019a0bc2907c95f12c224e2906c6b10d161b5a905c7d50815482620e849b0be210ca8d8c5ef006246c2903c5ef0f2e1a62902c8651099480e3788517021604cc1869201820620928ffc235227d47d63f391f4a3fb060c0bf8f84a3f71d743b287cca3f305fc28b813291031bc428b810b0e322bf4187410392b2220207fc103041203fa8fbc17f1ed947d611b85b89fb3036407e4fd79fae17dc2f9913a9faf3f5c2f78fd8831f3ebc1458ff28317062c103818e86bb0fe41ae51f38ffe22ea8f8c601018d47be0198432a3db109c02e80e308b1409e11f8241204d47ae1b0912ca3d318048f3c043018d4796049847ea3c7069c0d1847ea3c31a9c01481a10429477e455887592da21d2109c20b042603f28eecf4f05163d5241bc961106d476e0b5818ca3b31b648cad19511b9459e119913f81ae040212fcfb51ff20a2c73940c78486097a061c0c3002e031a140c245050144ce0498480a25b09148b34f3ba146123c8494f339e7644cc799912c9e773cec248848f1e853cee89f84a91e75475e1fe841aa3ab17f43b1865aa3a707dc07a51d1832e15c2799c497091e3cca8c0c0e32301473e0498482a39b1dfc27485809d3f3a7c75884a91c4d472e2fd91c98cda1a828e3c041028600a28e2c3ff0f0a1ad43e651c38b4a16d20f7c237083507b60f6820503dd470628f810b026946fe1c383811951095e2f68256a37b186c02c844aa37708b40c651b984aa46de03a91b5909e1ffe4ad87fea3671aec37351b1847646be16f82588edf08d43f385b88ed71dbc3df876aa35b078c06251ab8476095a8d4c92f10a1469e14c8254a34b00b425180ef0161466e11d80372335468e11d82d104b1468605e81cd03aa08528cfc8bd125f2544497519d8f2e1c623fac7f512961c628cdc2e104b146663a3817506e523464688959109946362fa803d0a3e10da8bfc6df0dba1f328bec50b021a04d28bdc5f704b145e63a381750a9d3f7e09a8fdd90a620ae49a882a9fb71d643af87cc96071ae437347f98d760c02375c09101791a6e21487f88d2f1894153836500be0a0a2dec69b0b7a1a5a372c6e50f821baa3fcc679013a12023f7c5e90ffe20143f787f9128e24a438b85c50c7d23160c1875314b5124e3c283ca85f7170c31e4007800e00144624143822a044c10a40ed8192039c067806b01da0334249917d22f200c417d802f005645ec7a78425087a0304049808f018e077c29481431fb63f7c7ee857f0ad22cf48c08b02a2f700c43028fbca2f345f48bd82fb805e0bec015860d084a10f4063814f1ee50bee17d8033005e3db401580c10122031c0ef81dd20ce404c8408345065a0ce4843904320ae17a43cc86f1230a1d443898afd910225644a242fb806645e41218033005e00ac7b6825f018e0304196833f039a05040489013210637448339043054a0f241db82fb15f9124e8bf80cd01da01ac06780e7092646628c0c6c509790bfe20182fe89831b142604493892600c47da4f3580c200a2004c00900064602462c6f10619124e0178f7309262314019802f1eda00cc8c64493805e3dcc24988c58056231246bc85b119b24444664493806600bc7b685ef0e1600cc017802b018e03040ef8091012640ec83d8f352102404c24988d6a33303b48be51978f761b644b5919592da24da8c9c95911a123163068425232610f23f5c7eb1189461600380052309464e0a7814915924646567868f15a945de212917690cb2564432518f918e234a8c6c345210d462e249908091af0024003800305b20aec432886b0fd61fe449588d70d3211c43cb9130a0771994331903a91e71fd447951898c7e24963f78924a30f18fc2e28710a2ff039c07681b322fd46161db86f1061d221e3fa8886918f1fbc46351838e9e3c228c0c66308e145fe01580c722fb00b477f517b806600c47d7517388e245cc43551798c0218343039136a2ef1824299843ca2eb100c17d51738ff2235a79ad067067e3db276ecf351dba17fc76f485992b221628b8c85912b2224a433c88512a2219a79ac6010c1a3cd240dc93f10351a9e0b7817300511a8e35385cf0d4545be0b8816d005145b606c80d5005213ac2c0857f0cea12020b2c16702ca00a220cc3fd083145ae06680f6a2d31b9c2fd86e8a2cf018c14143ed87da08a420c41ff83fe07dc3bc83bf0f46226c4b6895c881b0fd42065165815203c28b1cee705c240828b0ced91f7a0b6c7d0515f85c23c228aec1a3034e120a0ebc1cf03ae085212ac23b04a9456e3e187bd034a0f328acd0750d9e41ca8abd0510d9e413a8aac05b00be08528a9c0450879454620e851508613b068a89153005a00c47605153a2a238c401b8e14a2a300bc01a803b1c2d453e17182d91dcd453616c82df1f41) (ReplayFast.packedGroup 6 0x3e5492f523f9cda144c73d522d81ee207c36c522791e622fa911c7770add483e90787a2a41b08440c6520b85263eea20dc3fd083521b64368846a4071fdc422491b8406246a8fcc0f50dae207e40f8942a3df1ae425f51d18bea4a1a8e0c6b90dc1468e2268550927f1ddc49f51a1819e03da8c3ce1b1cf20b6c72e517b8d1645ce0548f06a2db034c8b6516b808246828b2c5e9230d454612292949d2b100c91f488184822202593c24124052b6601791f892eb1f4c90649738bee46724b8c21b22c925be2018e9492db12a4916496b811245ca4b0c2df24a9257e1fd924692b72b64593495987ea482a4aac23b2445254620e9226929710748f7493f8b5247420f7c7e303dd24f601d917a922717dc8d142578476095a488c03d23810c26120830884a308ec128440f87ea103a178c3fb05e10af611f82bc857708fc15d4475884211d2485c22322d5111620f84448897107c225435f87f20d7a138c23d04e109be11e826e85e70fec1794471884211c2129c23b04a5096611d8258861f0904187430b84820c2a205c3f5081510261fa8408880f0fd42034433883a10ca45bc03d22a110be20e842e886f107421b44df8846137a223c41f088d112620f844889bb108c26e45718b5215c2259c5ad096515b62d4856c904722dc41148b5916e22d2448c8b7112121fe45b887e903f22dc40f42039226080a088c913022120f6489883c91b7244c46d48e39226238a454c91312152076489881c802722a400948579152215a409c8a91025201e4548806911722a444547f792221fda481c911120523ae48888ea9023244440848f5922223d249ac93f1279238649f88e090f724fc43d4873927e21ca430c93f10c124564aa89148ff725543fd48f992aa23e2490c96112bd241e4b08906913b258444e487192c221c248bc96d122d20264b6880891bb25b446e489b92da226a446c96d1119247e49a894a921f24d44874901926a2402453c935114d225e49a889691cf254447348d592a22352406c951101923f64ad88fc91cb256c472489592b62252424c95910911fa64ac87e891df256447747bb92e21eea48ec9750f75246e4b987ba923325bc3dd491792d61eea30ec9210c39245648e861c9097247c30e45cb922e172a424c9150b95211e48d85ca908b24642e542039092080a420c8470405208e42582029043211410148099082080a088c82302211fee41081108117202404540138ff6004a3fbc7f700251fce3f980128fe31fc400947ed8fda004a3f4c7e9002546be11d85ef235d4a96024852f08790eee1fb83ba877b0fdc1de43bf87ee0efa2b7c5a90add15162d58544896b16b425a4473884211ca237c42108dd138621184e0a4fb109493e526d854a49b220dc2370835454e2129152a4b7109492d5259885649628f5c62f23d548a63339228a3c710a48f151e5885247928e7c429239d463620e918ca33717cc8cd51c38456470a899c429226546f620f91bc8ff3100c3fc449387fe124a17ec40305f90c0e2018302858f091c16342cb848e0b2a164c24705914a8e2149152887b109421e447f885211fa23ec42908f90dc6200837086eb10041ba437788020dda278c42b09e10f461ff83d087970ffc1e543c987fe0f22141c245050509fe122827e850b091414242cd848e0b3227cc42b09f113ce21584f284fb091413e436f88020dba1b9c40106e50fb61ff83ec863b092418e42cf848e0b3a22cc42708b112062148480890710a424144f7885613da20ac3fd0829105e1fe841688270ff4209515d8852457293cc42724f149d61cf9274a543181c8f35245848e49128ccc40123311a5e1228696a53f01248bb529d8d761ba294dc10b061a480409a52998202016c140483392aa20ca94bc2b71f414a5689682830c4a1182421c84304054a4e01e8434a52304d4947d21d0869217e4aa885e911f2554447528d8d761b8a945c22d02014a260d281e4a50f1c5c942c435250723044a65281821632c242ec87510b949fe416894ca4fb181421e527b8462063293cc0630c5e116293bc0df01b600a221ac41d086949d6200873d02d20dca939cf7720e206ec781527197ee1b827cac5010a2e144c7ca44f5885613d2937c5cd018d49b6121862523e20054141526b843a0f5c934c195038920fe45b883e9d2b0b041e54bf78d6e1ad42f14b07880205a41b7495392aa254a56ccb0717ee2b741bf8ad897ef0e2c1c28bf6960f0e341c18389160d390674a8e41037e070470a4e419c8206ec71452678c4a196a74ace391c4206f474a4f3f891e12a479f521b8c1a486a932c103117132c620e803d0266487421a44f58e0e13d2593ccb1164d316e62d8bab173a0f545c252638e86114c2a852618e86154292fd0871efa1424855525d8462062227ac12309e9333e6148b4900de2ada62dcccf18d20f5c62d43cd87fe0f322dac2310b6921b6454886c996332c41c3837d17fd32c660883811961496e025843c964f2c44574837b164d496608c84f6a4af18b431487cc861b09041864ccf87b60f84667525585c63b62929c42b023213d2928c42b09e9493e30b80570c7e01dc926c929100b2444402524ba122426c25890a4a4930914312827ea48f033417943cf87fe0f3a922c679013a0b32180c4030601490e1fe8229082549067738ef705b23c1a91fc2fd0d87)) (q (ReplayFast.packedGroup 6 0x230421942cf8cf20274167545789121a52a2ac66708e1514e00a843ca8a32cd4a26d44d196d513e00c843ca89b0df41c28ceaa897042ca1b9449a4fe2b62a1bc5e9286d511e47988caa63b17b498e8256a88b00c412b5443a36a01daa20d1b504a950fe2f4874f249d50f62d680d1040550ee0bf8076a7ef042c9fb543982fe04caa1bc6f1282150d63fe8076a86718bc0318284a8631f0ca17c20b0b7150b601d817d27ed50ae3298766a853175400e8284a84f19b48e75425803a02faa11d333038950860c18076a83f17fc952541d810a506e42a8811016950669988258888b185c22254178ae6473aa0ac0852349504e0c08132a8231d3c28b8716a8171824a054c4f87be313aa07c853123e1c4aa06c6fb0e55502e2969152a813156426f540782461c1c18e54058bfe454a657cd0b070a32ba9fdc3ff08064feaa01c17d249d312e634837d1895487e378810b28060c344448103105a251490f8132a8070e041c19401826649fc38b4083810602d29ffc3b70cca48ea9fec4bd08b14fee04882c6a7f300ec9fbc1331fba095a9fac61727e7015c22553f1807604cc7ee91aa8f971f0c3e5876ca7df1bd408784dea7db1c5c9f5c91f10a54fa63788716a7cf1bec92c53e58d621b5a1fbc3f70ef2245a446c88d11554ba611192e8a7c700fc21793e1a5ee0952382c247048a0bf2380c7050e014f7e3bc87a2a7bb00ec12853db8156086c0e353d98f7e15429ebc7c10b714f562dc93d3841212f29e8c66f0d394f3e1068584a643034499053cd82d6061a9e5c7c90dc508be1178412a79300c414a85f7278f01dc9e2d1b523554f0e8f984309e6b08540908f34a7831f7c3b453bf81a6035401453bd8b4a4afe3ef92a883274afc20740a5814a064c0e353bb832a0ef63bc83bca6b308dc9ac53b98e8a0dda9d8c3af27614c361f382b726194b8e2cb92e2a76f0fc490953b5852a3eea9d9c5f908694ec63f091d6a5c70f7c97153af9cd2418414c8faaa75b45bc014831306e54eae3538550a38f024412391c6a75302440624f898e660e143ab4e8f9d1e05fc7c453a7870a056c9d2c73306bd4e8e78282e11f75440677a82e11f5543fe88090ff0ea6452a880c74f0eaa44029d0c0af1e0d4a5631c9294a73f1a2c3d3515f9f7e457c85b539d83420792090c121023a08529cdc68d0d12324a9cccafb0d122bda9cad3950d1a2d5a9cbc4e30a954e56347868b16654e4e00a801d01894e460d283ef03c94e3e11585a50b654e363ea87770b164c129c5c5a10b6d4e260d283cea2d31ef43c0878522d2178a9c3c6c501c612fa9c2cfad1dee0b4c808538388b60ab29b0c16326c14b761ea82b725b94e0622d82b2a6ff0efc206937d913a22b29bdc09126f319bc16551dfa3be0bc29bbc6570dc9484611192110fb621d4455840ea65302a476c531584361f4c0559314a3a7245c99441478436207441e91d2827704ec0a38028a6574cac07a537589c6153a9b9c05504e14d963629364a6e31ddc3d1536f81861a8c783536da6a607129b5c15d04054da60ba855083ff0adc0ff5367a4ee0c029b2c0e306014d8e0d281e8a6c31cd41ae535fa302491492a535d8fa6086c34580a923f14d6e0b1873512354d663f385b6a4bf497c07b53578f7a1f042c1820f09794d5697081c6a6a720f445152e3832a1de497181c6a6a3015430c9202a69f0104375534da5c21e829a5c16b23454d2649285caa68f138c8bc525581c64952985c22b26154d161159238a687011493e5341841e040299fc23524714cf622884baa6773a64803828b1fa54ce641b81c683d7069c2d081ea9e773cec83e5337881a4cd60e39333907a22ca998d2f708694cbe85182df1f694c5634493148fe7119c8c04159841216e20abc15902ae0c3444387f2a65b06840d18028a657206c42048df920e237a994c9370dad24ce4098932a64f0adc80853258e7e1f32991c46926431acc25947018e021f3220cc7e508314c7e35982f0a63b18fc98dc925109d4c663e08300a62f1e141e75315819a1ac48fc5313832a0f5c0e3531187ca1f54206530f819a03d2986c1950ef20efa985c7e30b6d4c2633782c8a60f1f54982c40d26071e8c980c92111594bfe11180ad25d14bf615b83bea5e31f9c97852fb8cae4702972c7db25c91afe8ba83010d7e0b3297cc1f725d14bde42b88c2a5eb033415b80f5242221d440a52f3a2de0dd2978c22f075a475a07dc22d01f54bbe0b48372a5db033497452eb808202fa974c40d257e03d218dc78106354b9e06a8100863706a418d83d0a5cb4b0c95986d6a5c71e8c970c83f12d14b7e06c8100a5bb067c3be83bea5b708241088186a5b305a41ba52d7889e178a96ac2d51fc9474e8e981c6a5a7189414052d1a57e1032967c22b0b714b3635784b281fb083c07e52cb832e163c964c7770ae14b1e2f982e123364a9e8d4869892bb1de44ba86b1056e24dc43a889b254e0bc20ffc7790f4607fc4ae887505e14b1622684ba8f5704ac0e246db8f92154236ac6db0f561b52961c21d25831f6c20652bf903a22ca95ec40d05d221cc45852bb82d2062295cc9350db14ade04980c4a56b126c77c52b3916a250a958c2310b714abe2899056a55b0e1c20352ab846a16e2954c22b0b6d4a9e0fb83bea52b1abc36c525f91ba205292ac6c505fd491e35982f29f2b) (ReplayFast.packedGroup 6 0x1db248dc73302b6246a466c0152849216e42d88cd237956ce1b28282ab63125c259488da74e223420555af86fe2bb2726c02f1c9956b60489174ab571a2463555a9a49a01d205bc1e3018502ce3e087c90ecd000e05b8003016531765c383d718b9569e01980752b4b47cc4a555a3834a0f32ad0cbef0d122f92acfcc6718d61a2462f559d81ae45d2acdc0d7044e0402accc0910181565e63c8c5107b2317a8a0d13b228212447a65595844e0792ac9cbeb18361a3c61d55918de24742ac7c103061d563661d83e3181d562e378810b061d562660983e716c1561e19083ccab0b003c05a55838216554aac0c099059529fe5308a7f07be2a2a8b6c20f22d9525e2f99496a9a300dca68486d884221b28b4c7c722d152762f4949ca93f0a3ca4f54938bce524aa66c039299953ae01b94eaa9b317bca6c54df805a537a9fbc03b27ed55fe9d190b2a73f1f4c9cf531589924c524aec3dd12b94bb611192ecaafb144caba54bb8bf252eaa4cc037293155ee01d91aaa9fb08eca7e517d806a45f2a4ac5e7292952ce2f894b2a8af179ca2b543d87f650f29ffc2d927fd4c8e0689322a55b087c95655798bf255e2ab2c7e523ad532e0b89564a5870f8496151a78062469a9f3c03f29954eee1ef93baa71708ac9c55311843a4c420f5c22b03d5476e11891da92df1e144b7496d883a25b20f7c3fd03dd24f611d893c8a5714ac9f35579807e10caabbc045256d55d62fa8434aae715cc24153698e8e4da2ab6c5a32ad90d76399835caae31684985556f8122023417f556d89c655ae0d38580aad308ac2d955678f921f1c3848bf680bb017410a556584f20dd29dac29b2769558e11380d504293f7e0858fde9493087411182211491558635e85e2aabf1a2c3e986d6aabb033c26386af0969556e37e872aa97700fca5d555981220b32aabc7270ed555561d58188a6270874989544fa89e13caa01c5e90ea2487ca0155538de20c32aa8c8ef09bd553e2a093eeaa9b17ac658554b887e18c42304fdf80763f7c8d555498c12454aa16c2990bda50b40069460aa8f07749755413821a504aaa2c50b0e2d550e9f591aaa50f1d3c2dd85c5250d550601d8132aa7f22f44978690a50f00fc943553d8bb61744352553b81220b2aa9cc807119d4f1e02a93c6aa6f14046ab55358e9e1c42a99c513086954c633f863aa4b7183492d552f89625492a93c74f2a4e22ea31ac635109109be30c8055052609ba8d3c5ed234d54b65e780a9156d54ae33782ccaa53012493e45698ad252daa93c9250c75549602c861b0891513e2e8944e8feb1fd445f54758b9a51d2a91c5f519615486099882b117e10c2a8fc605254954762ed84f8a99f533c461551ba6021e7aa8cc1332a2f49fc38c531f81a24c7aa8ad21d025d544e47e88baa3bf034435991deaa23077c061550f8fb61abc11184c725734ae420747f1901a1fc295cd2b91161543698087a0aa17510403d54c18de2042c21a88b9118622fc081882f29814cde336847ca5f3165c26480ab04361f4c1f292f9266d54263c381b1079d541e1f283df162554162fa8945129a040c460800708694c163ea87772609540e3ee876ca403042c378813324020c3a07ec20501f950462f49410a81320b447a9408aa03016413754ff8d921a72a6bc62529ad53f6170893ca9f70b4c73154f9909a466aa75c2dd29d553de415880ea9eb1f749e5d3cb0ecd53ce16e8258a9e348e435154ef8e9e15728bec1bb22f953b633786a4a9d706ec7ef8258a9d319b424054e78e221a2431d54e58596175414054e38cf2120aa70c8572335537e25180ef016d537604284970161536e2518aa2a88b0a64a2254578cc61b3ca2b4471810a198c238548b8c2e522aa6cd19d03762534416917ca477199416d923aa9af0d8414154d58c2e18fa238c49708e1534e18f82b2a9a348848cd54cf905e04caa66c4a90865532e01b80311c45532601d83b702160af44348865110e213418785bf04b1531e01180c4a98b15cc92c54c3807e4ecaa60c91f061e24441ef8718a97f4c4440488aaa97b087499b54bb886e230c42b8258a96f043ca5b54b98bf200fc12c54198bf200fca0c54b78dea1382a5ac515026952ce24786630d3152c6007830ea95f19b43524957916a255aa56c88b108d52ae08188a4a9531f6420754a787ca3172a52c5cf0bb61caaa51c5c506195026a048132a827140ca0946958cca1a52a50c02300320302a4fc05502fa01c28cec50b0dde4672a4ec7510e2d526e28a8434a9330b8412a549784a646a68d48694a917015ca4554958c2e524e367863ca92301d4a47d24d0c7952363aa863ea91712c4224518f8c2e18f2435d18f08e1020e4358811010552268da93dca90f1bec928548583064f22a2cd4592355520e0ee80c4a90346ac42a880528ff060ca31547d81ce02faa3dd1f308694cc601f933104a951e6019843523e601d2a2ec03f28b92116466884490db199c4369228a6931bc49a45477870a0e2c622526f8802100c13e80150802100c937827ea8eb17543525473802a031aa14c3ff0802100c1649429058d51c64029462a8df1b24351546d8c061cac2ed869ca8d7045c18e54698c061caaa33c3ab0ed9519628f9280a8c7015c03b5461807605f414a93c6a8bf1bec08c852b24a1517699891aaa8b7249431e545990aa))) (q (q (ReplayFast.packedGroup 6 0x5a42b75ce6920c20a4c7f74bf995be302c1be8bf8add33074605837f17f15b9e5f18ad707162fb2805d16105aa458a7f0cf8721653e9616d82e31f493e1e73c82991f79391e08594d09c33386416d82e11c8d396672c900b1fc20a2c75d4e599f0e39441468e589f0f0a647c352b3a5665a22b72d2c12db34accb465455811251527cfd6d907653e2e56f8c1d0716302a7c3cf9f05263f827c2cf851f16141c7c356e3852a394ab70c10d0a1232c2b6fd4b92dbb4bdcabc559180665642b6dc3512db30d841a751b5806201cc8da8258adaf17dc85b56d58bda452a314c62905015b4e85b851f1ef55b46146931cad9f5b3c28f850921f95b3e87a850b21dd5b3637786f11d093916b668e3b1c7e141c72256cdad9a147c2848eb6ad9b3a9c2858ea0ad6f0a2cb5b56cb8d9e39e2b64c00d00e55b1e3788718ad8b126cb3056c3a10e145c7b6520b808214948dc4fd1a41639dc7e88e48a4175b0c9058f9aad870a641458ffaad8339dc14b8e48a98f0064a634fd185320a347294e978dde1c6272bcfd11d2e392c1468e569fa35b047e882931f395b06145829920095afe73c8e4905aa3972b5ece531c920a2473456bba1460b5480c56b9853246da047c08f01895a761eb969c97fb2ff461c4e199c320b5470b54fb9c5a53ec72856b780aa46de01891b7235556ee4a580332b755ad601e851f23a15ace02b80551fe959be383966ead6300ec71d56af8be646aab56c5f11fad5a867da82e11dfd45368a696a0ad573eec80f82d521655aa6244849b20f55a9e80982d51f5d40567d882d5202945368a6902105a23ef2363c6730d8d5a9680882db20e9453e16b914f20415a8e3e092aaad43404483a82d51f59312e6258af0ad3f21d498f569d832a52f2ad7cc4b2b5e2be2b4dc8a110f64c7a81ccf2d20720b4c7e9503d9e86447c16b903cad330f5c1f08c50ad2f0f6c6635685824213ca5cdd68517060f545cd56958036009406256938bf61a82b48c7db081d4f862fc93e0ad1f0dfc1c58b08ad1b1f6c36b568b926a1b4ab44c7db0da55a1e3ed86d325664b02b42c3e107ae31625c9cb9326c22f5ab41c427084a1172b40c1230a7159fe3bc81952bf559f63bb81970b1e15baafdd5fb0f4543de24890f6acf70c548cc567980b209c2548c361056529960a781ec8f5716543d54a6394c629941ef8a90acef081c2db564bac9633b26aec5970b1a164c6ae436585660d941564a6387b20f94531567584420864532567382ca0632b38c44d26d159be09184f6acdb4ccca6556578622595c1e6566b8b4a4c2ab34c8b302fe20f40e45441a88201dab33c01b004a02fab32c6030d393f6611a8fd8acc71f6c20554cb8fb2102a8dcc11902a5189e31384589f2f12447cb4cc5806246e2587cb0f06fe2c92657ccc5195d3336a6593ac975334345d483df19994eaea3b93aaac73081cb1c56558dfa5952b30c5f12b4d597e3388480acbb023c0468214acb70124294843cac1b023cb065659813208528ddd28b042246ea9a0c2052681595e10683728a6b10ac2128534acab585429c5653808203140118152aca305541bb46bf81a6031206fc01d01be1afab27c6bb2c5559362ad8ce2ac97163c6735649874a106ab23c7c10f9250aab22d3232c87238c45956418746106ab04c3972c1158fe9558a86ac7b081c2a7543d832a50f20e1c1c50386128424a9320a95752ac1f4563ba3ce03faac0d581079958e61088100abfb1654afe5637874e5862b1ac141031558ce226854aac6301d44028888ac5f091412483708c3f187c32d536d8b2a4eec1ef819526d958b601891b7234d58ae33486a0aac31b04ab056298aaa321ab13c319079958962ad8c8eac472e0c1f28c90989b0df46265621846e4ec2b0fc3a723b55876139839d2bb5586e99a840aab0f0cccac356198292062aa3bc42b084e152a625d4771895585e0ba837722f25856124842b0e0e178a36dc2070db5584e32c876cac23014403a49a39342268c2f149ed93d627b42f1560f872e4bbab06c1d30189582e18a8372ac130c5497756078efa067c2b744e589ca152ab02c5e309ca45e2b01c2312471580638787a082df15440b7854aabff025416548df91be4c8aafec7a12bf74b840e255f9a61a065444e8842abef180c3b355f5825607223f8c7f1016907be1d081eeabe71a3c2cb81c925c21e9aaf8c81d114557be11b9238abdb0c448cc55eb82ea0ddaa80d5ad0d7d216e42d9500abd308142c04cc587160df4662416f82de13daaf3c20d06ed0d760ad835cabcb01d43f6c7ff0fd9578e447835eabc325649809370abbf17ec9e2c60508c901c69e28070ab5300fc21b518f80ae56a48c7472988721ca4307550b8062542a08fc11f04295776289848f12a1576e0ba8374abb30e8420d55d7807e46aa9f0c03f27c1540630d9500abab081c2dc55d3843a0f944ac4907920e22b29f0d3e12af157460cb935526e123462ab8c868397234423941c9839207c40e551eda4f247b48ba55cf9abe33f41bf8cbc97fb303c1bf8bfcab9b0e3459255cb80be0a0aae4cae7181e0df45fe55c78b3e4d62ae2c0930181570e68e868b1a4157063458cecab7f06c41e855bd80c60a02addd1f300f556ce02f95b2ab731a2c3468c1eab6f0154ad355ad81b656b2446c7d904422232adac6010c1a1192a12c7c10f92) (ReplayFast.packedGroup 6 0x1344341884b893208023fdc8ef2ed51a0e2f28e110b33126c10044d18bca181c26884991b8200fc0fec5ab0a261d3c0fe8434811701a46f285e50116044624e82008117022c6f285e50222141c702976b006623cc45f842f093635dc3038d8282233794034808b0222173c2f285990c0e36fca0b8dbd0c3b121410045999bca01a42c385cf09a2126c242976c89a31794100c5ab0a261d3c21781fdaa261572088c5e50b5a361c3038d9d09361b3c26588e511765dba045c0690c623794125860f03fa022c24285e5007e38142e786a30d9208042cc80c303be044401f851f09a116662f2803f1c0a17442e78d971b2655cc2b9802309ee13ec268c435250e549a100c6c90bca00fc2d680e709a2239445d953283fb1274045d46f2e8501a66f285d10b9e37742fd86011b3622e446185992326215c0348d831aee126c237803f12a235f46bf8573282e49646b994fd1ae901a645d88e51172464c2e785e50b5a00cc7028de1093611bc26684cb01de01a46c38dbf282e36f2034c08b00d25162088cdad282e36ba045c8bf120216ac045851f28b201bc2af408b8b5622e43f585ad088e039c8c9846f0bca00cc70288c3100e17443fd8915279201dc143828b01161bc47078da11b4a5dcc04980911b8d022e44f85ab0fd616b42238857235e08ec081841d0bca1ee43db87b303f207f404594b905aa1a0c1df884906161874448835e811716ac3f585ad088e215c8c9846f0bca381420e94b904761ee43db81f903fa080416a8683011621243f4811110951fee07387fb122b01bca2c47fb8b561fac2d684470476464c23785e50066381442b8807083a17443dc87b703f207f49e48077050e0a2c48a94b90d06212437887fb002601f46d097731b4b365c9138d929b4336ac6d38da523d63682bb9c1df25d5383e46188571c1d5dc628f813086171bc41854d9b8bca5dc4019894b1c0a48246cd57719b0635dc01f92088b33144c45f890f1bc2126c2cc8ddaa4b3149492c576f8a2610ba913c525298916662d485989c1f0b54a5c4d9b8932366a702c5071c09366e24e84851b35381621a92272ed5366e2e7976d0bf6366c7078e05282e382abb6ce111b3a381ca0b8e0caed716a42d586ef09b95da66f391eb1b8925462d485ab0a0e1bbcbb489508b331e542cc5769a44e1372bb3c8ef11f55d9600b843caec7023404984bc88df16b42d4866308dd11162d685ab08895d8614b957aaebf16b42d485ab1a2a348c2d9844d040e1532baec7e30b6153fe2d688f111ca53fc26557438b5a5d0a043c865010e0af40cc87e8aeb7198c2395759805a01d22dac7df0b695d5e3cb85ef0d255d561308300adff1aecb7f54e3813a538a9e9d3d30b655d4e11885b2aea31f0425f574f80360094060574da2aa0a12902d20504b15d2635d87f92e920bf2ba5d74b0b2e162c5e9574b9a4634a42c78bb28dff1c0c37f87ccae93036c1665743aaf25d0c26557478c4a0a0aba2c4d32e87239c45e57418df21bdc3e6573f84360f9c05481c6ae7b088cb9dc3e308195ce609e814b24ed491e0689246ae6f1acc131895eae6b071441b88ad080d1ce639c87370bc55c9e35784c70dad49d61119726873f05a4118873d24ea0e7c0c4833127815cce11180cf0fb61abc263922cae6308d43f391d6a5b30e7c96c572f8e761d9ab96c44d23465cae10884beaa07194ca815729844601bcb93c19301ed5c9635c97238fc61ba2b90c44d08c55c7e35780cf24595c76012848280f71cec2a8407980f6000403c571b8bea24443789516ae331f7c2d85717a1621434843571581de3c22b89c7df0b6d5c4611196e4ae1f088c206570d832603d2b85c03b23565c267ee812ca5a3088c96880f0ae0f1bec27856f1ade24204858851f1eed07c63bc81f0ae0b0d441a386fd06394dfe10d83e701525742960c7bd0f8a1d9a44ed15920d921de3e387bd0dcd07c61ea82b70fb61ac40f882f103e607dc9bf41f190ee21d444e88ab077e07c4960570384625c063ef85b8adff19543ee86e8826f17e4284810d27e104c609b800502615bf62fd85d50cd647ec32d44b383ee12ca5afc3d916bd5bee0de81c11ed5300e5b08c1307be300ab7cc51f2831526e017949aa93f00bca4f54cd8be253328cec5ef2339536601a94d8a417077c90556ad8cfa5ab2b3ac21f2ce9582e3a0960aac3b1cf4b0e435d870a0d72272c73f09c955f6019957ca93317cca4c56e98fbe4aaab04c7412c11576e3a395daab7b18bcade4f35884e3cd2a04c10d2811055e0ad8156a2c70e1c62f50fbadd2458c87d8ceaa2c70dec1c48cb6a1f70e0c6544f33870e0e245a44f319e663bb6776849b094612247984f8b9f1643ec8b18ceaa1f70e241c68b1a9e3f3c7c87d849b09463c5287dcf19095243b278fd0fb21e6127478f56c3894e126478c56998ea61d5485a5163870e2cd28b0c51729a140e676b9038a25f4584805916305a63c1a7d2d2d51ff93cf6b618edb8a2614547be4ed79dae3b6a79bcc5f2d322de2776ceed091612748974eed9e6e121479e4ed785c60b6416f8ed69db73e9476d82d51dd93e961708fa4adef3ed4a0c907cadeb08342c054598bf200fca2c56f399c60f845d852858bea00f428f92850e355bc6b788f7d0a323db2b78c51d0a36421ab77c21d2db14ace9599690addb148492d56d9adb2)) (q (ReplayFast.packedGroup 6 0x12fc69b8d490ab62cf2348d7010b721efc3e085512e5604462d685a9022234da341c5131bf5154e108855289d316b42d584e88c432acc2648d548b37349c694870f1a3504462d685a9022116662448dfc8aff1264283849d090a147c7018d931b5a482c700457d8efe1e0c2f1455d8d7212f2282c5f70a0a1e6474b453781b212fa274cd351a861c3c6a244cd95821c3c55f44cb917223bc28f976b0d4a3832222c01b004e054a100c6210e7e178a0fecd190e1e345a088cd490e1e352a045c63108c6379408881fd0d9e16b42d5808b099a1114100849f0e9e143c2658d750ab913362d58df70e9e140454b855c888b022c0348de5088a11be28b8501254a36ba222cde50e9e044436785e90b36240447e8927128e18ec2e287168403382428089148117379408881fd0d9e17a42d6874f08de080426588e911ca23ac480892d1252166c31d86430a1e170c30c82870d221e5c045921b088a36044698dc0888b37942f481110d9e16b410084cb11ca24b43a788eb125218ec2e18643050e07f423788e91202186434887970116486c2cd84fb0c6201a48a984451b7a23cc6c944458b5216ac2b98d9f1a45022e2cd85170a1e13ec6fa8df91b5237146f7808b0ae6046489683352cf613ca100c1110d9e11bc6f2874f03fa17a424f84a3040237d46fc8d8f0ae6505c2ed808b24b2240447e8da9124e251c28b88ed0c7650dc6dd85c51bce52741908dea84030444251849f0d9e37942f482011b32148492d86828403044424f8069008a10f42908dda83fb17a42cc411580fa06cc05e41119bca17a403481111bc207f408a843d24b64d0ca94802b1b0e36146b982990e9e145c0bf87ef00ee00349f841159bca17a403484fb022a161c95285210e9e166c47d890111fa23bc49389472ed6365c6d787fb120a4a84143863f0b8a504208ac4fb084a01a46f2874f0b3623ec477976b088a14dc6cb84cd009223fc69d84e908a2113422782010bc61dfc8e6857d022a026c01444e9947a44cc2be857f0f8a08342a744459bca13ec2cd88fb0fd6111447e89470e9e109431880690a5213a46cc8d851b2250dc4258d8d090e09243838d930cda178c229844f147913a6212804508c6239c47f84eb09d2138c51e84512ac25d8c0144a3d8b5a16acb8c8d4291ff16b42d494270b621f043ef93d31a91239e2d685a9040211342718a2c840316acb8c8a3c83fb04446f08de50402496c27d859b1aee18c4231925b09f637940fe85291afa376a0fec8fb11de5dac47f88e70b5a24540fe8d7e9aef496c27d8de50a42166c47d88ef2ed63762266c7eb11de1114bb58dfe840304446f080691bca16b410092a52a5213ec294891509425d7c69d94ff2ed635fc077859b099a35d647388fe9a7719ac336857c922b24547044a97aece5daa100c1111bc208043188de51afa2a5c27d87fb0b36241627d88fb120a23bc42b976b1a761484a228dc09a7751146df47fb89f636042cd852111f61fec6bf4a978c6204446f082011afa02840348de5087a369454b8d3b01de02b46ba8d770b3624f442b89049a7716ac69d844d1fb22aca69dc5ad15525ba43a78d3a952f122c00b8da701de2a5ca7485171b592a5e6cd80a1089a16a42d58fd923ea2a5c55d85ab0b4229b456087b303f207d43d685ab0e1e2afcb8183e514ae04acafd4da78a2e35d26d2cde50f6616a40fa85ab1b3e346c69191f51b3633942d08bb31a5236861f293069b3f16b42268d111a321c3c4a88d169b37145c6d84d7d884a01a46f285ad0b56161c250884b0a1e346cb908d10909716b42d485ab0a6e158c5108d131a4616c422784e926ae187633685e28ac716b42d4844d09c63452100c63108c507f625080ef099904466f285e91ba604446e982011bca36740fe85072ed623c447e856283fb17a40fe861d1c0d07f62f4884b08ce38342f48e112eda15cc2ed92591b6a00f40fe4915aed623c447e859a840337940348201090a52bc28985e9122a07f401f803d1b7a0cb46d649158bd237a4378874f0b361c5c47e8946840337942f4820091db17a428b803b0b3623ec48288fd0fd6215c4a384452ec246aca1b8df31bd60a1c146976891a71b3c2d684cb11da215ca22446f8b5a122423784cb09a32394469406980d217fc30286e509a122463ee972e89a322446f2874f00d2245436784d10bfe173402284631afa02ccb7497010fbe08241158767017e233439d809327f935f62d685ab1a9a5c846b549518fbe5cba48ac6051bc1204e00f81528ac71d3c2d5859b0ac6143c280851702f23844706920b1b69166e2d594ee89a3181426886cf1bc1134648a86050c1a17942d68d7d099623ac494859b1b86360c14c84d08b3716b426588e9121e240447688130366366c2cd89509b3706cc2d5868311e635dca6f874f0ac60b8c0bf8db903c2367a6becde109461a0e3418d868b3716a4479859b1b3125462d48dc31b82166e3ca859a922b181430685ad122a370c6c386cf0946132c4748901087618342d584391aee1d3c2b1855d02f205fc2808d9f237236fa48ac6050bca24546ce86cf0d0735cc01882990d065aba48ac6051bc223ce2d686cf0946132ca7088ec913f1684ab4489180d217fc6ee4683909e2494268c74f0c85022e2d5874f0aba13ec28b85011b5253146fb40699ba637942f280690116) (q (ReplayFast.packedGroup 6 0x153a274c57d0f9a12f439f84770bc511ee0fe808b0b72082408885b10b3e161c96784cb23ea13242bf859b08f613a46b0459b89d233f22bfcbcd09d311348f7447b83f21eb423741fd8222022c2d8859f0b0e4b3c95591f50b5a07e43d681fd19de34f45de8aa91a2211be1f280ab297907f604585b90462081c2d88587259e4aac26591f51bca16b4237936900f6166c0fe847b1aa2156c5a1447b8b5a07e40fa87ad0e1e33d45e28b4119760f941be884a88df11ec6f280690222022c2d8846f0b72082c1038205099616b4213862109d2498c341857d0b0a13b42a3857e8d0728c43878a3289d3022c2dc820b022216c4265873b0ac622442ba845b22fe13a2310c5b9041616c42d681fd14361cec2b1857509da15fe5fb87cc88f7022c2dc82310416081c08885b12556132c0348de50b5a11ec39d807b0ece158c2ba87cd2c56116c27486590b5a2cac54e8c1500de144c6bd44e99bca01a4088808b0b6211bc2dc82310afd11ee2cd81fd099223fa237c57308de2452045c4cb0222022c0348de50b5a1efc3de87e328ee13a42cc86212ea655a42d98205040e08d42c1858124c6154422a8683122a11ec22d84451a6d1a0e69c8aa909923442310c11109961efc2cc84e90fc647d404587b90b5a07d42d0868319de34f469c8bbd1a221a24310468389d21f8c3ef8de50b5a07f447f86830d121a3463e46838b5a37943ef84e9022207f43f188ff0b421a0a47fcd4f0e1e3532341c4e90fbe132c8fa808b1bca1ee42d681f50d0633dc6a888ff25652886244849b1be923fe1bc838b23b62d0a341c7b90b5a07d4387868919ea2f14310c3e52d0d166e558870f155d16662cf9375040e16ca274c4cb099b1f043df972c88af175c2ec845711fd132e08880691bca16b42d584cb099a1f043ef87e31a8635bc6b58d2709921a2455f8235242e16cc2b991c90b3e54dc70644cda3ea04446f287b30b5a07e40fa87ad0b5616c495592cf0b72161c2cf8231099a34d42748cf11a8a2aac5df8d13167613241f2812b1a8257ec329867d2795133608885b10b3e4aac26585ab099a355c5598d1b0992355435c86530dd113362dc8231041204442d892cf23ea022c0348de5099a166c48a84bd0d7a1ae434e86210aff15fc2cc8df48c4307e40fa85ab19ca2ecc59783e526224ccc3d5459ba54a2a5c69b845b097513362dc820902224aac265808b00d237942d58d6f158234a42648d6d0d72194c25e8a970d05132e08880691bca16b42d5859b09961c3c26685b90412351429a84bc899b3794265870f0b36044403485ad0b561f8c6a28d29099a485c29aca971229132e08885ad0b56132c69a859f0b6216cc3f182351a822aac2648d128997166c08880690b56132c2cf85350b6255a42d993570fc60814104823508ee47248e684bf0c42288496b46218b5618842648a3b25ad18862d58ac1157a29b434485971c21132e088859b23ea022c0348de50f6607e40fa87ad0b5633e468d86210fc635546ac84c90d122acc06c8235242e12fc2d984770ae647242c385a11c262f2422d83e51bfa360cafd84cb2af918862d591f519f207e40fa87ad0b624aac96785b90b0e2acc5e482311ab202ac5a283e50716586a2cdc74b022237942d587c10b624aac2cf859b09d21ae431084cd8e961c3c26684c91ad934de28b8db2957713ec4964a9789f610f4024850f1b3615cc28b85011b5d24b6024843c89df06ac014447b89de13b42b985e308f600a4024850f1b352456289850f0a0237e42b98df6920b0eac0c544e589c613949cb854d0f8a1d0c10686a70bc611ec2c248ffaac212e425f8477042249842f148f3a79e153a476c17f1ae5239e10784b70b091a462a6854b04221f2425f41118b5216ac0888d6911ce359c3ef869091cf16ac2d481111ad2379438788d39aa61c1e2d585a91ad21a448fa8d03271e5d2c3834563ae021cecb1e4111a3ea158c6f287b30b5a16a40fa87ad11a6153c917854b040e16ccb8085b90b0e1f8c08885a511ce33cc5e08b3d1a92352c6a38d1507160f9434488e9a606102a473c8d30ac658ca088c44d0221234e2b187bf0b72081c2a682310b62161c96792ab0e7647d422685ad0b5207e40fa87ad19e62f045568d15167a35246a5838b07ca212e9ed87fba666102a3bfd71d0bc5158e2d485ab0ac635a48fa85ab0b52158c681808b1bca1ee40fa86910fbe1f8c6b38d650e1e354c9c78bd307ca1dfc3ca96868eff16ac2b185a91bca1a443ef8d670e1e354c8fa8d030e0f16ac2d4938f17a60f943f18d650f6607d46918689260d1a468fa85ab0b52340c2d892ab259e161c55d8bd307ca1a4441b88ad26211a462d485ab03f24f6c6914563a3ea37942d685a903f207d4348844d0a8e33cc2b18d370222352cb8087df2e064f0411585b1167a0de45e0858702560f94b9a45639bca1a4422685ad0b52352c2d68de50d2211342d48d150b5a3794348844d0b524e3c5e091f519e60f942b18235155a07e43d680ab0b2e52f22b1c5ad089a16a49c78bc123ea33cc3d981f50b6648e42c38d471a96158c3448da08d231a4438385b30a421172383d38f23ea16b42d481f903ea081c10482350462154403d87bf0f9216c425f85871a9634546798d49167a2f0455683e5071659b49ed46918b5a16a43488207041208c42a8807b0f92) (ReplayFast.packedGroup 6 0x47d404580690e161ecc2d681f903ea1eb42d58cf11a8a2cec1f286211a6a167c2d88a3d0fc60e2c2bf8d408857227c8fa808b00d21ecc2d681f903ea1eb42d5842b0df21bec2748cf1177e1a0c2cf857a89d301a437b859909d11a0e6a28d350e16165431083e516765c0c6a196090d060dfc65c44e980d21bdc37d86f90bb647d4045870b0f6616b40fc81f50f5a158c2a7922f041a081c91c85850b021684899946d09de11ee50f8bae885747d404580690e161ecc2d681f903ea1eb42d5859b046208ac47f842b145628cc4df89ad142a138c3108a28885716ac3d681f503f216b43d98069011623fc215859b040a15f42f189970b3e138c23d84e91a25265e2d587ad03ea07e42d687b300d2022c47f859b0462082c8fa870b0e561f7c2d88573132e287c08886690f9a1cec69a8cf11a8a188459d4a1f99c2346459586211a21265e3ef822b046a082c04585ad0b562efc5348baf0e7613243e686b5178523fe2cd822b046208148fa870b11da167c39585631a6a33c46a28b3b0c422efa476c5810f7a16c22cdc5b32e02167c39544ef91da166c6fe41af835e13ba476c4a30936363a3d5c7ab11fd234e0b587b7844a061a3d5c7ab094623b23d5c17f1b051c1e19783cc88f715f4214858288df4d543d0408b8e0e022c3f387e30fbe11bc03485ab0f5611ec4698d2519ca34a44cb859f0f6d265e034870b0f6607d43d685ab2ea655a45978bb312d30e2c1f2857f8afe546ca6548d38e0e022c3f187bd00d2234c2cf93570b6611dc10296650b02149c27448d381161f7c46947b78f6e1caa473c5fd08c911ee3d5870701161f8c3ef846f0f8201a42d58d6b1ade349c2648689157e08d490b85b30ae6167ca34847b1aad1f0e1f286828e0f022c3e184cd0e0d1f0e3e1874b11a711bc034872b00d21ede2fe860908c915fe034870b0f6e07d43d686cf0afd1f0e04587ab0b5216ac3ef8d668f57133404545df846a16ca2a9c55307160dfc586455396460e14656446f81161f9c3ef846f00d21bf43df870b0f6616a40fa87ad0b56154c6b48d031ace177cba985870f561a0c1bc837f25de330a3d5c5a90b560f4c1f283d917a6456c66f46838f424c04a6545df8b5616a46b38b4d0b5616a42ad88d288df022c3de80690df611bc2bdc581040a16ca237c0690e42154c04580690b0e1bec2e885db0f8207e43d685ab0fc61f9c2d0869d0af612e425f80d90bbe1a0c6828d2517aa11bc55e468380d21c2c3d981f50f5a16ac3418bb319ca0f94206930124611a0e03485ab09921a2423d8ab28bbf2b046b684c91a5115ee2ed85d1011601a43f1869d0fbe16bc2d087e70aa61bec2f085df0bae1f0c3e087bd0b56239c25e857b08f20854341960902ca05140c5833b066e0e9c8ea95cb08ca1eac50f86cf12d2265c6ac4a1f8b5611ec72c8c2492d301a42d586cf0d12265c68d47ab9a0a2f546b68c2d07ca395a341c5db0ba21a742d080690df61c2c3d981f903ea1eb42d589690d0611ec3d5855b169d1eae2ed85d10d3a01a437d870b0d9e265c2ad85ab16a62b4c3d58b2e932f1bec94f845b1b66140c705447b88f6383494f85031b6925a62d58d591aae355467c8d1b17922d1434483e5071637c419b8dec8aa7022c03486fb0f821efc2268553097d18762be85e308ee160a276c2092ac907f69ee803b02164882045c5b1011607f42cf870683fb022c0fe85ab1a3613b46aa84c925562aca276c0690d7216ac0fe808b146a13b4a17974089db1ae430e872b2472194c10491c108c612f4227842888af156c5a941fd80d213ec276874b03fa1cac37b86f908ae2456a1887cc88af13b404585ab0d7216e4955823112ae156c5a784c914ad07f604580690b5216ac2e786090c0617f48e08457271635a46b28d230d1207f46fe91cf0b35115e03486030bfa470404585ab08ae2f645ea89150d12378222bd2b1132e25a403486030bfa470430484ed011616ac50f8d291ada07f422b847a943f01a430186090e1616ac8fa895703fa15cc2ad87ab8f6607e40fa87ad0b562c845a783e50d121eacafe499789da022c4cb85b893830e4c90a49978b5216ac118855b169925a603486030c1213b404585ab0b6e13a411889578ab62cba48ac5ab176523fe0348db50946126c6c2940b1b51212e0d8878707991ee64b488b508191eae70685091bf913b604580690e161ecc0fc81f50f5a16ac95885b923ea16c496792ab0412082c34185872562022c034870b0f6607e43d685ab0f7213b45978ad31642295c1f2934d27b513b604580690f6607e40fa87ad0b5613b44e08bb314da13245ea86b923de194c38f87aa8f7301a42d58d29147e2b042648d6d0d7247bc32997410f5712f422784290dc113b638584ed07ca0f9c632468396a2341c5eb8d6f0c430f94276461d8c0617f4370408b82b2022a2cdc49d1b3915fe207853592ae1d5a274c4e91bf2126c70844ed8b2a4d343d544e98932127c6fe44cb8bfa1caa214c4290c061872045c08b089a12fa23dcdfd09fe143470685731c21115e24d86cf1bf507f603486030c1204465108e07090a37f2045d5d50f92468a034cde500d20444265808b0b7208240fe84570a6a4b1222bc1fd011616e41058209040e04442d8859f2556132c03484e908f6287c50e845689d3265c4ca845788ae13a43e4956109da))))) (q (q (q (ReplayFast.packedGroup 6 0x352601e84329a8f0fc49214d458de20c3a6a1d56f018934fe301955a963f47d458f4d3b8f7e1f243744d378a06502269ac3b729620af2693d52b059202541804d238bf2517268ad5bd225a49548cc92789a17487409846278d72189a683c7df1a0b1cec3b64d03a14a144c83e4cf981ae0c0267ac7dd0ca64a72678d239041212f43368b0299bf13249f24cd7a51e04c2661c3d3229e49024b0c9611f7a0b747834cbb8e8e57aa5a2c5732cdd020e041923a91e342dc78482db2045232e19d832f2331231e02a88c68f871f0c93c4013802612a425190c4918f0a3ca1047118a4632ea305c60b018d15e633a857909051a46a71925508fd1726141924900b60bfa009c6910026128c24b84ab21aa3e0c86792a50a5e4a7ca0f85e50ba2436486b94c521a600462a08617083e1d3c28086ef0b920044006844b11961fac463891f1246172ca9887108d23128c2558497002623c42f390d51f06433c952929f0a5e174430690d91d063f0c14c874f2932214c427891f124a190c34491650a02531486940138946004c34888f1a1ae116c86646918bce12ac251869111e213ec01a90d50a5a43645a28e8291e3434c29090d480271a4427d84a319e2148400945c98dde185c2f785410e9e137c47888ef124a2514a734013a1a63a0c0bf810d084600d402b8541198617242e2844b119e20bc4038013025e028c0394cc382fe043401a80570a82137c66f88f6968b1d3c0bf8b508d23125c255925b19861a4400c8105004610f42e78609168a05fc66b916121a255cc8704cd79f8a55cc7e04b458d22006492d8cc3087a17fc2518fc321a6435c0bf850319ad1a465a28cc324b6128c3488fc321a605fc08694d099bf20bc403812f015601ca348ccf10d22128c24b8cde99e3128c25590d4968b1a4425184970956140c5a290d519bf32e48674b458946434a4aad47110a91a4625184970956176c2e8843d002e1a4428190d5219e55cc86946918ba210f400b85db1986496c09384a3092e12ac0bf8cdf1f8617cc17090d521ae433c22d9573090243348698691021a25542a08b4529d643640c583372175337e661817f24b6128c7e18cd78bce00d417091a705322154a85882d100a02ac03b800d025d330e2518e8299771bec65cc57309ed32b60da80f0873708c40b4839b0319314639e92d8875b0eb41174c4b86fa5b6260ac19507be071a5ecc58f2ba12f560f4940b03c92f4e2b9852a97874ffc43294f8977f131cb724b538a7a55cc29c4b518dde0434a004b4f8a5a2d36304843c967b17dca794b238d1a5a32590c22703d107ce6578b5481f3198c244869881e703cc0f980f88f3b0fe40ad88228e1b14442878f7c8d0b1c34342879c961b1f540cb858f29792b4e067925f2ab90c563a0831506ed2b06247918a957f486c22f4ab38fca1052558c7812c4d2ab6057868f05d12a7602a85eb28f12a5e10681e494db0b1c04a965894d30a241458e6894af5b8c7f74a3f8e7a1db251ed6cf1f09284e51e8f4d1e72126c7a24a0f9426283c0144a3d947a12742549144947b44ec2519134947717742e986a4946b28d478a8f19090a3c5a51aca3521da122c8754a35893a43da518cee105a23bc2515ca2b18f20f646284a2b87c60f5466b45af8b5e312a514c247225e2782510d4770a9e085408c93be943f17c42f585f5229526b62fd869d91ce1a724cbc3892b9925a65aa83871a15115e4b4855508ad25a66ac85591695255e346868f1ac123fe9cd8c8f0d1e35c2479c8ed11e6349c2ab8b3491e715544ab48ed965a346c2ac8d1e91cf17542e7865a91a7317c63b838b15e51f0e8bc912c8f674da4ade95da8f5b100c3f186bb0f991eae39e83728e470c4c1b7471d8f8e0f32341c263195102d601a81bb016918f62f991a92931188630c863c8b5f1014ad7459b86f6098c7f745998cca1a622bfd6fb1d8a06fc77b457d808e47c22bdd4f70265154e2a093f489df17dcaa18e9689d30104a41447b8dde1382237c79f0f621b4a215c1a7045616840f444258e76152a0fcc7230e3a178a088cbf70dd1022e119810080d301a4088842b011618242d985b1040a1f7c47681f58df6149c395408b8856227c03481110c1247d404587b30b5a07e40fa87ad0b56167c2128cf1177e13a434182310b35109603481110c1210ac2cf843d002e022c21285b90b361efc3de85db0df612044794425822201a4304842b0b3e10f400d80172816161c94f889f084a47d4045870b0f6616b40fc81f50f5a0814103820b046a08c42d7926308de13bc3d5847a89df15f4a7485850df651a42f1873b0cd21f32237cad114a62c745a18b2b07ca02ac237442b822201a42bd852d0f5a07d40fc85a90b5a1ecc04585ab1a7e4a7c68a940b23ea33cc3858d4b0b4e15fc469970124722cf4a3687aa822347d404580690e161ecc2d685a903f207d43d685ab085634fc679857b1a9615fc2dc970124721efc6a48553011601a42d685a91a2a51b427781108aa7161c8fa8cf30e164e3c2919179178248bc2a987c289df022c23e91e50cda13ba2bfc22b178208d4556858707ca11bc0558d148af716b404585a923ea33cc034870b0f6607d43d697532ad216c459e8bc10fbe1f8c6a48d4712d2352a215c06911ce227c04580690b5a16ac21585d70b36081c118857b24c62efa2bdd26309d3) (ReplayFast.packedGroup 6 0x163c58682db2609462e3e386e89f1317447c44f1787ce3c5a8bfc223081d43663ea90d8a19b0f94866493f8b1624fa6c3c7d51b0d2c361f28b0c9453090c5144d998732366259ec0371679453e3f291b2a1df088cb48472382da1c8a6ebc0691bad37260348dc89b2b01a46ca50d1ad060bac4ec927692370fe448d4feb87be59fa7c4c5d72ca93c5e05795f282af09040ab4dcf853258b2436c23f10d9314692a91ec93db29a47cd8fab051e39224f5c3370321273eb5d8fb492b30fc44ef488d8a2a335a204c249048a056c0ae89c91976273a177cee705a23b62176c06f01e10646868819084db1f54b879311130d06469098249048e0bbc4f781911e2e0f941e481a5136506464f689ef05de06442f085d30bba176413683a7134509b61ca89db08120bb41d489eb06f21f544bd828713b2090c11c82450442256445788b112a624d444682ad04da18c47c486570de217dc4f482530d625a24426867f109127b60c8824504860aaa204c2431f590bbe90989de85db09248204191a426277c4ec89c70322484c2f082490486174c2ee82450bb2091c4f789dd1e2e1f547f88dcf1f5a404413182ef0512276c2048cbb116622ac4f282ed07ee088439889a318a227b278bd0ef13bd0bb64ec83fb049209141238ff12022410413182ef05da0ee44ed83f704061cb4b2849138b561cc448b4887898a289a0c8d2130492091c77083cb0792453c3b88191040a069478b8a1913ae280452189c506f6087444389130ae23e762c68a269227243445a969124722912443cf1713ae453c50083b513b2098c9098a190492090c12282470b363fc47cd8fe51fda48a43338089299221a44328f55110e213419e89131ffd3c5e12482470792069478b89b2922746144894f17a4263c5c1f289de9e2f27647ce8f1704c6271a7ced14f13b53c5e12282431f3a09241238feb079206941e587711dc20ed49098f16a2c308749834f1793be271c4f389b306f6163c10e8b0d1e2e4c1401b85f7240a48ea8a7c249048a091c1e583c90f8a579a20bc207082d452e4dc80a91319382eba78a3b1c1545161458e6a8db318e436c4dad84860094123801b1b59450634f912ea26b0924122815506b6276c898c39506dd44363ea973ca1fb033c93a50ef87b22772705c243048e382a70cc3890c723862875c0a907ce2c325dfc223177d43661ec970e93f3130c264899293ef0e1cb9449d993b227d63828245048e45d44f9c20927ad27662e985dd13b243644f990ef13ee1a8434690eb2d2a078c4fc90af0b224e3c4fa50f78bba174c3508243048e5d3c89750efa1b243acb4a81e3261543ae51d89d90486091c89750e182fe4fda86cc9d921a3090c1238a3b2299433e32991c0a19b163c6ec5009843e01bc0c24fd58b0e4d6274dd0091faa0a2c74d500b947644ba770c1b11dc11e9e11585a503cd1e963d387a90f4936963e287bf07d636941e64d6d9ada56727e2d68301fa02ec996477d833e1df41df82e7114321cc4504fc38de2541438b4fc1807a17d490f4f91879a0f2433b953a9f1b0e846a34f858d5e38627a6c1df01264baa7a2c52d24f93cfe3868f769e7324f401d97089e3300f4086951508693c5e3ea950d08113bc6b668e8d0dea3ada2bfc57f24e53b8612482470f0e0f4272cc21d0436263a70cc7db2571384e26484c314a538463ee942a9c1f19641584e0d81520adc7734a6994d2295a705ce1929f5225644a884e9c131f7cb094e0787ea065ca5f4e05806636ca2e5c7750ee6172a701d0af15824252700d1411e7e44c424b8f389bff1fb403b4dfd87160884b4844418882136c9014dfba01e3eac16a90628967403c7d582d31de911a647188a9098611a425992c89bf30fbc9b14df78716574a6fac7e30dcd37ce1ef92689be355444a24def8a9a1efcb3b4bbf8d5e2efa157c655055d37b67d593e120ad35ae6b5851309fe43f26dec6f51b7937ae2b29513086137866f0854c9bd30ec40c54de7a24a13fc8864a97952e49726f2d4232e1d24fe234893e9bc3081c3df85b89bbb0a2c7334ddb843a065c0e24dd98eee1f543d04dd38e7a4f026e3c2951a4537169be93ba9b8702a4a5e4dc182d249726dfc5f92bad36f60878867876e0c3c43392289b7706941e44db98bf24f8a3f0c7e1082936d615282829b67569403b4db18c3659e2079c0ad01e536be33e900a83ff0f740ff4dad817a44ba6d5c21f00de03da6d4c7d7019e131c35786392459369e34583e717b1369610284169b430e9490a4d9f86220d226cec20d040e07a26cdc16b0a99130607184c09b330c443d546458b9a175c32292709123194c448422984520fc40f44d97a25a4d926c9c3992bd936460b595549b1f1c943b54d8d86220dda6c3c3d927bd36163ef876c8f1315d43c44d838cd219ac3e64d81874608ba54dc6fb069d29fe2fc933094e31d1cb0b4a6394c629fc54d83e114e135fe9af92789afb0c441f94ba98ab2323a5cdcb9b175135ee0ef95689aef4d94b2f869b05f935d63ef92ce9ae735cc7c685131f2135ce28a8517221935b69b2869a89cf139c29c4d6ba1de140487a4d6985960b1c33b83cc8c5718ac39d84588867127401c84329acf002c15d4d65868a1daa6acc7dd2c8e1ba26abc5730a71349e3378d2688a717d4a324427884e114cb024d53862646626a5d55b068d)) (q (ReplayFast.packedGroup 6 0x10244f7819d06ae06540cf89c5148655c487b89ee86af276415b80cd048e0eec6e489d907f60924122820302aa0d5c8988a0086af0914123835902b60d5c1ad89af074e3fa21ddc9d9056e06441e9887d11460bc43d892fc86b306441e989d907f60924122824707763f9c451820302b60d644d783a7204912564ac8190881306742048495133627640c885d30bba091c4c5869f0d1636b481083ef056e263224ac7e501a11026204819c881b4c349a98c14881303443fb84090fca103426484948fcb28ec3f192fa881328ec06884090fca2c0a204c19113b2103498a84c907e210223fbca3b2e9e28a224ac9d90d6206441e990f713be12544f04409832210241f589d9136625744dc4409a1ee277c4f088df13650676204819d13ad10264e389d9032209241218245048e05e44c089c9081226c41f7814113960adc7ab8fa11fca403408583552e16403c2fb8337204510264c089c913ae271c4c4819113b209240128245048e006c0d980a9017a26141f583a313960adc7748ee306aa3baa0cec989133e087c20489c713b203344bc819107a60fec1218239048e26444d883f107de27344e58dd7221a0adc45988ad1cba40647d0820310e203bc033806b033a066417387f710aa5aba4c8c989043e10244e389d9019a0fec0c88025003606cc05480bd1b2a26141f595f9139526160d98191139a0fcc5868ee113a125d6255908492131f4c3448cde91bf1f6c0c883d313b2132405592ec91bb1a7c6d64887934201bc4e3440da1ee27a2205c6892db107be2c7922e82f71f7c9ea40d182f623740f780d1145e1314512417b82f603440f7819108160fbc44389d901a2103450a8a0713c64364455889b25ba55c4516440d81a207bc0138021004a006c2628a0f140a278411187d50819102e06881ef081626fc26289bc881703440f7840b110f221c519440b82f603440f78191004e0084012801b0816131450783f31dc2288c87589e0881703440c883f31dc2278c4df8a33142a43ac516417b81a20644012801b07e20fac05e817b032200941f8801b017a03440f784c5038728ec514417b91be281a068c19113b2264c4ce80d102f6261c1f5898b13862632068c0d102f723749a2899a81a3261c72c898f12ea261c4ce87d513b2264c06888dd133607bc034819107a60fec01285dd09022644b01898513f226542cf8999127e065c484890d11c220fc45a8823038605ec20549f9acce26442c38987133a174c00d84fb025610f42d38eed1dc219f47f5898c92eb2374bae899a881b06441e989d9056e477c20648dd83de27e44c884c714351256344971083df23740f78975092a1b2487b48dd83de23740c883f10d92090c2e980250bba091c00d80bd228226ca4bac1ef0d9243dc4c548dd83de23744ba898d131627644ae899c92eb23740f7821b12ea02a493a497583de27644f7931513c123764ba89ef12ea267410d89d91dc202a4987881511ba28cc5219323144d25d677081ef12ea27640f786b1019a4c549ae89e092eb1f4c0c883d313b226644c587770b1e1a2c907897493cf277477089e693870adcb4d930c91bf276412389bf1c1a278a0f7d00b03de29144cd89c3043627640c883d311be29047708a090ef206544f480a925fa57c498748df9336270c4ec80cd03220f4c0cb87770b1e237c50b87d524d227a246fc19107a627641f589e9141202a497e8147114507be1218245226a07bc12f898883df402c0f7913503220fcc77088dea26b402c93b95ef004a006c05e819107e63b844ec80cd0492090c12282471bae3fe480c90491f6a3bfc16989e7136627bc4ef91350436381a93bc025003602f41218245048e40647da8eff04be0b4c4e348df93b226444c38993133a266446f893ea017090c123974f201649dc4c5849593c2278c4ef89ef13b206441e987d525da5c3c45988ad11c62484991932113ce125c24a8ee11b0e277293bc3f1032149d64ec930f25ea2074505894112e90176030805ca4e7163c9bf52718156051a934c0a925d1497e04e867905952a5e1128a96a4a70384014523b872e4aea918c7d50d1e0f8caf0522f832e488c48395d28f0744cc2e792a323ca1e0c04980452aee03048f185a3164214a4ab5522d8c0a52ba000c001001a04ca422c03f052a510c6df4449908a1122032c5d90c4a188c032802888d3162c3578468a4531f4c3449370a44f149492952218b3e16dc1039374a43f1bec29392508c87189412285fd0ebe3f6cba086770bc5190632185bb0c814816017943a8c8b5a0c3225203ad064d9a0fcd68303f11dfeb41877e8c3b5a0c30e44e5ad061392100d683040106beb4181ae82235a0c08851efad064cb239cd6830e7147b6b419738a3c35a0c97951c9ad0659ca666d6831999471eb419560a3835a0cab351b3ad064efa8d4d683275904eeb41813aa3475a0c8e346c3ad061b0a8b4d68322d12fdeb418bf69d2b5a0c74a516fad0647828b6d68322dd0596b418164a19f5a0c8b646a7ad061a9a014d6830051178eb4185e29b230f94ae993010f492c1e26692b093ff1c0c2ba84f893fb1cec6c883430ed1268e3ee90ce8bc317842e985dd0bb2276c4c089a2936f1bcc0ab4981849209141cb8b0692ff06441e989d9056e27ec50083ef1dc20fac4db89ff234627f24bbc97712fe2c344c051a3843a) (ReplayFast.packedGroup 6 0xbca014de59d92387a4e1c9c31bc9382e7cb8f989bd33b3476a848f1d9d37961c28ca89bbb078c3754dc999fa2d1c1be8cbc8e831d143a085e283f307e40594dbf8cea1f326dac5cf2ab136be3ad87610f99349e69382fc9b5b1d143a08da58cde178a6cac02302ed359637f85e299bf173c8f3469f87ce2ca2072cd830d3d025604a80e499af08940f24ccdaa2e04d265bc0330bd6463a20ac413082a082498c4caf827a46ca60acd830d492c3e1548464959703f4aca4a7d81223e4416349bd892626f2538c7491b0529a67658f211e5e3c2cac1851f24ca55d252bc60727a1291e6b28de8948b555c92d4a43a8661182520c25d130e178c3e287c90cf528ee02193a89467076c0e98214945b28b41f183e117a128be02280c12b360312516cd0107ce2e92514c803105604c2513c2a724cd28660488a1925d528960bf88b723e601e2511d58907c20f8c5b74a1b8a12348a50cc09122d6075402f91a2942f01140604a15ae82178a507c2ad1835282e1568a09940a118a503c361286528161ca94329407015430c949094031214a2c49fb8fba509437449f9acba03024f7c11700511e6e3ca879b20ed27ae1ff83172cba00a24f4ca8114fa0dfc54449e7ad42428a4f2cfb51dfe0b7483649e38f7e1f2437349c9830227224f0c10d28261504aa8882493bf506c12841f3995e2c3c0f949dda02a423a4edcfb9203a0b5485749d78bee55ea4e8d10120c5072e33181ca939b3bfc7da82d32031272e0a4834a93930d54593457b806a15eca6e49c7835a06a401449c58b6616c410393d893870df41c58cb6937f3be483e848b20f526f612e86a493773cec4dcd6a921321214842416d82da04924d8c5a3219d26be200816904292696a84966e934304e40a290d084db0c441f5826c933f16544c04189846205ac0c4499d87d636024cdc2991a45266602b829b02fa00bc03b49958bf24a024c9c51f1a4526462fa9292931f147c488921d2ae9263639386558caa262e1d4876a93133efc85a82991cf5261e1ca8ccc930b17cc1294983a76a5b024c0c7d12c011fee10e83d70ff649aa002c00f000a02c246cc5e911b21c5a4bfc109036a04d24bec75323a125ee2e3871892f32c7c5a583d9162d25de22e86230cb525ae0bf845292b3174432d48df80624c7246ec03105164f1a46cd189128d222e9338376882f54e420b488780624ecc8f987f690fb0b8425493e0908f13fc53f47f78062015414580768fcb0a9ca6b4769905e2362277c031052a13ba392c2d50b311c1e3128db48d4300f4a9045e1830232c22eec62308b1166e2a08417288e4fba24ac03d19ad105e2a091bc881317dcb6343f185be094c4298851123e24bc38c85c7240d0eee8c6803d299d0ee66df85f925ee56a21adc0cf0d5e1a2c8fc435980765b421abc80524090c1e30286a085731f243e086c10d7a09343b442afaa0e2b2c1ec8acc84db0e4c6d2965706e61ef420b424f86821c1a126c7250e3e178a11cca71038756f49b4419d8de217bc3cb86650e32251443281031a69055e154921a81a3248ca6a406982fa2d42012c5292a51006e034819d06b206441218025048a091c00d80d102ae0d5c0e183eb07e226944dc80bd22960e8c9948ee5051212ca0e1c0d106b208e405080ad038508e606882af13b20ae40ab806904da093411c824e855f06741248243048a09967f68ddd1f51093e0ab80d100d206744ec81910486009412282470036093c05e81dd07de3d544d28263130225fa127ced91dca3b141448335096509360ab80d100d206740c88243004a0914123801b049a0fbc05e8ed91dca3c241448337096509364ec8245140626944c089fb0b36098c4f58ffe8473042c0ce89d90322090c0128239048a006c378830f1112222c416824f017a078c0d9812d0262093428e8fb8849f3b64772824f04ca211a136c19112fa260c77083ef12ed055e068819d06b201bc70540d180d227641ac80cd01a212bc0c883d30492091c4bd89ef13ba279c1f783eb0b5226cc15789df161a163c0cb87d504da381c05580a3014e379445988ad115224849659223219a25ac28586ef201a055c9004069833a27641ac82870322090c0128245048e006c1da806903660fcc05e8e0d060e01bc44385e10746098c5348f9a860f27640ce8245060e098c7294307848e27640ce835900d2009400d81b3017a38340c883b507e6090c12289db07265af2034c19d13b20d64123830700d20d6c15b8e5c86b712544d94069833a0d64034830793b2090c123806f060e098c14592970bc10c1e0c889d90492090c12282471fca3fb47cd8a57056e27ac19a83070bc101a61228e53048639240ce89d906b2088c0c883d30492091c14484071166397473382b7077201a2183cfff1eaa0c1c79c435986ae26740c883d313b2090c01282470036262c15b898d1dc20fbc1f58999130e02f44c787770b1e36bc8b04357833a090c12282471fca3e841458e5c80d32764066881d07f609241228263051617844ed80f7197601a49b589e4833b10240ce899c855f088c10d89ba833b10240c8819d0446086c50c83f11389067620489ef033a06442e985dd06ae282c77083ef07d6237452189c5032e27bc0548a1903220f4c15788b3107a0d62157c19107a6090c122970f080e1f641bc82af148d0d667ce81c686af))) (q (q (ReplayFast.packedGroup 6 0x3eb4a2c9066a6fb0e2c61c5371931e3ea29b5cd1f182e18e468e486ba0ba415c7f79059201e21ac82d46698cd25a4a550ca51154a1564550535b8a7a14e42cf84f898a356f43178c50a4d30c441e55231840e079250cd4291431237e14c88de8a170f8493440698a1601a2914c58b24613c662848f1893fb0eac4fe45a9843a16a2625c22118953f9e17a8fe6931f00f44c7497f806a25fa392c5f30e49480e2c592289f83147c7e047058e0a480a678c6b519e12ab61f38aac9f13147cb8d4ead8bb63e2274ac9f51d291e063c08eac9c0f15cc29085cf0906008c2e884f68b5716ac9ad45a98b52381a94ac66d16a52d462858b5098971ac462540118bd20042043c23f010d48be3eb92949b870f846e1408385b6020a342c7d70d0933c63f18cf08c7b0b8431e46698cd25bf28d4d62f235128d68c095bc85a73d3c7ab82d31d891a0e64b8683181526fe6758ced0e1e338a248d22f137e424c2488efe8ccf28d482c905d20b63fbc333900ea6cf4c6463453639f5e42141708ef8a6bb3d3c7bd82e11d894b5e96b96e688330ecc1038418a6af278c43b87aca6533ec47d98f9b1f6a199c7d051bf8dfa4ca21bdd1bf06f54d561cc87aaa6a7129484f52b5a6a63c1c95a8efea6a74d4c83e84a921454d4e251849d21093c5678a905ca69b00741404c0d985230341c58ae0a3c358bc8f04f15a0c6126c82b4c099e3630242508f148dff1bfc2a74bfb97f62b821bdcb1b06f62c22609c38706f62c2a5b0d05d20ae127477a4b5f96c22d7a604cf1b21e1300e6098b28980330045754b6198060f941eb8c0896bf2dbc5af8b60a6630c5c1e44ead86320f2a474c7d511d1389699981c893ff1a9c2a747dd8fba38942478e2c8fbb12a42488eac8dc727fc29e40b381661b8a088d53d02211d0e3a187cc8c8b1f74322532da8624d048aa5303a6062bc28a2cfad228a3fc2994c6fb02494a4e13f929304f94c9604d847ea64719342f14c5d98ba31aa990c0b9017600a2980d30115e14ace3ee86531a761ba432987dd26424acc0c84aed870e0dec5764d598ca63562990c7dd0ca602cc374531d843a103a98ccb8507ca324a987c3d7294d4c0e57d83d915dd4c0657d83e515914bf635486e89e4b447c79284a9220919ee3e2867aa5f70114b0652f78936128c79040b38d6a1adc05952d7a5ae31a41c38af8a5af0e241c68af0a3df47bc96b52f597c62b5c1be8be0a4af09fca1892568387070c65d52f395e631c42ac8c76a5df181cb1d52ed8bd2280a975cccb07b62e92974d01120ce41b47f8906910d641aa7e2c1911f8a07a296ec3d507c22e5a3adc75b25b932ce1a793910639304e609838119654b766c1824c97f730341be8bfaa5b30fcc188960e9307260c9d750f9ae821caa78dd6c321f2127478d4c19983a2b7c2ac8c1885133ed47fc828920b9063e0c78e6c82db0c4c0b652d58bf653b2959c767066e5092038c03100e12d765b68b5d06fe2d82874d2b31cc540a68148fc705aa43a295cc5ed2d6d3636121824c8243050c090853887a30fcc18883d094db36345365039a5aa3e6a219c433093a5d127d3c5ed1f4d133e24484ce9f4f00c495c4a038526280a518d03914620b5c16e8fa6a5af271c1f952c5ab020b2295dc5cd0bae1caa95cc299231d452e8a591c880d300bc03452b385a23a62818c5131a4513462fc828b2b6d133e25884cf09a25152435c4850ccf199c435502b87e60c7c866486b811212c4435952e973f40ac16890e8972b33445cf8b9507ba2eb2777d03105c60b64777500380ae015480150319e4a0b6c818529d80aa01ca11cc4010e8e08e433b87cc9bbf41547d582df20c536de1e682c89b17362c6ef82e11b6d4a5e3a3817506ea0c8465d52938b9a51ca164c2c9058e173c00b80c6a51f403c83182d920a9490677a906305c64152661ccc32d4a4902943d6a721094a067d69073053239aa4ffc9ff0a712e7e1ea83e3173d49de1578ad4a4eb28ac66383dd19d933461f083e707b633421acc61906b10bbe9c282ef05ba0b5c7d0526b92c23eb477b82e120e9499633586a4a45f26fc24e84851df9488ea478078a43b17ac2f39084a41f17ccb6b51f99de6004c82849c3a8a2270cb478b1a9387270ca264ec98302060c71a4de59d9237928f9c5fb0d49477e1088697060147161998ed48777147c1dd5135a26a0aaa785cf0b07e5462e04c82cca2c358e40c3514b8082062a8a0d1b325153f8e2fa85f92d5a3f8a770c3d10f023b8289ac6252e993b5619f818a826f05f409b4e8f9daa3a3a898d431024143de3a389869dd7188c93043ff87fe1f348e28eea8cf719ec10050eb827e00a286cc78107a1433e3e2867b0e8143363c395bea04b59740624d95803a365280ec6ff24a140563de918a9e6b3cd4230500ba2aa09f2504c2ad14120aca7f5c2ad05660e545214fe7a85208247f34fe9872a0aca7f3d5ff0baa5d327cec5ed2e150bf620182fd05fe016c79c4f9980b60a0a09dc13b030d3e5e90d8464911b00f44464f3b86ea0c7c1bb40b3849a02ca600c37d18013ce692b82829e5f1f14afb8eec9e170c7c1e84eed8cd63bae3c085e28e874c943a185e29dd31f449394a8f952a2adc1bf8a8e9dc71814a76431b86360f44770c7850bc53b560c181811c853b2676481811c29396602195989c3f1bfc09092509c1b) (ReplayFast.packedGroup 6 0x10ac1a38ec906222bac5728add17f62b6c347877c9447377c72c928e8def1bdc4d686df259d1bde8f4921505de45344ad959900820d441a386f70622470caac87e311cd1f0e9358cc324363e3c9204701818649aa177cddf20aa418c8f482e31de90b2690a82c905de1c044c1860721d63d6a380ca2320e639ac82a86678eaa060c57442ef8186199c2be82ee8ccf0b244d686df018616e410386dd0bf6485470587c306a2486c8f88f3d0696005c00c8a2d0e024a549ad853909223bac6b28c151f1649849bc85470ccd1f0e16489ad0dbe16e410385b10dba17ec90a8e0b21f214b429184fb23e6030c67882ef08ba1f0c197836f1d1d0b2616492c51f2e333a957d2af20ca40fc82b95911cd14b161648f5ba42a52747ad4f8fa9c63cc47c54f5b944641cc7b5938520a90b26164857d199f45349a7926a859348541648a231ed641d482a818125a90b2690a82c90dee28b479e921b06a128b65168e6b20aa41dc3a98cce8def17f4aad872b068e176c4ac86f70df247a43d692c48593485416488e71eb6030c177921b23e214e429e80172ae63cc47c594649eb717f4933865b13da188c90d845c85933d6c1a58351243647a475693cf19860b249ad4f5b8bfa1f8c0c8872117ee1b9a765cf5b1d960b6c7c7514ba29a452c93554b1809247228a5d20d03160594048822d229552be2ee845ca94f091c7e5824ca2d727449b1915f0ea6144c0a48c2882cb091c020809127f605948b5520d84124832181c2c3060552767cb8982a8373924a0c8e6ca4c317ec9308d652835517625f926f81c24b4a7e0cfb51ce60a5482e4dcd8bfe499a52fc0af015a297a559c6c501c60c0a478cec92469232e6918e4889db519466188f11d920c9c3a98fc115d10f1e91b905c859347c400a857d23d2180490d82c924de189493692d32836232c6b292b528ca453c7c542c9a3e2005c2be91e90c02486c99f801b2bb60b246e693d7246a3a3ca32945d0dba1b7c337952b078e1d0a164d5db09da256c16483eb1565519677a923520c65174171832720a93a3e1a0832f1566256c82b903f246a3da45b094648b9318942e44d658d764cfc00d86df1d1e3592a48d3c91f15523e574818328e513b6aed87f909da256a747c6bb0dbe19ac3378d830e8e0bf271cc3e307aa2c626f2c18303023a3c6f282e31c71520e842906705c63be2a3bd0871eda48048215187801a1a827e0d187051e3f02a39ce791c920b8470d5471800201caa36c03300e53e8e16c82df1f45519608586a0a8bb3da482b906508a640faa11d423166551562fe865aa8a31a2c5ac4fcb8ce619dc7ed407ba6d201ea5cfcb9f1f955136ae08ce8a88f083c181544382360c72a1dd5bd08b950ae037821f1b511c6e6bf95bc8e2b1c6c2df8714946b28d493c5429ae4e4654aae52738d161f4c93950eb808e031a0a8c15121d5509e8aa92d2a8471a2c59b407ba25a572c03d54218f6223a2a0dd179225a152c2a6862d2b9549863d9827d2b7a09fc0b99260a5ab2bac3478adea1db035caff4f1bab72564a604cc091e3643b2177d26b25aa0bba665c49d22152e66a0d8b991a020f7c665541b97320f941eb8cdc9553130c2648aa8a8272a4c2638ce09a2f345c6724ed78ab62b8a68bcb1b0ab233aa518ced71461344e68b8d130ab22caa3bfcdbf0efe113c69251078a2614048835409945a321463183e516f9500e6888a9f098e3472a00c5591abd4ff6a719180a7cb02bc1735231841a48c22bbc53d0aee14e2222c19103ba111281cd0391ff9350eb518d42863706a418d4de38d9e42ba0a1d4310285372e3678f7a83b337446d18de3131e372a0e8c1d903a208529f1c6a320c5433e3e490cea52329fc7b6411f807a4a4208dc11b023d4f7e99f86a29c1710044ad8dcc947f1f7c51f47678e7a1d9a6f4cde91c16125c2548f92a7bb180c0724d259b7e11f265cd5730bb632e25a9c5390a7a2d4c2b9951c8aef15dc27c481f903e5c9a4bacb331a4a156469744a7894e3be44ba9080894f4f7425284a71e0d4f7685784a91e054f6e89783c124d54f667d68a7f20cd19d628a84ff1ee919c6338867523f6239a9ebd0570a2a3da26abcd570a7936fe3388dbe89e715cc27953d5807a00e476253d3a0fa3ed485296f91ee54f3e08b9680a7974f4474a4d979b2e3db2622cc4524bd4f269e593cf27923c1a9e7c4a309123bf29e5ceff2126125c85153c9891642629e3c5a514c94efe3d89306a70b1d540c08ae8a6fb415c7d592af283135de6bb82cea0ff212ca714d978a0641fa601cd97270d15e6b2f85790f9930066008c02a2c72bcc8b18be4a5eb495492284c095db2bb497a4997807e4e124b4c96915ce4df46074969932e25a27e0cfed1fe63d547e08ffe988b4e1c34d4aed95da31141c08af09afb0d446be834ca76b13ec92d53b395ee321c2ab8c8086b33ef41ac8ffca75f588c63353ada6ba145c8af42cfa9c6212c16751c78f921f1c38491c6a58b4b14661539b8f7e4aaa4acc5d712b1304e10782fe97f72b6c1ec8aea97f32fec6098cab07022c7a1bdc37b17f13cfe79f9716a55f4abc8324f3f8a26143c8404b9997322f441ec8ba48e1b1c3479f851721611d867fc90892092166c84e475b8ec21d6a9cbd69920c21d3c8324d3f86a234fc1a35391a38e12fa180c6c306014e1601c8ed8a6ff)) (q (ReplayFast.packedGroup 6 0x3124641837f18c51f0e33192c68d3f1a7c3e18acc8d3f0f8434f4a2d8ea217a403449fb95e631bc2ad8c76935b006480e495b994e0adc66e48f9856202f244accbf06fa33fa1c2c385071632aa443cafb189a31aa41ccac906fa2dca3e5caf318be0df462347c387c62b523b6ca5f16c602a453a4737a0ee41d43ca90708e6b441488a848f223d1c6e2548ea28e0339cc7da90a1133641f237fd4591db11a1e04e8d768ccf195c05e4097812e120a327ca8115120e2c52642dba05a0b6c88545b5a4ea565a2a2c3dd07c63322276cb9f1f4640a2259c5f12a7e48221c6c0bd0cae0ac21b8ce3916520f7458942019dd6178c10086fe86b33094570855918510d266068f33163e0e3467f42fdae82132a157c34928d60d420c6c06323c103ee157927716520f5c58c40bd86e219f405e80fb0fbe5ba40c6801b0966486c3028359147e5094919876d0e7219bc276841b13060bf45f18beb14e62f7c358854515da062ca8f85b48a8b088c91b96d889db03ec1ac89fa896711941acc0fb0ca61a8c1b840fb86e203ec05e8359243612cc4c184ec8a674a7c9cb44b386e20d6405e841b25ae26b499f87e32eba4b3ca8f80c320ba23c491b8a4c86b30d64232437189660dc42a2876b0c9e02f41b884b32436260c2a287df1a0a2fa43b58ad711e2155c2998be68a8b0dc4259921b130602f45f693970a8a193e94f818a8a8b0dc4259921b130602f4276cbed272e2b5c94f88f089670dc42324433ab422faa1b8c0bd06e2486c21996e90ca65c64b81941f11e22bcc56b8af7149a13247e0443386e247d422d921b017a10cc6e689ed17da2f8c5f58be509664b5c1bf9225241a08c44d78be0896727b48318e6920ba3eac34396b309923312219d1f5017a4cfc3f192392c06278c967820725ae1544831905d01864bcc2518ef486e310ccb81841b08665ba400d86490fbe02f41b88aed22c6100439e93c1049a36fc4dd4433883602f41ac817923b648940c5920d046249ec4d7857d02ce5d1c4f68bed17c62f845f4837f1fde39a482b8fab0aaa221a1acc41b017a4b5c1ac86010bfa02f49be43719cd23c545418be500de2bca1acc0bd08364b5c4bb933f247208ac0618b6120ba48dc54141dd98ea50ac63640bd817a0d64a1281dd2e461a8a1acc0bd03ba194c351418dadd20632177c391112a46aa0eec0bd0fbe4ac40ee80bd0ed61f7c7cb8983284a5c8c20d92330f9628fc3a582ef06e210cc4e8957f2b920d0c600935d0d160d6473c8fbd1e7217b4027946088675ba4a0592bf01850dc60ee846485df260c6ef95c918021a2c73c907503060f8c56e41dd817a5c0c05e874b03ba106c177921b067e47c41a0832700324f0479e92af0e6e1cec39e935b17f10bbe0ee82ef225e27446c580bd0c9e194cb7497012e32279c104837108b64a9462288f1279212ec1ffcb3306eb29442638b2a86e3106c32492b506f61cf4a5393c085df02f4b7480c3016e4afa164c2c9015e02b453542c9976202a454f41dd817a5ba46ba81dd24361c020eec0bd2e02082cb7482ef0c92193c3a581dd198649aca4192b521d64f546f28deb1e7a3f2c6c641dd817a06366ba80c281f7580c35140bd831a0b2405e80fb08ca03fc00d86a30c0a1f8c088418d817a0dd405e85fb059203ec20d89ad0d924cfc3f186dd0c8e48e400d92cf040a0fcc8b483ff03ba256c0c6921b1dc612ca0eecdad07a1063677a905720ba48dc21985f90bea3eac127906481f74f7c05b9569018502f620d82c907a602f40bc91db244a062c9068231024e0cfc0c689af02aa077407d89d1029205041a1915f0ea60dc44c1957f16ba30bc5ff8c2914f61cd428785010152072470d8ed9107200c447c943f0a890dc60c5920d244a08c44d78149028a06340b3974713da45ac2ff843c83bb02f490682c90316077494580c2817b0b2405e8371225e486c19f8341064e13b468a845c86e302f41b886672436260c4e8957f0eaa523a333c46506e302f420d83712436116c4e88c4529210dc605e841b256a3e2c16489d10afa0d04a3240bd817a0dc47cb89832d565afc3338dfa86e302f420d91e91bf6256c1b885ff0e3616cc3e1915286e3106c05e91e91bf6256c1b882c8891b123484c437188361174311871b0b722b6c3df83291a2a0dc238dc235149502f620d8e0b0592091c048871b08ca118c90d8045130628b44ad916d017a08d495591ff0f7e56f453640bd812202f2516c6e520c2418c82e86cf18722b9c9cb855b246a14cc613471b81221c6c0228a2d017b3774ab480bc8e3747a4048841b08ba188c51695470e36256c5258adba3d248e42d9865b03c617f46be4a4b8456030a38dd0571f563c54abc88c3117e201c480871a945b4cfc11a810123fe239caff471ba0ae39a47b4923527ae26543fb855f207e3fbc29f83c10e35288e53d8a770ab6292a3e1c5a50a5e14b46be477d8ab22f2237bc7e325190b2616486f70462064491c8f970d46452a37bc2c9031606442be914b06eb580c4d642c985924f7c16486f7242a4aac23187bf2c7247fc23295bd24360dd44ad8dde8def08d499f88e701fe04048ff89ad23d257fc8a642c9859208aca7882c90dee07ac90a87c28def0b2437b92a10d461f8c8e192a903be34fa37bc2c90dee4854511895b1f163e5c05092151306453415a95990082) (q (ReplayFast.packedGroup 6 0x2f8c9e783632c2a100400d864d17ee11743238657018601349ad934708aa48e401487e3040a082406d877f0472027a0b8c3390a72135429e8587004e47d4372865723e200ac00b832123d2092c32983b306a6117432686310d9213ec1bc801b02e24d1cb3887470386109c94b847f12de09847988adb24721eb453482170ee219dc3718d411d961db416d88b7053a230c45d886310c220bc47288a9116225fc269856f080e02a45d346e398f22de462f81ef18e505c68f88019002e00542ee8b530dc618a42ae918102e2083c6db4e95893242126a0ceef20792d7e97b8b5e99f7126c7164171a19e0ddc10881710aba1772665c0590de21122594cb2909364bdc25180fb1c452ca65af80fb1c5a12745944b5f99963cb207dc0fb16bd2e9672e8e6b1cf606747334b299d4a39fc748819d1cbd2bb67528e9d092e388a54acf3720f929c6538874f14c529c67dd8d232105298e8438d231f7d27e606181db13f1285632c846491d309cc9b246ff8dfe3be2013c0270d45232e67f8d01152a33ec7748ba48c4f0f8c474460387c64c1a013c0270cae1192248c8cb1cd910a62148faf1eda3f7c82144299a463ce47df4027804e11943ae87650ca603962fd943101c9009e35180270dba11921b3c7c919760ddc0b88626804f006c01384650c8e1b7c1b38337064a180ca9e86a5048e3a5439584290926484cb01966b0766030c0e1849086cf180c1b39431142915de73680ef1df110462da937e86d3580c8fa83b28403580c1d94027ac06119436e86df0c8e006c1b4831f004e080465d83b3082248e2013c4650c8e0da45388393063e0cd436f85fb23e654f4a7692650cda4b3c1f9902b07a2030c01384f90aee298a538c6df076647cca9e8a7086d3119436e86df0c8e006c1b482010dbe47cc8fa83b31a8232ea100c5fb2b660d9ca18820086d3119436f864723e654f4337866d14e20ecc2008d411652360c1b4849125422bb41a74491892216d45368aa094e30ff41c98a7086cf50c43378d8306ce17227adc4d718693ce669193711e9d2b3600a801f1a2929265248acc9e6f14547b94f3387520fc26efcd032ded0d666ef8358852f42847da829720b93cbe66781249e2b05fc73541938446064c0784eeda24e1d3c8944a639f2a1244476409585ea025207dc0fb00de298a775c17f0fed352e6a583509dc7113c9c84d4d8a5a51a24f7c805001a01da381cbff1a990fc632c876a86b71e5c1f8431b8fa60d6a180c9f50601009e013831a833b0b640ce40e181c24cf2339c66b0e050c0e3ea973a81b7036c1814645841e3f9a2ecc5d90c890be633982f8849309244f74247848e369251bc01b267e28da4e9c01b267e274a220c423088129061218a408893107c224467b8f9219ea76bc2271f893ab63de8f2e93d709244f549e18a0627822f0c5150bc10fc62f783f086b7131c1ad45ab87f216aa356c5f51f851aae35586ad10913a3e77693889a2b114468a41c1a0da3bfc0e0909e85af41b477f82d72031277e01b89de9c733ed4a2c907c95b72b6c79b4e3181562a12260c4c110964bd2659d39d1965384e153846495674ff455942f985f257fa503ca070559382e8688deb8d860bfa6f3d27f0e2937964c1926713d925de4bb8464979f03bc5314b9197222f3c1bf8ba49bc32aa4a014ddf9bbe30bc2ab8ae89bbf155476b4d4f9bbe13242628d4e9bbf34c42638d189b1b504c6744d09ac962e825d6cd091b1a2eb21bace1306e935360d1809e9a8310041b18d82958744743a7912089d7008c09284eb090518a68c095bd0c512af68528799213d2aae5558559155f2abc26484c51a992abe56184c3155d2aae55584c9098a3502555cabd09862aaa6eecf73214a39cc7da8ff90bee05fc46e4dbf8a06145c8924db382fe386a684c58d0b2e34226d8cdb10a4227126d8cde10a9536b60bf8a289b1b162c5d34d8b8462061a6bbc231279935968c18f048b3741a47f8906f0b3641026a8ce7b2e2a429269fce9522ea083c86c4d1597d212fa4d2c4fb134928067a78f6d14023dc25e4cf4f29763db25cccbc9173133c66b884c71aa1333e291940c997f47dc7364cab9f7e3ffc1458e7a95532aa455a84c51a7128a6514807698a743448ba4c4da20e379a09dc2310275311e191884a8db71b6c2dc44c1a4aa538c2604c45806600f47184c258e9e1c4a225c53f0895307e7d79083053239b24d2c34f134a3e52502ca052b79305628a8a7e8c5312ec25c80e10c5130369f09078980309cc1564bff841e08240f24bfb9f6a428414c8e7297f3434417f4be981ba494a5f3d3eb0e292f8e1918eac97c34f9c2fb825927d610225efc55917711e2610383148e071c0c3c44bdb8bee503c12c4bc981f6156c62d488b9f9e50648824593911616542c98c1e91172dbc2c88b628b1316442c9858917b51d063a0888a8e871efc3a14b9f8c721b525c6c1910f020f2436194469027005440947438f8a1f243a14b6181de44123bec77d179d235e46b8db096bb003c05a49a5934a501a54dd66f153613da594c78524d12c4e63e8c6107b2314a576c0c3029607544fc4ae5a4323a942558e2295c300cc02a8db295bb126c244910295b74b74b4b8ba095af0dfc5c64a75a0c6415c7d5887d1de90eee08583ba94db3bdc83680ef1cd529ae15580bc94bf0fcc19490cc9497) (ReplayFast.packedGroup 6 0x26d45b883fb07fa2ddc3ed89f716b638241bc839d22fe484487e950f2db22dcc459806700d6179c332815b11c6080caae808701a10ff60fc815916f65ba4530873b0fbe0ff49ac87cd16f22e1c34487d3121250a44a0843f08d2152c2ba8b8084171af45c281f913661cec3ef95030ca648e4448975d0dc2158c103820b1b5e19cc9318eac8d7b1af45c187e30dad1af68fa86bd16ed1b5e9558a6103f205645bd91f516ee1f6435e8b831982033c0fc89f716b61b0632b97228d7b07e40ac8b7b0d7a2de20acc44d099a056425f46bd871608845c3840b8d5e130c20541f983f21f0495841f9959207e435e8b7c83f307e45c3424dadb222cc40e88e32b6203d20fccac903f22dec3e092ab14c22de4262824d19a62e0c3eb86a90d121b5c4a0894308d222d45c08dfd0d81334e1268ac903f22dec99f86bb14c22dc46698b7d2eba47d45bc8b870b3e2ddc26287d117020e2cb22917e99a72b2435ec55b049b1f244d98b850d7a1ad435b824d1c2133062628b788d7b2e145c186bd170a1f043e4946717062e143e48ac92dd2361453081f916f6131c0678b8716f2087c1bc86a90fa61a2436b96d912822ddc40e83af1b562d6a360d5c716ed1af6b8186bd16f607e665d81f88d7b2b2432c8b5b2dd2298403786312e6647d45bb41f98d8a2dc435c8b830d7a1b045bf87c113664ac45648cd319822e14b7491f514c22ddc06687db13ee2d6c2ab865903f22df2669c7c10d722e0c66984c916f1334e9558a6099831f049588559159132ee22686db8f821b6a657d4af08c931ae19a926a85730ae425f42bd8cca0af217ecfdb05f9313e87896df1f91311e6e2931097c7415c6dc8faa8f471f543d147138c661c4a3e2c18b046252c22dbc59f09c648842db87c52bd12f76152838c979700dc12a4a1985ea28625d6c03128812eae5d58a5724364cfc0134bab8c0e4f4415182a90cde1fe4ba4820f202a561a576c335188d0d6e1ad8e7695b7413c73382991f51036e10780da94c72eb46844a019ef226e614c8e34934b3b6470d82991e0919de91f941a84eb5134347827488673c6c2194411ada642121adc17f1ef10c5e03a924d29a90b2e16582c70cee568a0b8c6770595027e78484a9210d00ae07f802b013e064411a80412c7204046579024813f0cd4015c0ff267e1a8c04f802b046a4b9c5d392130ca20644154828702e202ec2158ed7264216948f2843d13760d3c18b841082e300ac04f82352c725974812804505521944325934123fe2e9c9098191050e039c1ca89a51562178c98b8679137638e49bf8a011e7a12440b88a63144a0d6c7d749a5869e531c163831d229a26942ed93d327b244cc4dc8ada88531504837402b81fe027c3258651063e0e8415382a9050e4cfc07386a3175621849a08f3d085212446ee81b307e65a545e583b51dc200ac5768f3d13762804512817f28ed2eae3288045087a58e45d54bcb87e65a5406280911dc12eae11a938f20492e9e11a92de974b162c6ae8bca96a73f3480096b71d210b6e16d8d0f07ce2eaa505cc79098631f24bfcb0d19150186030817683e334846378ce31a3a326c0f88cd292af255cae142758d1a343204fc275013e282a13ac09f055a09d4acd80ff13ea531c4bf80451c252ca6290843c961f23fc699868b1a5d2a7609c933f272a04e499f942292ff4c846a1409fa67e1a8c07f80430546090c143833306424d04b1c897f153a027c5879639046a4092587cb212ac614840929320813f13ec9a08a7d01ce027c5944a9da4b62c3a4bfc2a301ae33e4a8087c72b0d03ee2a48460813f03ec4bf809f153a1dfa594d06d1fe239ac83b90731ed6456401792ec95db35b492f479b8f321e6c85b4ad7a15e1e5c8584a69989e31aa51ac02f249d28c620f80572bc9287e2f785e721691ebe70e80131d1508b63d78756827346ec116819101fe287c0208139228108b6116833522c1287e11691608d8f32ec9dc84588c93192436391fa8fbb1f74576497fa03e42d4827908321663de428f819c92df19946b348e5a26a0aca445cd0119820dfc6b14863996a347c1bf8ce290c33f8c7eb4063848a018c01447f585c6392a3d6c3e107aa2b5a3c0c4c31a19070e0e184588eff2e9473c4493943e124c89c85ef226d124e2f385e9227508e624982388ee317bc34c919f23191db67d69067228a348a371cf6b1f5a419c4ca90408c5b00cc9e1946c88ab51b4019947a884f0dbc1b9862d253110062fa87f486cf1f143de93dc85b74c641f183e117b90a762f4953484731e042f14171a10a348c7de40fba10e404c821819d2109036e108812517d1027e7f68ffd1ffe06747f2404dac064e3c04f8335063e0ccc8fa80270dca194c32b83b308ba1934323801b0186013406d81c308aa109c273802907e647bc1618ee081b7027c19a831f23ea009c372864d0c8e006c06d8d5729c648e41f982051dc1036e18f865708ba194c06d409f813e0c8c0b891f5004e1b9432986570766117432683790036030c07d934722f2070c22a842709aa14940a884a7058628c437140fb8186027c191817123ea009c37286570c9a191c32984fb003608e4bae92390b3e0814a718ee114624bcc5188a1316523a7c07d888a8473117406dc3b3004e28d41b38df4813f05c48fa80270dca194c32b83b30c9a191c29c96db069e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f4a8482af1382168462e4bad82fe55025c6c091235927be01d89d727e227bc42a4b7996f212248504b87852a4fc25c2c68f1d2d01c69f8800d00e12e0e08586f12a31219e08586f110cd2e06086944923392de65bc913c96ff140474b4b7d85fa24f25bdc17f1e310bf6429891f10aa00ec3778d3705f92a7654e8139267e4e625bcc489212d2dde89f929896e700cc46340878442021a010c02116e50ec632c83b082cb04e40b24b038fc62c0a360c33b017906a635d86c0812b06a4998405b80b60252337d599267e19ba221c42d137509f614185d7048a17346f5827c8883110c2204a4184b629025bac2871bc92dce00a8d1493eb27d47054a478bd230921d8c3b1148d2dc634f930091af235ca924b5f8dd22d6e01286e68f770fe43e887330f75293e10c821b043a293a337c66f2d264f149e8430181ae0c020ffc7d303fd2c1e018803b1c792b5e14c85ed0c7d2b2656487db0faa34c2564cce90fa633b2530d3650c5e4e1a52bc287243518768e6861c936b0a6c3aa8183249d18f60c1829517590bee2f686cf09460bec31e479b81de3312384c0ef25d91c160f6806a81f708441b98f9881bf030c0e6832d067e037c7c88a7d0672077c1a289b5029e496c9218f3f0e3a33746808c8507aa1c1206fd431067207340ea8141017a097409e814f065a0cfc1a2801b008247b410a80df0f36468c01482a504e62fe47058d950f921f1c384925b01f526d60ef930b0d45256e01286a28f3704f40ea81cd286201048f680df2346314a39bd057022a419238ec7370f362b5a382d01120ce41dc838851912b51236252848c8503173412e828086e30dc498140dfa2aa037c38e870493673fc473580551cd641d483389918be23812488d0c30f2a42fa20ecfb91e060b84857438d8b8a16fc14d948c822b04545ee80bc822b144c05e8e69054a3fbc02a8287022a00ccaba88c3117e201c48f8077071a40fc19688f0871b415437886df0f2e4f8a08ace69006618042fa841d067e3da428f89911172230c45f8103105e247c1c689b3050e0a947f7823d00aa51e407383c700860c9c81f810b122204543f449b38cb60c9c3a593e9207d0e361c6926d064e0d4cac1903e935b55648c581e4931b48ac66b41e9844a48ac0f44749808a571217cc4b905f212ea18ec02b0565046e08d9443063a0dacb2e46df8bea1c6236ec17f16a119b63a9907689ef06bc27b43078cda0c1a335c54f08b107fe358868b03fd153610c943c88332d7c79243d1a32a48ba17ec6ef2a89009632b8653004a0da405e4025817a0e4c01286df0bf64994a769239259e08141e84201965214844d64025931a1b7c36e89b3243602f48f9866b1b06106401291f504020d8c1a7852705f908063298200883326cc05e845b0ca61d249b4854d1b3610623a4c647136602f48f985db0ca61b7c4c68d83243617ec3a483632eba4a946a6834e8e871d0c2a549b3a67e009c05e498d8dbe50ba033c00d00ce5c2a4a1c51f132124262ff892c826f0a5409b4905837601aa453c511037e04c2446c5f700620a548d548699022469241cc0552d89207e9ef80b68c5b461c316480f97564de23e6c02f01de537c407880b10561ffcb64812c8ecf15cca71475b82fe223237bc2a923d11b867ee81308daf4ffc1db8869114e0fa218ec02904f20c72259c49b09651af611180f0834301541458bac80cb083c0d080648ce73e042478f7e806f00dca0e8bca8b5b00dc0188e1a8aeb479499281e68ac707dc07581c688d33a2c73e87971d19102e7188c6e87fb50c401543cf85064d921d7c2b30179056665d8158809b4cfc026439d9b0a363c39c420b8c0e082cb278d268417181c1058333064e0e3452b8d3e8417181c105838d073a082c1c6860706324f2a1ced3d11719082e303832117562e32035c06b159259040358ac9041658dc1d78b8500d62b245c38b770faa04e4530822304620e740c5837916b6103c4589239126a2de45c184c90d122e7a1d7c06b159224141cec20b00d60524564420b841601ac5648b7d073a476c5bf85552e062e121cecb7d00d62b241d38379170601ac5648b5b256201ac564813914c21f7c3f38b8516ee18e4a878b7b0aaa2c1c5bf420b80d6580c56441f98de2042c6664087870e103a035c06b16fe021c2ac846881a30fc405e408780d62dfc205806b16fe021c1058a60810f021c0358b7f01a235640fc40d196b601bc0738b8307fa2de2043c39d14c2021c32c80d0810f01ac5bf8087131a07e2043c3cf16e22e0c0438b850fbe1d9c3b58b73075e2de45bb84c918961a245c343cf80d62dfc2ac83cf170a0ea41e78b8500d62dfc1f88469970a1c9c205c55716f9100e39e8e08879f0e745308b5b00de47d45bb8221080601ac5bf89b30aae15645be8b8516f20ff45c1865324725d7437b82050b3e19f4a9e9475170e2e049c683d307b2555c3ad8b75004e4b0421c8247079d0ff653084c91ce50e760358b7f04175ba40fcc559170903465c2808780d615645bf406b83f21af45c2820b17065ba40ac8a6116f6033c2638b870fa601ac11b93b116f22d6c344881f1b5501ae1058b830d7a2e140fc806b170e1f4cb748a6102b22dec26380cf043e05e45bb89f716b6587441c840b16f101ae1058b830d7a2e14b748a6103f205645bd84c70d5e033c2d6821f0e76) (ReplayFast.packedGroup 6 0x90ca9e9475048e08e47b58e351d8a2f3c7b9407fa5de486c0134013804a1a72002c33b06723df4270879701f200140098513007317bc38c928312d9004e19c808d1d8900160028339011a3b3419d8f7d09c20c84763842f00263b0a002c339000a38ec19c833b1efa13841908e37085e38cc009c07f0071001619c8013000a3db204ed4e310964912002c33b06723df4270842f007200142518f5f00ff19e404e400586760ce47be84dd09c210bc306804b01f200e43cb85ef0486496c27d8719128a25344a48103102224bc34c85bd0cba197c330809d1ebe03bc8d294df0d9e1b44002807d00fe02040dc8f652aa6120c22d85ab09ca34a204ed25b00960ccc19083390486027434d94e3059e1a1c53086c5159a4e1c0d782a300c656cc2754013811a0ce426e832100263e0c07780ff150503e619d83391efa0c843788f668073023419d83391efa13843cb84dd0bde19f419080f91bd20fa42e386f10d323b1c7c08f7f126200e446095dc87d30ce433e808d01f237a419d8f7d09c21e5c26e85ef07d21c644a68949118224bc34c86631d9e25b47c943e9867203e47b6833b0672166207cc08d06760ce47be84e10f2e13741f486f1091e198c7be85ef01f2496c27d8719129224bc34c84971da103e62f78ec501f224c440894151c69123e19c8f70885f4ed40ce43e986720c847b3408d86760ce47be84e10642023437b842f00860cec19c8f7d09c21e5c26e85ef064218145bc867304821bc424780911cb24fec28380c5267e00ac2e781b32ab20ed41f48bef13e2324445286810c69123e37887970bde123c7c98f5d20760edc2f2886d125625143899756891f123c7b8460586760ce47be84e10f2e137463c45e590ca040c3788d34811b183492d84fb011a141e72c93fb0056479a217c33b06723df427083330642181492d85e5085e141cb78866e8a0f141c049804306761ea41fe80c08f53337ca0b46d980864ada283c32106661794217860524b60cec19c8f7d09c213742838f950339141e92d8f7d1eba3d7c7b0849b0a0e31ba337c797033a34847b184a51eb910be19c833b0642181419984dd1efa13843cb842e8b33144c7be442f8bca3d6492d8f7f1efa17bc7c1849b0b3224c4460851324b63dfc7c1849b1efa17bc217460589f6138419d83391efa0ccc19085e5011b02347b345e58cf241fcaac45d38912306a270c33306723daa26ec339066613747b544498962198c22444dd89ba0cec19c8f7d05c63b148f491e700223de226ec33b06720b8c26e8da31d8a00ac72c44dd86660ce4245cf6b05b23d5a23dce9105b2397a225ce431d163afc4c78ea4888f502c232443b805e463a1c0cb071ea600bc72742fdabc621e2179ce170fea3942169c6b105e50b461c08263053d08b63eb86d882371ea4116408d833a3d5a001c00305a23d3c90d828705a60232001c003011b256c7bc40039c6a02347be940b000502363a78e35011a046c27d934300073b140018f7282373d3c71a91a7109e249456b85c510a6247c2f68716811b38d47b9804b1e8a3df4b768f750dde496c27d808d1ef2116c0ab8f6f1ed223c402b85410ea648f447d87eb11de111c26e84af0962159c99b8f70811b012c7a28f7d2dda3dd4377925b09f6090c3028da300061d3c762881f0cde4a847b58f57050e48b49ef88d91ee2030c50b86110c3236f40ed808d1d1e3d547b3953d02350b4e1688f4f00963d147be85e924b613ecb768f750dde1d3c38b8947124a51bc32042d18c0a0b4c7628045103e19bc7b582d11ead0b4e12580a129da0b4a001c0ef005a000c7a791a71b9e215400588110162122c9168f708007295c318804b014203fc07780031eee0bf47a28a731efa1d3c4c58a8885fb18c47bd86e50d9e536a001c4a10b0e03bc21d97591002203400182fd2df510ee05080ff01de00b4005805501623d5440587ff00f223c41518a7285fb18c41a083331efa1c349cb87ee802300447b685e50a2610ec3038f7b05fa2534460842f09363dca17ec43b0c0e3dec3a780111eda144c2f282fc887700447b685131e9e266c71a40118c1a3d3c4dc86051ef618247be874f1ee61b3c31886e5002234bc4c58c1a802310ec3048f7d0c0a3dec0088f730e9e174c2e7849f0d9e128c2448f770c823b147b88923282e024c8e788ef1eea00a42b38501020a11ea008c4390c123df43028f7b0b9e00740088f6f08a23dcc24084891ee1004600f804f0e9e17442f28617002253547ba892324a21fac22544d7929a240c2b242fda7d21c547b38797064e3daa0f0c10f094642820a9c5ef05fa53f2087c42d021e3b7c76e804b03c23d1c0a992a5169e3b4c7a585ef1c5600bc5c086dd1e561d4c1998f1c83c3043c76f96ed02a73d2424f8f40821f2de47a0849f1e92043c7a381179c0e148421e8017003232e2087c10f1da6140c715803b022e092c4d296ae822f043442a882d1759043e7a0849f1e922de494f8f4b009214bc9528e071e8e045c0a981e11e22043c3778e2b0062140426b84e10ace169a26bc5f311ee23bc42b8945170a09620a9c5f31e561e5c7158b7f27d646c208bc24b06523cac16f8b791e82127c7a485cf0ba2174c19483231e563d2c3cb89c1022e3d1c78e8f41093e3d240ac839d17ba054c2d08c85191a135c6444bddac061d4c47f49c18d36)) (q (ReplayFast.packedGroup 6 0xf2c6e883bb0122397c23d83b709c90246021833b04861bdc28380911cb228ec2e7960d03b643b479a43bb8f2e17bc0dc80031d4614741dd43cb80fe0ccc190833b0c1a496c28384fb0efd091e19d83ca823f0cec0dc8003048e047c306925b09f60fa421785ef033a11a470d85071cb911a601a81bb03f110be19d8e7a87d3091c08f925b09f60cec1908ef1000606e408587971d7a3adc2f383e9061e22244428883105a23d449789252a9e52dc9f78eab0ace3acc367842f036606ec1f38e2f28ae02fc757442f8a7e496c27d860d000606e4085833b026a04c401a85591c5e18ec32085070c320a1c6288e5a87d31e5c92d84fb0c1a000c0dc810b06760edc1ef83dd1cca141c7178035026a209441488ef125e52dc2b394e31d66515c757411f86760c8477880030372042c03f8339092639141f487971d4e00f421a811f11720f7cac743e986760ce472283211de2000c0dc810b07d23a9c75b803d086a047c45c88bd020623bc497830f296e0edc1ed85671cca52cca718eae87d30cec19c8e4506423bc40dc8003033a1c64440894d076a23044a18ea11cbe536471183cb9b6a141a123c33b06423bc400183390552055c72283cb0f2e091a1e5c0030372042c19d8ea70be2047c0dd86f71c5d091e2f78719129a23044a18ea129b247a471141b980fe000c19983210676414c1f482a90c020f2c2178e7d0372012c92d845b09f63a042348b291d0a3bc412344699d0611a473e85ab1d0d06e68298e7f23d206e2217c3e902ae10ba26fc02f105a2014a38442f885e0c84821442f800600bc190833b20a60f2c2f7851f086a22fc480842f02fe157a217c3210666000c017833b20a60f2c2f7875b02fe5b8428f8435118620bc56c8105208214fc190833b20a6000c28f83cb0f2e06fc0dd820b0dda10bc7868f0f09f2167c928442f8dee0fa21e5c07f06420fa41e5815721950f2e190833b20a617d4001807f06423a2c1f482a906661d6c8f483ca848f04348ce85411be106e628f8797048e38743d781b887d30c8419d905300fe000c19983e90b3a10bc2cc925b0b7a1e5c26f90dd21ae16ae0df849f271e2eea26fc32107d24134190833b20a60ccc001807f07d216742de87970b56137c74145bda0a6430485d8911217e1b3c24f874f1a6253d469945ab80fe1b3c24f86e51a61166682990c7219242e4862851d0f321b3c24f8d31009a3482217c5ef085e43742cc90c0885f147c01e85ef086a22fc48f85ab2176244421745ab8a3e00f42f78435117e247c3cb8599085e43522ccc4a50b31167687190c31d16437c26fc7990a3a1d3c0bf871524fe229a1f4c3210676414c03f80030b3a137c86590e31d16012c3068b290bd200bc1f490da89bf0c8419d90530bde1674001833309be42e48608e7d00961834594874f005e1b7420044df86420cec82980030a2e0ccc2ce85ab0bde1e5c2de8e891cfe1b3c3a7804b0c1a2ca438a84631d0a3bc44a28947021a536447789251c3a137c320863b0a0e14fc143861918a239522dec3210676414c0018b8108ca012c190860d1652412a2d5d0c521763a0c025860d16522e0486940bf808647940498ba7017d16762168464885f1b3c21745998f2e147c6a488bf121e06fc2ce44eb8a2e05fc0178b8289cb52acac544e185c6198c0429207126602d226ec2a3225912ce7458e991cc61bc40fc871915fa4612247c2e31e110af616c83b701120af2217c97b0965100685e944b1d250fa63a786dc8797430c0dd8f1287773e240fc802f1cd90c5e89391490f2e451a16bcf091cf6429485b81bb02fe1f32167c1bb1dfd091e70e82e31d15084e10e94a883b344443a79112837300e42e38770813341dc82083bb20cd01fe351833b0372486c1518099050e055c03f800306660c843648e7b1cba39ac7338e531cee0edc30c85e92b16516c44141b9867606e41fe80268373181c10940f98de2082a03fc0f900fe009a07cc0f9036601fc190833b067206e495081d9005506e607c833306722b2a07cc07f0c0e06e407c8213ac76009a105c4012ae903e603f833b0416009a03fc0f900fe06e69ef80c280ff090c199800324360e841d382a301f24d0c190860703720ad403f81b309f60a1c017817f1b5a01541b88ff081f3486c15183a1050e06e415a80f90c62012c001802f0c0e0ccc190833b0672090c10981b317fe07b4594927d08c613ec91686a328ea1c0c69d855d13fe11640278dac842718c402586070486084c59486a323825c8a109c57f00d61a8c16b86310d9240541e58b9520ee3bdc3848ff08373486c07c8003005e0cec151809903721a8c3648ee720463f9438490188417084c01541b981320a8c07c860700060c8419d93df245a00bc50b807d0d4a1974806901720463f94120810b0de210842f4935081f303e490d82a9203e0266154860706660c844078bab01324f449849015079906be85a86f1209d03e607c833b0372055c37890b481f303e4199815720e503e619080f9035d06e619081af82ae413a07cc003005e042c1db830f111220b49da9438811b015c18b40058e9e3df2001c339000a000c7bd407fa8ea08e2001c07f06760ce400180271b4600aa001d3df00fe096c15183a106660c8419c820b011a4decae289bd1ed6000c7b98f711eee121c2da408d811a000c0f6408d8c0e) (ReplayFast.packedGroup 6 0x39c8db413781ce5ae203ac0d901ae082407389cf2d7e04dc13496ab057a2ddcade85d513ba015c16b803105323e9c03a86cf0ffa1faca45913321310b5e09b80d7057a56f44ee820916ee17544e782692d56036406980e71f7a3e8436784cf09023eca15ed6bf139e09a4b558137229a4cfc0738fd1207208f430c8055057a3ef47d096c50d9e179ca498665250e27544e98a031246011442491b3005e3d3c19481191f521bd47db42bd81ce4ae2134d431026e5afc4e780d901ae034c104820f267e039ca13903900aa09a422d89dd057a0b5c018828b00ea1ff43f5952f202e0b5484c42d79f7a3ecc244932884d350c4b5f9287026e035c104820f284e453406a80d901a64cfc07384e9057a26ec05e82690bba188c29f91d510c23cf44a588bf1202157c0bf8f4f09a23d52134c9cf2d664ca4134828b1f490af6a1884810ce202f209bd6bf139e453406c80d301ce0a1c27482d706424a1c15e89bb0936126423f8fbd1ef6276c2fc85732152142409b94791bf601541538ffc857b0a1c1348055144a0af47a7432185ae034c02285ff063b031418bd38f08790b5ea18914d05660cdc18e40639aa6018a15ec2870bf256ec0c18dfb054e3e92134d6c52b4e17e47de42678bee27ba123c5f311b9082e2ab8d6e83f3293cb3a8a4883b31d4c0c18355162106fe08585e0837305f41aa83b7160906760178dac82af1df42ab855b17ad04be3ed931c81331d4414d94d4812305f4a91407f9e0e03bc8514073ab0a04ba027c45b211d000e04c815700fe000c0ce90848007013c039800303720244017851f0bea53020cec0030372024403985ef009e1e5c275411fa67e04e457340998006024403981b92896013c03980990f2e06e437880030416420c00181b900e602642f7925b09f60244017804f0f2e091a04cc073000602440dc944b00fe42ca039c073067602640ab9086813301cc19d8099210e000c048817f009e01fc19d811f091e0b5a08fc0030372042c048802f24b613ec0998829125e209408188650c1a013c03f83330676141c85a85e7214a408c36782d9076e199415e830f0d26426c37a871d022e42aa04cc07f067642da039c003012206e4085807f06760ce421680732da605fc65886a109261bdc50940738be2024400181b9021605fc28a8cb0809f0ccc19d90770666000c0dc8091023e06fc4b586f1005e042c19d833900e609a488482a91ae64a6c09a817f104e1ffc5b0804e80e70ccc00181b9012206fc4b5819d023e026405581bf0666000c0dc809112d600bc08582a902fe01cc56c4099866606fc001832106760da404c404f86a6013a039cb27104e0d4c3ff804f80f201cc133804f2e8e40020dfc003012206e403f8333037e0764a25912a83b306fc92d84fb023e000c048802f0372042c03f833306420cec2f7817f15b2512c5938b83104a209c41683530f2a0c5c47787ff129a5bb49f481f92a9e076426e8ac3200a03bc94e41bf823e000c04881b900fe0ccc15483bb0bde116c92d84fb005e042c0bf8ad907962e0c41280ef0f2a23bc88781bf22350eee88f817f01de0f2a08fc07f0666047c83a4369812205fc001411f86660eec08f81b3000602440dc836901ce05fc229815701863c821b4c003012205fc19980030372042c04883bb05520cec30085ef005e0ce41e58d73026620944168103129a560c9f483530e960da44bb43cb805e042c92d845b09f604cc26f882711121ffcac1807306a6013cba3900287770ccc8398269812206e4a258002848f05fc5c141f98802448a0ced44b2211047e2f781b900060244017811f0a2e07e208fc11f0cca067423185ef0f2a11940dc86f100060244017810b04820ccc19d925b09f64a6c09a8353104a20b44a693e909ba091c4248423286e3bb4b769122848f00bc0858135105a2534378929b02fe50dc802805504d228a20cec157033906feb76954f22310676154819d066647a4790419d8bde000c3ad8090823f000c048811f0bde000c048802f0372042c199819d03f204d43ca8825105a040c477894d2b160ed40df94370776091c81a90372dda116c819954f205d0eee7948f2b2dda116c793954f1e4506fe1998f21048e40b20cec5170005047e2f7875a812306e403f800306660cec0488ebf1d321bc408f819d1cc60edcac58889020623d4460894512863a9492d96ed09f63ad4aa794111d52116c75d419d866601fc0488e9900060c8419d83390776112c92d81bf09f6067475d43bb836606ec51d8e2c837f047c0dc833b00fe024475f86f106663a64001860d2dda141c75a8e2d22fa49fca08419d823e0ccc03f80911d32000c0dc810b06420cec19c86f71c5a00d40dd813508962094b76845b11de3ad4aa78ea8823f0ccc03f80911d320cec75f800306420ce475c851d037e1e64225860d023e141c71681ed17761284758411f866601fc19d8ebf00060c8425985e902ae3aea048c3331cd606e403f800306660ce408f842f0de217bc3cb820b0122067471181bb05c611a436b851d1cbe3a8c3b387dd09c23a720cec7970bde496cb7684fb1c8207b42348bbb1c52127c7134091800610bc0dc86f10f2e082c08f8333012206cc0df8a3b0776496cb7684fb033a3982105c03d0a3e082a1ddca3b1cbe11ec43386d91d3902462178797023e06e40018333131e))) (q (q (ReplayFast.packedGroup 6 0xc069821104120c4c21384e9050e084407380d701b201d41218043236600240158089000604dc18987ab06a60d041078069012a023473b86171cdd0256850861721110236073808d216a3de4846904f005e560c02b9630811b04e499f8617211e41648488f6f0d9e05f43a88b5480d304dc00180690cba025412085c1208a413c824808d1ccd025608280951cf239cc7378e7b1cce287ca4a841f2691025604c90a3211241748528f73143e0252082d0b3216a06bc7bc908d209e287cac1841f2959026604c8a1f0bd242da04cc08d211e41647b786cf02fa488a046c08d20c642dc7bd809582fa1d4451a408d8d9e524c8c78923005e040c7be80071ecd01a6a9d810500d10226a188341026e000c08282110412083c94986452e9a50cc14385d50c220cfc1938069824a01a473c8e771ce639bc73d8e671cba287c332841f292a09049a4406980d24284851908920ba412485290272032287c332841f26920262034c0690926022409f808d1eda3dec04a8f6e827f42dc8489087012b015cb62408d805e023428f896b012240fa046d05720f21d440464089a16a3de4827896b210501a689996ed00d2425c7bc908d203e0224017823f146101a603486cf22ae378c83190b71ef6423c28e8e0c80d30254034900f20b2133c82d4095a16e3dec84785e9087501a650f94932446248c0be87eb1ee2522c7b7402b80ea002409b8243008646cc06a80d901ae034c073802b00d241d48368e6b2022456404a943320d2117c267878320d504de15291e8812b41cc8ac800320aa0a6c021824305020c4c8d49199219e1d1422c878320d232dc833406980ea002400180d70486010c8d9802b01aa036406982110502031c152806904f6582c87b8a4108b21e0c22f4069801201d402180d701aa08240018413048646cc0158281018e0a9404a820f286601a41a28b9517aa117a034c06900ea010c0018243236604e41a5813d027e594a034c00900ea010c06b80d50412000c2098243236600ac0b88281018e0a94069832f0492048c18981b9026e0b6450f874b1cba408c80d80691ead06e673c90b3216e42a45168f7a82e306e4831402b841e29f41898644801301d406b80d3041e00ac00483411ad2000c0b8928e83730b648074171841201d402180090682000c209824323661c8c305828701ae083c01580d31ad20d1408280d902724cfc0738e0f03e606e483a8ff11cd605c4346805520d659843c190668373082403a804300120d040018413048646cc39180d7041e00ac0698d6907920d1409c81371cf241447fe8f7b037240820b8c4211fe239ac7b59011047a0154017949f01121fb209bc139267e07cc34689c2801300ac03a8243008646cc06c813900061c8cada80c7050e05c4707813708b60b1c16b82e500123fdc73881d9208d0b96848924b1ffe0b948294009864200242f7831c864339cc82481d91ff10026004831da11e41447fe84b105cb0d5446b40098cc600247378e671ca612c430d8241199500260048ff50962060c3a98b40801300240ec904480131224258952f119e232440388d5001251fa16bce6920ba418c81f8fef20ca416482d96b304821bc430d85ef08910b1e021824301b208243c1957725460cfc0f189b10ae904de03a8043000656d406381710c961cdc01580750006090c02191b30e4656d406381711c1e192c09b845c818b351c06242bd857a0e14585837f163d0af644a8b48826f01d40018243008646cc06a80d90272116409b84e711e23cf45858b1f06fe2d2209bd43100ea090c02191b301ae034c1088209041e0cfc09e8a211ad24adc33d402ba86201d412180432366048c06980d504920cbc06c80d7042208241078137057a47a4300802b0cb21c8c4f58327058e104c16b8f9505ca0c7459085a123ca26ec431886a863b4adc974886b25d61eb462d42e5a86201d4021832f01a6035412482432366048c09b82bd0c0247a40158211041227ac19382d70826035c16380d90a7650c481285a323ca26ec93a92e885af034c18e42bd82e22afa09bc075065e04dc7cb8171a86200ac1584137a86201d412180432366034c06a8249065e035c1088209027247a422d802b11e23cf49e789eb064e2c041638b1712f24c9a03ad43101b2035c069933f00ea43b40b8813705ae0af4155802b064a50c499f813700ea43b406b80d901a605c416b82bd055600ac163820f066e3e4215ed33f01ae036403a90ed01a605c409b82d7054e084432282bd27360dca15ec0d700ea034c15e42d7a862173c2ea865b0c9202f215ec2c70622191209bc07521da175406b925f01aa034c104820f01420af409b8fb51f7a3ecc7dd86cf09120b5c6b482e516ee2a4432242e5a67e283a16bc0d301ae035415e82b501b24cfc1e9832105ca0ab44378bf32d3e308209bc26901a6035c06a8075057a497c07381371cf239dc7398e710d9e12241908e530c4224a447584d284d317cc2f690b2826f01d487685d5041209a41b4813700aa0b5c7fe4137826e09a21b4c0e706d20c84b5b8ff886d300c407386cf1406034c06b80d5057a497c99f8321055a174c7fb4321a1da175410482d796ee3fa4322426981a6035c06a8075057a43b42ea82c701b2082485982df20e60f04134805700aa42347fd845916ee19141ca9198857b0a1ca728fd084d3) (ReplayFast.packedGroup 6 0x1454750454b9c7613fc71f45458bd20a644f74425a1420a6c739412182424d6a0c6c01d031905be21286fb02dd14ee7168e1705be388228fcfb12122423c28f8f6e8a6b124c455451f9df6054c845451b9e5e06ba0fec17f03f9146601896b0870b1f8c2cf83848a17139c5e445099a1625b213cc9d117c50926020827902ea46641a782488a0f08c44d7436d9f5a419c7b58a1b20dd0d8e1b1836d055513e699f801b17ed13ae5a68019290d13a617589d90d85139e7a78f7b05be3daa272c1411319138e6eb87ba89c3375c8e944df9bae465a26ecdd70f39134e6eb891a87ef375c1fb44d19bae4caa267cdd7123112ce6eb88208963375c42144999bae2102101cdd70405124e6eb8808891f375c41144819bae247223fcdd7122d111622290a31d2a42ba222c44520fa127c840444589364d4a1e5c21107950d8605e81d58cb20eba0e6c36124ad05ce08c8041027246e422281cd03aa4c848d981730429112690581392ee50c862db87bf064110d66f7854a86431ef419041e7815a01aa0d3c5a1034e08ac0f3437f87d21094a52437d8bd610d2183c5f52aea474445d85c523110bf617e895e85070a1c7e092a1214509f63ca850f081109be4e883c720c639a47d58a750be6116c662805720b107ee6df8f6a83e3513c2784167a1de590caae40f380765c2412c40ed84465c32008c1410f6e00440c5820d2c0635d411283a7066e07a45ea85a5257647542324011844a48ec07696030d4605e40c583a701e607c40f487b70b4a059c91891530b9a17fc008828303e607ea0f8c0f303160e9cb0183a31aea089491d80ed07de1edc9c78167042207c4ad9827d0b9a1754bb282cc83e3084409c86a3003605e422481fb1fa232ac22d89590bfe187c8ef85172722377455481f083f710cc7de90b71cf2483c28b89ee81e7062c1d39603044a48ec07686a30366218479e87b70d4605e40b3915108921254842818f086503b6001818a819703cc1bc80ed1602032c8fa8c9906fa0e1c64a840317e103ce07991f5193103ce065842f151a03b4580821f01e6101c4568921116607ec13785872e3109be1378b8b085e2a349388c9a84df032c3ef822b271648e46538c9b1942480c65141fb81961f7c2178a8d0b72082464d84c9098a328c64e865313461574916846481e711fc62040edae06032e06580ed2bde3262076c42f151a03b465280cb2c06123c58040ed819e03b42628c9a81db10bc0658c410fc632943ec8a8d0a161202065cca523ea3264065838b07120dfc580849917e1032e62091f5085e32646528ca30fae2a3487788ad116221c449a80cb1602124c23f86310c722fc40768c9b164602b4346824d25fe1aa417482e7193a032412582b5097a0acc4e78307004d03b62178a8d1946132464d40cb993605e465191f5193210bc54690ef116224d4459881d115e223c6208223194a132459180ad0d1a03cc3da80f50daa2e7c0fd80cb01da2fc403b87fd10b209bc1af849987363252249cca323ea32642178a8d194a543c247c559193a056464f40f3885e2a340798c4089034b3c5c5447f87c6329a23dc6b90fc62d7a234c0ff267e1a8c22fc00902010d76182831106ba32f222cc287087510be8ff842e8877348c82b442fadd204e45808ca5267e328c64d843b098610ba21dcc9b02722c0421d8ca507164cfc651822118821a34b6c86af085f1564217444b8fa64b8a224ce351ef64774219443b8ede47fc64c442f885e05648ff8c9c885f47fc64f42138fb214d410944278be64a9c12a442180d6087410d8a8088275114018895488170ab450282b283bb2bcc63b81dd150510065338baf098e2eda100d43104010fa6a18874287ab50c447243cba86227e20ebd43103ad0f26a188668878350c451943bba862509a090d43102410d9ea18836683a350c40e843b7a86215e21c2d4311a490dcea18902486df50c4805405da86201721b4d4312d090d3ea18965c869750c48b74215a8620852199d4311c3d0c869ba84e32de90c762a28cd907aa33da127c1a5049d0c4e8728fc7108e439a17bd43105ee190a17dc3050e16049c0d740d78a36035a17ccb9505f1093611186af019e093487742f980d60b969878a6885af2c6c0378c0a85ab086c10e8b1b02722a4a163c559159d0a46b268cea85030ea4683427ba4d615fc3824241894a52ea11fc1bb0dc22cf2008c0111ef1049609285832e0d00460088f7c847b042c0dd812c83e73f4411e81f305360a3c7fd423d9fa2394c73b829103e7000cb7541d989fe348a0dcd43322f249e20d7c34f00060d2a0b8d38724be0be209fc6b9270e517209ec2fb26365262082c2d50d29035e28c8f7c81a70a9493340c58b1e1ddc0cb821d116622b441e88a91242376c0e392c90ade1e8c086868b0af502660548bea812b046c3cf408d8592102c035408999c634043448cfc80eb2ae455a8689153d01a6199804300d2183418b80430d7d01a602180d3018a0844193806923d20a941b78287001204e407386590b5e41747f78e6920c620e482b406991f201a406b8a4280d30c9c12180432366035406c80d701a608441048723084e09ec87b845908bd00ae1218043236604f435f400981ce035c06c80750486010c8d980090056022400180691aa649e2034c0e701ae036403a8243008646cc004802b0112)) (q (ReplayFast.packedGroup 6 0x42221f4c6130c2a13821c6c8c3100e2dca1abc32d20910d36001905c861f0c7c82442cda092042c09382871ce605f41668fb5061e41f42fc8a9527e10c3e1bc82cd1f6a39cc0178287069a0c3cabd434d859a0de415986571f6a17cc35190a2861f2154402947f05ff4e0484442cd9ce605f41668ff92092042c14382a521420bfc3aa838f1126225c0818927071a0c3217fc2cd1ff20a9417f90a11ce605f4017904902160d4c92d84fb0266209c3ff8999211250cc1668ff9005e4124085817d09f604cc41387ff1332422447e8925104a040c3aa838d0ac20c3c29f83b51afd0bfe850904902160d5c83e42cda092042c14383551ce600bc0be8055037a50d20f3d75d0d45076605581e68047007c3838fab0046076400f84592e8d008e00f97470cae1894142870700461a8c1438a2f04dd076627d82cd05fe07641a6812322a628f21a6c01f0e0e0b341a641d9859a007c3838f690bfe076217fc2cd09f6007cba382870e0e0064137834d024649f451e42cd89f6007c31282850e0e008c00c805f048a17f41f485db237e081410789c7059a0bfc3e0871f1a96475c8f743e9803e13ecba3865909950766b6781230699054652a8b47163e543c59c405f87d20a1c34b82c300be3da40ec8fab11e200ec0a841d987d20a1c34b82c300be07621f4c69701790b0e15280bc83b33eac9eb843a82a339a422d905928c61ffc42796af0222418a089caa112ea345ca87815108f2344a02fc697017a0a9402f8697048a19441438113040e08342ce817507aa0764024845b0052596c1f485db058627d20ecc1d90a9211722cecfab0b3a076482b945f1a46144c832459d840e4a942d941d99f56417c0ec90568b3313a417f4583832e370a2bdd1e3045610ac8f281e48af300fc622403d807a00ec72641ef96362cdc0f78b308aeb18c423243218b3e0c822b9c7d90faa35c220bc03b291201da02cc059082e48122b8c517114e1e646f3410f8946043a243c49f090e42622b6cf7320ba428473990a5145a42722a3c433215d08ce170823282231a8c4ad95df02210b6e16d9366896349e42a381b887ff17fc8a983ff008a4e3cb1c823506e512ae1ba8aab12ea344c2638aa087ff17fc8a9938f01850dd61ff8375167e131452c446f83c655a20dec8590206528c9b94073902220b40de84ab00e50efe8428f6d20863ebc7238ef88407065410188a3077d0b46b9b885d05a10d5e2f585e0806f17cc170803685334fc442a800d06ad03963af875901c904f614c813c880301145c6436f873202f2162c5971c4a4c42131c26312be1ed41af427f850e194c2ec928d04fe07ca119c0ef0be62f2c6628855001621a20d6c2f9035a2ac42f182c5262d07fe63d8af507163182088c7e3267e006c08886e48363020c5798b1b0faa0b5434583e703624af405481ff14a106c636486a315e61a2c04181b114a2030c8b941b195e61a2c04183e7036207fe579868b01060b5458d83e704664c1c3d89687262222b449087a50e161d3c7998b3483634cfc599808315e606c40ff8b1b05aa15d4119c5870bbd07fe99f86a316662bcc8b38aff03fe2c541f5907483ff3f540ff41b195be4cfc35187b10ef21ddc58a8b3103621004119916704da0fac1b78aff1612098c803440195be4cfc3518b330106092c58d82d51f0e5a1a178c59f2eb90b1e0378219115e22cc419881d040632b480441f9a67212c2041c08303f22ecc1639603042f07e45d98083176e15642aa8acf17622eecb208ba12ea6161c2cf846f0eee2ed20fcd1f5010615cc567855b17622eec0fc806a81072ee4041933f14ce10045b196ff171203340359239046e2e84bae86532e062b3c10f87df17760c0c10b88ab0b4e21d42b692fd05e115b603582b5056e2e5ca8490cd06561952200d239046e2e843299703159e4cfc533821f070e10045d78cf517122eec3ea840f115621d4b9b8b8f073228fa200c6532e49020e5dc9703159e2edc8fa8ba107ea1f6c1108579070e021c45788b3115620cc42f881d11525ba4533806f08020564b8c8bb30b0e05740c285571762167c5dd86a3176a1ddc2b8856d171203349088e790326124c01a819f010515b68c08ab308ce09842b6829f0a861b3423f457180de27dc48581f717121fcc2b8440194ce2edc3ed8baf080243f22bccbb90af20ea45b1457997722d8c32c9703159e1f7c6828bb30aae555c5d8446f88de2b3c09c8a67044601ac2bac68b0c0511be110838b00d61a2c313421783f22ecc99f960324725d743f18a67159e085c11b85870b3e2e845da83f50faa0f8c8868777260a22ac456867d12423764385846f0dd253d43548913177111be3298bde83f305645d7846f176e4cfcb0195ef24725d743f18a6703f22b3c5d082070b0e167c88680cf07ea1f541f18bb5115e22cc45588ad0eee4c1442f88a912421e84385889117720e2c2ba847f0d521ba4318865716c601bc15082e1032515d64488bb90b0e1cb4399854f171e13542909607009a57b45cb446f82b22ebc8fa8ba10ae62b3c345822107c62efc53385df0b0e167c9828bb4812b1f4c2378953012a1d5c4b287b52d1511be3e9893b12c611ba2b9c5732e062ee22b9cba12c06476c0ac813914ce2edc1bc90ef116224d45d78401245e0e9c5b1456fa10a2b0483d455d8dde27822a5c54b0a06) (q (ReplayFast.packedGroup 6 0x3cc8da884d10aa1fa441680a32a823bfc288940b213d016e024932f139e279c836805b008a074437540779ce6009c852805900263dcc0bf833b1f6a3fe412390a3004a0f2202cc0131ee60124739817f004e429419d8fb50ec60a1c15386571ff21fdc12387fd21461fac8e58367270642248de80590a7e427437d8527243e353427a84f1035604740924049804e42940248077065e412203bc049069a0c140248027214a004c7b982cd0d8101c6013832f214901260098f731ce605fc54a907d004e42947da899520920c946e3905c804f004c7b9870b0a2e009c7da85f7009241f403880771ce61c0412f817f0eb64f4c2298cb10366412400687e5063e115400a801d28fa279203bc04920fa004c7b9802713263ed2038c0131ee641740138fb50a2e0904024c0131ee6012482e81810ea6009c7da85f70076145c6ea8e731f82011c038888d170e0bbc850885510a60424083822307fe20b448f8eff02621c540748535262101260098f73004e3ed4024828713ae21544168e7300ee2b64836810b061d01260249049063e41b4739807780263dcc0138fb50a2e05fc02390a107fe08fc77f4049804e3ed42fb80131ee6145c0858049105620b4429894d13ae24f49f494370e9642841ff85ff04be279c01292668093004c7b98ad91ce5011e0bf85170a89009e013804720f9009e0098f7300064174013906d064e0b3405e402780263dcc0138ff9000641740c087530e1615c484f800300265bb4161856c808f004c7b98e73005e000c82e81810ea6145c2fa957d08a612549428091118641240068807064e01dc836879703760a0c77f40279ce6004c7b9800320ba06043a98517005e015414789c920920c9c8368027113225341c8871507ca0672013c0131ee600bc001905d0302201403b40139ce604148508013010a183419c905d084a060c01390a50092428c023833f065a41b482487970de2291c4a6880500f2039c06f80e4820b004c042860d0672011c19f83ff01cb10f401390a50092428c836879700260cb4739905d030602142978a651396070456a40858092428c01390a50bde39cc009907d1a0655f445f891f067241743a993e906ad001e14781830ea6001a024c013004e4294024833920ba1d4c2be8287054a3fe47398183065a4124003c355071e224c44c8103100a001c4634049804e4294009833f20da42843a7832d0006412482e86f11ce611940c1951f213e2af428784d70539009e1a280138026428401387550e9e417419e90a4804f0124042951f213e19f40098bfb004e3ed485085ed1baa4a7c852810510a6213c48f892522ca190431f87910f1a0fa2042c013004e3ed485085ed010a42943a780e520924fa44a78857020b511473940e58026428404290a50e9e428c5fd80271f6a0ca4836932f0f2e2f9c4c24085a53e0126013907d1f6a004c5fd8d22804f3ed4013907d1a06143427f909f213a11240138d0320fa13fc84e945f0df6004c27d9469067a341a013c4fb0092009c84f850f169a4292013c0e5213a004c013829709f63ed4a8f81171576174492c92270ace02140ef81730185021684990a31dfe4f24a4c808503950396280929f2149009e739801321423ed401390a50e9e143c84f951f21460cd446f906d0b8a04143cb8a46804f13ec0248b4c8027009c84e801309fe13f40f3907c8027009c84e8fb50026417407290a50dde0462072cfb5002641740728241887641f2072c0e5213e14c42fe801320ba3ed4a8f915308b6428c4f390891ce617cc14441e7a83e427a009c0271f6a004c14382a71a4641f422d83230ec1004e2168fb501ca427c19e90a50bee009c84e86ef1ce6041438b8973214617ec3a58012820b3ed42fb8031129a253c46088572afa096483e951f265d0396013909d1f6a039483e824108b2530c45c88ef084618c419290490dea4fbca5b85430ace15ac08285692032538c8494105917a24bc45c907d0bf2161c11d8dd503ce428c22281050e4a1aac3c984de88b33ed4072907d20ba10ee6e38e7284833ed4013909d214a1bbc120905d023304647394241804e0394852907d213a3ed4739957d117e247c282842c81cb03942c381e6823317dc3a993ed1119039602480e522ee4292072cfb5214617cc013909d0f2a03944a68b7e81cb009c84e8fb521461e5473984ef20ba23d422d90892a9e0c8c82440279f6a009c84f81192146039482e8241214a143c3a987950e2a253c42b888d1ce509067da80e520ba046485185f3004e427c120850d20fa116c8448e731f8200c4a4042419f6a039482e8119214617cc013909f068641b4997824120fa116c8448e730513015c31e40e58232009c7da833d214a03947398031213e428c287843b20f9046601381e681cb14a4484402781ca046422c8027214a3ed482e801b2a3e41f401f8d030bf6348c4be8ddf2a220a2437689cd0c4a3692013d51f004d116609c920b01fd04660728119283e3ed483e803f1a06428c852843ba986230c42b91af085b0cd4836411981ca42947da905d023241f4739845b0876521208cc0e5214a3ed42928119085a144c22c8443256a13cc0b98f4c88b33f041dc40e59f6a039494f844920f9039637d852528d20094072444997a6424c8518663088614ac2b395791172464c239807d010a112477f443b80ae) (ReplayFast.packedGroup 6 0x22cc46d883d01522c341f0868f058a165c55693070f4a051c05289d70eea1dcc262884d2d6a464c23a84ac818b30f45b68133027230e461e8c1116da0f9410e8113183a165c34480c4826730e40998c1082273044089813394f64be460e411398220f9498888ad1242177c60e9203098630d4611859f02b20d62062d3bf25c9029e2c48ba517a102560bb80a70d46294404a8083166e2ccc57980c322f5029e05383792e620254b7480a7166e05dc59981b11f15029e59b8095014e5ba408881771666031457980c30d163c1a062c0950106029cb748a5101522bca053d1f5012a020c0538b37166a1c3c2ca817716662c6c0f38d90814f2cd404a8083166e26a459691f516364c4445988a9018a07945958159014e16c42d987c1040a082456684bd097e119c22792cb1662187421c8575166e2c6c98888b31152119c9658b31166a2cbc39881771352084c38581131aad029e04a8083165a47d406281e5165605645978a51166e2c6c98888b3115220f41f282d50b0e167c59881ef161a065c96493051bb6136c05384710ed204ca062c09501062cdc59691f516360f9498881771666039c2ef80c50b3e2cc20f2c4af05aa2c6c59b81771666269c4d58a5106ea07920f5c4d90881079606786af0fa60fd498890fd2a1e5bbc70c80ed116622ac31b86330cfe029c47184b528c61ff43ff88490b961cbc23f4095812a4e3c59640959aea07948fa81d715be05dc5998b350c72025457941e78d162bca0f2cb370e1e35d459a411986f204620ebc1d71f1a2c6a0ebc17716662cdc579868b07c6075c5288bbf165605646ba938f11e5075e57981770d46074611581cb88be03fa04acb35166e05dc599868b16363e2c1f18094833b06cc34580a926dd05deaf7805b0ca6195c99f8a5116362cd47c587d902ee2cc457987e32eba4b3c2c38583010505de318933f14a2088c59a94a9115a2484457895315e655c41788083165a0f84bae8587166e2604387811a82ab01bc87e40eb81d6496c0ce40eb82ee5d4c00880830836072c00981ab0a5e14b42cf925d272e34b40aa8aa519d634cc2d480eb161905de0ce81110dca06ac92d81d102ee4e5c59a88f11a6614bc19f871c82ef012c94f8b4f02ed0746306804b039606ac06f88f1166a4e5c8fa831706822c6c0418b3707ca01620e5c0ff03964e5ca0585de83970674306813903562cd447892a50bbd05de1a08176833b06ac0ce85330566260c60e419d83160acc4c1819c835706ac0e0c659017906aeaab97192dd236143ef8d072e0235d43b59233284a363c23185a700361ce41008205169a161400a84770c5506764788ade82ef15fc0f6821682e731dc638855518dd04fe29d82f305c20b7474c41258d12112a08ec75309d904667c58dd306f50426323932281372fa4014809b0979041e35d86b70d724d34b2f4105803200541d3839502ed03f611180908137026c10a4063abb6018c9d540e9897227cc25d40e589f62d3438640978fb21f5c63340918faa1ee46ec40718b4a0044935807115e631bc2ad8d7518ed02161d48e0880e308ac04281e500e216949e48d75294a4572042c5a503d60044935801327924ad46ba92cf29c6507c49681170f7e1ef43e087e3075e173c9c4847d012e120c7ec935f2c66075c25f93b31b2a2814264836503e6288a03bcc5f15021324633407180e207b42d2822b273a48c40f58a9b0a9e45e439f8cb280e307b42d2822b25122ffc0f5801124260da4038822b03da16945ff81eb06d24a240f28011242649ac03b8fad20ee3dac837920f16f901de0d185b506e24ad422d801301fa1b949e493b30d220d6c26486cf08163e1c5394071a4d6147c03881fb06e2155c6448c5707b23192038cc63190a31fc62a83d90851019e2528e7880bf0824ba8405b82221b9202cd0550eaa41ca024caaf1a5d009e1c6957c8027009c852805b0d8201c402c90a10092009c85280131ee63ed42f6805f00ce13ec293909d021a0c9414b93f080e3004c7b9817f1ce5019e02c90a11ce6004c7b9817f17f6017c7da85ed004e429402486090656454c83689e51dfe105ca8581bb00cd017e7da805b00b2428401390a5009218240098f731baa4124085805f1ff2091403b8e7317f601c40bf94451f3a140c209884d10aa42748448865020620148a986fb0c5e56f4896920500f23bfc2f182eb06a6002c0298051043602a40dd865d05760c24186877b040501de27d80719f6a016485080131ee639cc5fd90e080bf004c7b98059214200ec146825710aa20147758e7280b7016402d82ad00be496c024405b804e42940098f7300e20a8c02d905c80e3017c14380592142009c85280490c12004c7b98fb5007617b4739807102fe41b412b8855100a481403c806722a60b3a038c059004e429419b82b280bf01640098f731ce605fc01390a50092149c84e810d09f60a1c850805f00064fe47da405f80b2004c7b98027214a4174159805b865e0b3202cce73004e4294024860900b24274293940d0cb2016a02cc05b00b2017c82e80131f6a3dcc01781810092140c0868b870b7e278417f405f80263dcc02d805920ba01c4166405b817a01660248027214a004c7b9837906761d8c7da8e73070208ec0bf805908b6422420f805700ee373402f8325267e009409f90492146042c2f9805b04b2))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc4a988b507ea004404183e500265d4c2c3934b1a361cc43ab818928421b4a0c4c6cb0f1612020b5c139046d04c64178515026104be1aa827122e20e3a08fc5f302fe0a64b5740998132380a057c087025e02540088082813312342b74015802a2b9c08f8c2706120dbc04c8015015e0de490a95c8815f05ac06280910132005457380af03125634735905502fe000c0888f6b229a49ac6bd934e831302646d0416b802a2b9c08f855b184d02668fa809107a630ec0578a79002a2b9c10f811f184e303c88688b3107a02645b583ef062902662ca80a92be9005600a801116d5005608f8c27002a30b4b81855501890056b8191f5046205ac08f89d301320de45fe818926d258243a387b322f200540a289a105fd026614680af14f247d46078c3b023e309c2ca83e52ba622cc41e809903910a36118818782d6049c0c3411f8606047c9c78b6a823f47d460780af14f2086c3518433051a42ba057c30f181e484c1878c0f0122459c5f9811f06362dac10c8c3b18360a7405783eb081a3012187c30f0bbd0a362cf8c1b187630cc1f2828d161a125c9c6430f86362dac1878c27080a04e4b748ba70b3e25a460d8c21187630ccae98907127d0c6e1878c270b4a306c14e831a862b30143bc831486371a8c2a343159876306c14e8433260d0c3e08f96e90613156c0624303853a306a146c28d26210bd6b658e76857b305c1c48d1e844b0af4008888b17220af409c8a8f06f2292c054818b2c060444ae7811d0b2e218a08ec68b024e50240e4883b106e20f443988ad12ce0b9c17492c3273e0ad41258cff1196297c08e42158f7e4ac20ebc01103ad00960018025042a4d1499f865301860c0c22d822513c6580cbae8b031b620e149e492f2844b195c329864d004a089417282f486074cfc9a280c30ca6000c012821506060134b0192b513f50bd690996030fc648e41d986e7040e0c5427c4225804a4d5a10ac657267e49ac8a6830f2a76556435d8cf523be453c18d8325078a0c2450c82f50fca3e7c10a822511990c268a6926b061e4cfc00d830902110c6e8a6926b061e5564a9d86bb267e1b9c8ad80c2861f1ad46fa43098bb654ecaac87f9041e2ac2181c1110bfa1d8c19e8003066e09ec667926b256a0c0c3908c6f0cea365a181c87713c617f427c87e312290bfe10a913109ed0bee87f876b01890bce2f996d485e30cdc1fe42ef82724cfc59284c31639029e6ae80a685cb4b4ca29943a859f1bc43cb86de83b3388c67d8e9e81230b3c57b82e51902024464382cf15ee2ea439382ef05aa06ccb748a8703b2030c70d42ef8fbe0bbc7998bea85df0b3c1778af685ab01ac16a8c8f05e24ef464042f1859e2bdc172c09111a10b560488c8705aa0b3e1678c812e06323c0489628859f59046338c91002201ac09c8a872ea607642cf897e81230b9457b8139150e0044035809119020c846488c8b23ea319c0ec8b0c81230b9457b809126b2161c3f38139150e0044035821b04620e8c4ce8d811922062462c83d313fa049c3bc8df3191e4b844cf409185ca2bdc0489703191d02461728af718ce00440358c91262222cc41e88ab113622b449082cf02722a1c10d8595275e1c3c0488c8b02d6362c57691da85cb0b949c78c812c4a35d417242ef80de58fa172c06b043232448fa8c67275e4c44459883d05ca32042ad8c8f0fbe4aac543859500d60764afa42e585ca4c4445988a9161a163c98292cb092e31d2172c32119150b562ac8af6859f01ac648859518ce1f549d7821d18b20fcc3bc8df327760bec3d041d983b202a463a429385360a4c1af42cd96aa514457c42c392ae0b0a071c8ff01c50b0e64082bb92ae32143448c6e85471cd456e9117090a442a14ec29d0b0e55a214ec2bb0b0e0a745b7858b05462da214ec2bb0b0e165c2c6829d2e32161c06297530ab22baa15dc59316ca165c61542a3aea62b1cb8c85670546156406242a396ce0c845b4429d986e0c846184297a44a4834283428d920e4b2a144c73d0e4e0e649e042838b2e574c1f2933484bf4bec2008f0a849b239c3a0423f95ca08fa120c45d07fe118a11fce290e363ae211dc9eb1f2108e61718904837b042c1aa81bc807f00cc01f8e48846f004406142178e3a129c63c42138e3a31e201bc497006d0836261824c840733441724065841a01920cec5cd033908063ed857283f7149c275418d80060b0a00ac015031907ce01f851883df000c05e41e784320b52015c02b01bd034e30080d2810f1f6c0434021803e008208ac0030229068e01786dc80cb068c03241e58436158a0d8c191047106762eb8ee282ef0c745894133a70e44b4559411383b22a240578a6e81c72c3c63b40c5983a2fb4062811317ea57bc61c8c3d0d16459c53d82370fce02b426486a302662db400891c315d230a410f831b1846038c362815906664e2c6178f5b228504ce062811317ea57bc351916714f630e42648bed015a30f434581b301863d0a089c0c50fce044c9558a7a8227031408995ef1871044e61e80c501ce1b245f687e7183a06742648b6d12ba0fb460340c5983a304408980c500222ba41108c3d026630e49c78c2902ee0f8c5f641778d1216449df96e4826730740898c390992130c53d8ba71845044e089934516d9044e5f68c11187a4cfc53d8c1d04460c0c456892110e2) (ReplayFast.packedGroup 6 0x19619b80610ec602540418065001247d42ad812b19d6020c19e8f6b07c231da032c0770c46025419b80610ec60444032810528aa306499f8003154201bc97980c3027d041603b84fb08b6025419b82870552044419e810480cb13ec03b845b0c46025419b8763022217f48fa8003067a019432d8287020b12440bf850a80cb1d8c2fe86572eba01941d94077866e06443b185fd00ee50341bf88f280ef1d8c2fe807703ea117203bc0770ec60de4318975d26b210d42ef85b30b6225d468b8aa104121f04a8784bf1a2501de296845c80e34d740bf947280c30cf400183370222018403881ec80cb333c8bc4061aad20194030804508ba02ec00b82a7064a000c19b8763022217f40ed8ccf00ee11349b2810505960f048a684b713764bca03bc3a10cae0a1c19e832500060cdc3b18111271e4b3c2bd94a522b626b48a6801300ee26ec515836c80c301941d08395054e0a1c19b8191067a0c940018763022217f40c3845d2ad2074c0ed8ccf00ba018465781932c72146c9904193879657140ed81d303220d2cad68f91137616d41b6406183b6064422680db25be0f04a508060830f17f418b4065867a0c9419b87630bfa05ec32d8977008a502c03281911b3a08a412683b282f70cdc01240b1801602c20a3c6af23b24b3201ec03d1ea104a619b921281db087c0d540cb88b62712064c419239e0a8a055d31500110296076801501922f340528ab5028e357c6b087d102521ccc1c1817b1aaa058c0c38cfd01560f9498888af1166064c4478953107a4d8464080a901965a740e4806d052648043ab418782f635540a38d5f2c8215645a3417b832a2d1c6b080c9179a029455a82312c8233f40c983e5262222cc41e817b030e07220cac0ed014a005405591f519f904a60768015014a32f40948b47015633f41c9841a825332f46b080a5156a03245e6819d190202a409480c9179a09b466d81951ac20f7c0528ab50436071c41a889b077a0c1410a960e833b32f41cb8d6101922f3467e83e5262222cc41e8193033a07240938dc0833b03245e680a50339064e06481291799051eb8180ed002a02945a380ab2c9233f2076c0c9179a024407683a9028e2d1c0c98cfd07e2100c3858dc91ac21f54065817f1e2e00220c9d62101d9051eb8180ed81da2d1c0648bcd012235841f38d5f014a2ad405495d919fa0e2c0658147058a0022065c0a5156a33f488688b3103a03245e6821b12e207dc065414781da05fc5a340ed81da4bc467e40ed9ac203245e680ed0253165c00440ed9ac2029455a8091221a22b44908871116620f46af817901922f341f387d101520a1c0a381c903ca4b440048957155a099c3d240cb83a20022064c0c900222d1a064d3b719fa358411580a5156a087c004809101920f8c4ab9713271a16846ad40c9a76e33f40bc8d5f168e0e2c0528b471abe15646aa81591bc2029455a8b471abe15646aa81591a72033c3ec827101d9029664080a5044e11a2052c139168e02940648cfd07165ba46af40c9812202941bc8bcd001210bc6b089570192336c1f59214814b02943b78cfc814b02946aa8139168e5ba4a0040a5979a177cb7481590b0e169c69c8d6107ca04e45a382190012357c6fb88b3107a02944558875115e223c21786b3040228e498f82b50196336c3fd8c470a9a0fdc09489b68197357c09c8b4706ba4332064c3dd056e4c3445093e4815702ac5e68ab5070e088c6b087d5081e22cc40e88a904be34e406481f7019a032c6b0822b113e16cc8c08d5b0b0e119c96440c9870e2ad46b087d500de09fc0c940ab80122ad405580c884ff2ad4138c091015a002212fc22300de46842628008833b05ec55a40c9870e2ad411180c9103622c420383e11901032655a82230356032c03786bd019e34e49c380c9050e28dc0ac819d08a235542ac8d5f2e32161cb80820704be336c1eb931326664ab212fcd99079d0746055828283570334176417b8156002208ec12b1ed502be76d8d22811b050454b40098012004c0d58a9f1a3a131c6888159015e02341d383a911e502360098009153e06ac68e84c71a2202bc50e808d0cb235d4a12971902f60e7423b85a6811b002400981ab022247d454f8d1d098e34440ac8c6f11e63484008818b2ea6020c0468587023906ae057808b82224dda004d33f1a3a0aec138933f1a3a31bc0e88083022203fc004808b19c64b0c4588935115a21c44558875027202540d58d1f07165bcc050842f0d62039cb4482e905ce18c431b82b508c61134688924725565adc2ef84651cd21ef412f90e884e304e40d588ec83a304440e88c6e835702bc1d481ab142902ce3f186530165042626391a0815f02bcb818109015e305c04a8d790fbe592408896e919c62a7c1c38e69002635d40418399196a09fc0ad8d1d010e131c1638d11019a300c0654109815e305c084809500de5ba454f4109ae0602be138805b04e202bc99f8a9f051a3444b018c17012a01bc5af86bb01961ad450e86310c9a04241688cb50b720b943c4428d88f609c605792b1015e305c68f80951a3a156468d827102b23442138d42b25562a7a057c7e326d6347468f8c170fce338c1388349015e025445889350ab2346c68e81591a221abc15d968884e3348468e8ce3057a04e454f936b2a1e34443df8d1f0fb2088c20788b1126a)) (q (ReplayFast.packedGroup 6 0x127474f41f39b96004a01ec57903e600f2002c0051ef1068623780c280ef3cf453f807681674a447a740779cda3fcc65f81a0805700ac03b401b803602ca024c02b0091044e01581128137006c04d429380561d22146c02b095505460158150850700aca9641ad803606b213fc02b0841077601581dc84f700ac1ba4075805601d206fc02b01bd09c600d82b884db006c3e242498036471a122c02b2a21036e00d80da848700ac6c6413b803604ea120c02b0c9d08ee01589e8846b00ac9a7422780560b2210ec01b272108660158e58842300acae241e3805656620edc01b2391072e00d8986816f00ac05b41c980562312060c02b0181030e01580c2838700ac52c4029803600a20dcc02b14e506560158a84832300ac5454177805629320abc02b150104e60158a88824b006c2f1411d8056294a087c02b14b904060158a7681ff00ac55c40e780562ada06cc02b154903560158a5a819300ac56240c7805629ba05dc02b154502e60158a9880d300ac549406580562a0a02ec02b154d006e00d802b81fe1dbc032802b00ba089c0d9811100264cfc05d963926822e9c8ff92e7039608ec16a84c302ee31f4344907480bb177c03492ab0f7e00ac03281910ede089c08880ff017635ec05c81d30d4e4eac02e91ff032a08ec2da406980561694b7482270222072c0b9406581fe00ac0f185de805747d42ef802b00ca5ba407f806902720bc41d9831f046a4aac12087bf0c4658e45bb837680d300ac09c96e900ca0bc41d9831f00d208d4088933f08c6032439489770a4245e406340c98192118a063c0c70201032607f802b02725ba403282f107660c7c11a846522a647fc2e68ba725ce070a063c21101b2035493c86c6817f1b3c0874065805604e499f80bf2dd2000c07f80a1018e2e6c08e8015076601942cf80e70192502c29783ff2db6395a064c111267e119447380c881cf020c6748d31161a34aa032c02b017e4cfcb7480c71736047400a800301fe02842c382350222004c073812500c20ffc430806516a64cec74d849b137e2b24041969d19a90496015800325010476015800323fe076c50440c7805603fc06383fd03b6111a063c02b2dd204e41d9831125561ef49a083cc817f04742c3802b02220de409c80e72dd202fc06395d307ca000c07f88b31cd6028441e81c9024e04943448d911fa61c2c2fb96b707fa3e7c803412581fe02840e48e6b027205fc04a411d823a031c05f87d301fe0284092859f03ce317c6d38ce6824b0474b74813919d60254091c55b0011047606380bf174e1a2400984c30fa600ac07f80a105de318410c83e7024a2f646648cf30b3e2bb408e8cee818f031c0098ba71746130c04140c78272031c04a8139018e004c2618ba715a1031e05f802b2dd20de400982210106130c063859f010600ac1bc8ba7178248a403540c781061a242c382212d2222b44908d87115e223c2d380c7178a2e740ac884b060a0c445c940c782ae156c0ac8bbc817f02fc009808309862e9c5e340bf817e09b45d38cf6817f02fc09c8013012a130c5d38b42817f02fc1f08013174e282a05fc02b01fe028410e858706f2598cb348e6a80cb18945bb4063a0ae3ebc14a8e6c805703fc031806500865ba40348243046a177c95584650f7e1804b1c934102022e9c97391b3005632bc2a781230a350196031804b0c1a031c07f824100c61834025831701fe4aac3e085df08b608d489f80630c1a5bb48a9859f017e485c0dc82b080c729ac13d862f046a09c489f943301fe106c12282b32c722e9c22d8659069e49e4258865100c6092403280bb1af909ee95587c10a6e1efc11a80ff14d609ecb1c932d0aa209fca028cae84ff08d407f938f06e60114657427b856609c65358235268244fcade83bb08c509be34680088417115c5ac820b1ac509b6009933f0f0233b2077c05b002902c601880ef01621e6a034c0ff022201a411a810084bf1a34ad5424d868a0eba11bc353286508a62818008842b060c4c842018bf21d6a0fac34326b907b6290940483d304449ab41e58bee0bca0efc3ab03be507c0c541df8ed614b4304892d0315019e73a80671cd9076e03083fc83a3000c8314195a0ea3dac78a819482df1cec0b740978fb6025c63441c79cf205fc7bd41b1ae325d746e641ab83060e3a02fc5b100be16ca0cecb7504dd065609c8a9d0129064e0019214830f07cc12c417b80de2f92094c1390556037c0c5410583c6077c1a340a782fe3da2030c0a70bfa1d8c0bd8061074e2564395852d09f60cf41928337000604e4088823702f21b8c272926b077e01aca0c8f4f03763b62053c33d0006018409c8111066e09ec0f480c280cb2e9c95585df046a1174b1c87bf199e4b9c335406182520cdc01285fd0ec6041439586f9067a503495d83250006019419b80610222196c14381871732212c2d380a6830f3dac8378fad20ea39ac2818031023d029e2d98205079a16045cc80a720e104160c38105032617f4153872106020c949a0833714fa03fa0c3c763064a0ecc19b81910bfa05ec0c381048327000c19b8025020a064c32583370bfa1d8c513832509f601840d882f90eda116c293859a832717f43b18325066e06441d98187ac720932082c065066e01840888003067a030c082852d04f50416088806101864ad203bd5c50131) (q (ReplayFast.packedGroup 6 0x39e4831817d003e0a1c1478ffd0c4a034c03d809b016a2cec08e8541036201fc0f690a8816b4e1c93782708137009400984af04f5007e012808b216639e402b843f03163dec831817d240a1ff43f5801f27e646f43088ffd054a034c03d8ae2803f39e402b8f7b240a200c48087fd011642cc831817d0a7e1504854801f216e145c3a98564803f009430090631cf23dec37d8527243e13d400f9051037a3ff4152862525a6034c17b80fa81173dec73c906302fa00bc4da829b28c650fc90e87fd216e1fac9fa85530a7e07ec8544083a10a22dc040d08501023ef42fc80831ef6526c46188570136080404593a081373ef42fc803304aa5be47f08295216e0184831408b840202160d980c2810700b495a4081a10a4ad42218043042100ae0208245005501a603080bc80b705b41d94025804a016a026c33500e10096040804d0006020c0348111004a4f24329845b0fc62d6cb0186db012a0cd403892f2809b016c040802500c2044404180691e62013400483351e79020e3f180810116580c02d8653247257bc10383b316be1f240838f3b00490206333805a80db3ef47d687971f7d01a69a280c2805b35ec0614021837620b44088b5d0259003e16e81bb016a003c079401b8e9a062200bc2b3130603ba00ac08519d6005467280a30036025400b859f2ea5005e00a8ce5010a33ac398801b012a580c67480a100d200b400b8ca921f604cc0b18c970d061ac417e401780360254016816925621f0401082310276362c00b80dd013500b66768ce70eee006c04a801114c60284605960319d2021467586391592020c0f3801519ca28340348ce10486033c6d486af028e08b4036846b08da250449c88a911c62484b3e84b50d0a07aa00dc01502f2006c68b8015005a339200dc08300d2020467080cf002a33940ae80a1181601bc10f8d790036033440c8815017620cc2498e1b201206840db8e6a819b01a40508c0b00de05e40408ce1043e00540848ce92566345a05dc21f103220544198493036a402200dc0a102f2005467281190035020600a8ce508f633a42ac8ceb2e3235d404185570012020462f40a181420214675801519ca028e2aa80088143021400a96371a2d02169598ce918be1f7c00a8ce50b624ac46ba80950106006c040c0690b3e33b49398ce6805b4ef400dc5570011005600a806902b24da4670843f005a33ac00d80952c060e6c674824318160f44aae401b8036002401680f0803700548bc84d50036020c034832119ce298c67681972cfa243441f80ba805b00540168289001100b600a839f012a006c04181e702ea04ac6c99355198e0c149b68cec803735d4008809519d64e3c0914015941a28440348ca9002a03b464b80cd014206cc008822b03ae33b410f815b02b248e4670824319d22b24359808519d6270c39982fd04d60a44190801b19ce205449b877701ea03dcaaf84d3010200b40cc87f081430284674808b0029028636480a102b2090a050c083002a046c05040858e76021400a40a1802a33ac0508ca90e661b245648ced01da325c3588015050e0fe43bb84e30902206c051816e81db32a40a787df19d633b43e78015035203b467482eb0a7e0564670824302aa028667383210012156c05041558d5e1ccc14383f900d21ddc27184cf0902238444780a32aba020c42d93a703ad028e03480cf07f2283450881e7032e042407a848f09ba00b405181610545053e00a81a901da01a40a7808303ce05646708243019e055407a414f802a075c8e182910237196414040f18ab633aa076c81d128233a4676815919c2090c357955f18bd0286b0f809480370c846738ce919520fe49de8ceb19da2b24399877708fe1abc0b74015995201a460580150642339c00d8095053a0dec10f815b029e02840768c9701e2206440b888f106e06146768ce7023601a20c2d3bd23861e9c67587c1041e5d549d240f180360254605837b00d232a40ad801506420a7410f8ce701da03c464b416f82b23382078c0690266338408481e919d103b61fc80cd271e020c0cb8499096621ec4478262814332a400d809502b60dec6058069014203c464b80ed10322054447887504c503c600a832100360a740348095043e0284078881519520dec0a7815b19ce0fe40ac8ce1019e124c0cb819f0106331c11585a51bf103c603480f1019e04cc670414f82b601a410f8127030a20c441b832119ce33b40a7811b8106298c0cb80bbae7e317a00dc015029235da00ac01523b60eac605801523b60de465483f919d61cccb01815919d202ec67082430c7248bc357893b126e11fc4a989bf02350056004809502b23384088855b19d632a40ad8069043e0dec14e8c0b003633a4121810915a6005440c843f0c6220cc2308951201255240b7929f0256069c04141998332066c6638ce70f0e55b2151c15f1bfd05560548c5e817733a43eb970319d500560bc8ac9012a0054034829d2e3e33a200acf850176055400a411982321c9c7c542798992004a064ccf10191025e364809681cb3c7c13c4073808a039201ac03500e506b61e981ac853b0b5c034411382fa2e1a06cc113010631dc05480d8849b09340c541f383e63de214cd6db2491050e37c8785024903ee27485990b921cf407d409b8286026a0ecc29903b2128c752417b812a05ec032429983b2) (ReplayFast.packedGroup 6 0x2e400940499aea4edc02480111a66005404a805d00a208841c580531a3202e40b3954b1f09014e0ac938f014634a2024cd75002201240ac938f0415012608880490b4a026425391e50126033c0a680c08093044406980330022012403a868d15f5012601993b700a6156c024405380664edc1c5825f00a5034e0198d750111033e0d381a10855033603a868d012902963448032804b009405240cb804a0b0a064c02501c5031e01282cc8123009404840c5804a077205fc025033902ee0128432817300946a740b7804a09d205ac02512b1022601288fe810700949334079804a070a03ac02516ad014e0128d0c80a3009469840478952307a017cc0d1f61002e6d9802f0a2a3be400c80eb1e0a145477c8019022200cc2f385031e02144478181171dfa145c7848e1b1b12000c1928ed9134a3bcc08594452e16213442a885123262014497920500f2002c028805304365d6c0cb81f909a22584a2b402f9e0a386c6d9802f1db22694023942d27ee3c2477a83251de500be01280751e02386c7828083005e149c05280b5002500be70d8db31df200bc0018ef4805f00bc1be88bf12021d542b240839e0a00bc7848d6500063bd400b829b060e3be203ac083011201d40018016811304347828db32a9a3be2041c10d1e0a36cc76c89a527f101d603a8db300325d4c04a40758a5a08a400cc01900b704440194019804a19f402d8075013602242f3801901063c246b28013279202fc08b8f010a0202942978ec50346386a00cc05b0a5a496c94f80750136022400c8f4f1d8a38d409e8012803302dc02d8b4f003201d404d867d01063c0438893c8816f009402d852d00ea026c28180a5017e004a04dd40b005102260f08075804a016c33e941f0bfe004c25183ff1c363b149e4802f02fe045c780810d0a0601d476c85f302263bd40308f0913de2d4412382870e96499c7724075a83e3b1470d802f0096116c0018b4f1df63bd42ae8f0880b7016c009849f09120a4c84a405b8106026a01ac01700063eec01a80291e0a42d400b81110066287c8cd805b10a6247c5bf90a7022e0c8c856827d209d00d6014811100664e8c7dd8f05216a3de41ad815329fa145c02d90a710aa00d408b90ac80b72de43e190968093009400480a51a7a022410680fe808b42d43cb9072805300940888033002600a40d080c31aea4e3c008827b008a012405a91590f2e42d2024c0250092156c0524045804a00cc0648d4f0ab601d2014c0b9016e005c00181a10186074c01680450526484c6ba938f02b210ac967801101c246040f887c12ec612f425c802901b6281c02d40b9818635d49c781590022082a05bc11103421c7205ac11101171b3c0194017802e004c05a811100661b3c3b59397016e022c92d40b7804a062c4788b54802f004c05a811100661b3c00b40b581d604440198b7905260782058c025161d022e06f852f0222022c00180ea811700cc045809b9e06127c009408b8066020e251801281030094acf407f816e14f203dd3971e7a000c53840579e2a3daa019ce7900ae007c03d803321660ce43aa906280f7015c0e8805700660de400f80df067e0d1483a90b70ed601fc1bc81c90272050411780c707c202e202bc033075e01ec783805700663ef41348fe1216602048d38855102202c40094081803e31ac03dc02d003d015e00f802d1e0e015c85784a10025015e04080331fc2007c94f90b7006642cc3a7852f279201fc08b90a90a0204044c580e6806700cc040801f0bfe4a9400990af0942121c1498f06809f013c6354033803e00b4019404f9af6010406f833527524532019c04f210a00cc02b84fb0862230c42b801f1e0e01ec831800300c23ef485b8b3d066a41d203dc04f210a015c27d807b1f7a0a541dc407b809e4214019805709f610c445f891f003e01ec1a290b680f7007c2fa875327d20cb48284057809e11740279085003e002427f8513215242dc030945f20c615240c1927b0129013e00f85ff254a0094009845b2ea6032cb8c805f0519007e00f804f2166000c7de800100c2104485b90851cf23decb7c808100ae3c1c0388943118620bcb7c862d01525dc202bc01f009e42cc0018fbd1cf23dec000908500c242dc4c9828b1ffa21840bf875b08a606cc82893930fc9013e7bd8001210a013c7de8e790a2a266a027c003003d000600f8003038e3ef40278fe121663dec73c802f04ae2154416880500ae42dc902807900021444857940b00fd015e7de8e791ef6013c02390b2809f3dec73c817f004a013c8578f7b003e018485b920f0bfe18c41bc8e79005e23747fe8517054e289c3a581df16a242a408b85210c520542027cf7b003e018485b920f1cf2161c28e826711ba0a1c0d88ffc803f015c5358e791ef6418c02b8ffd051e01540be801f21660ac43aa861905f604bc1979050803f39e47bd9063005e015c7fe88c7100e230c041801f009d015e0c58f7b1cf2418c0be807b003e423c73c906308b642cc14d875500ae496c159912d147e031202bc0250026418c859875503163dec73c817d09f650b40758fbd148a03542648b54803f3dec73c906302fa00bc02b801f1f7a518414a88450b7e16ec9079205210a27843fe90a90fd64fcc29f81fa803f062c7bd8e7920c605f400f807b8102025200fc025011642cc21f818b1ef6)))) (q (q (ReplayFast.packedGroup 6 0x24403a801100d64bc45f793150371012e012809525e22f9201cc025188601040128111014a30fa00dd03f20ca1bc42898038802b30246274009804a006403280130032009404884c700124e3c6ba92cf18da13340b94009802a004c0128091098e012c08880330032116c00480c90cb21f7cb8c970106c208141048c6d00d20094035804b003247d422d85ff270e05c407484bf043a045c3e3824906322f9478581cd04064512004c0250122131c636802500d6088c048805f02b231c463c8555003600242cf8c72802b00648fa8014809700648fa8015004a17fc025831700d607bc32c8003031a47d404e804d00e204a414b91c504760262026c0a303de0a1c2ff804b062e06341ff8003002647d491b87531aa20d141a0832f03162dc402640a383de19642ff804b062e000c0c6802523ea0b6c09c8af902524714536409d804a01ac8fa817911e2037c19f80990716090416d8a6c813300941e3905507ca0642047c183014d00e63cb8038811b53344a58e1a811323a42d7406f83222bec0378bee80b704440198011004a02440248689271e00940b9815900b5021605d8032810304440128081006501fe0648639017501e604a8075808209e4038c02502ed006e98888b507ca1f6c1fa858f260a006c07e405b818a2f92028c11100a101660ff84c70481010e012808b012101060128090804f0b4c4af9610804b044402d8027004a45340f1804109ce016401980430d1e025402b817f05be3922021c07100b6012402140718066016402d802709ce01c4724817f019901c602d803300b20b7c02b80cc80b70684012405982d60092021c02724d608d48a64027804e037c012402780b2016c01380031ed2419482b807100860c9c81f8085131d010e038802700060444021405b8126009202cc02700060d04088924100870864947402782220de401280270682024c0198f3d008623c403f80a2809f1d4c843404386f2062a013c03306f2009c02196990ed602c2021c02706f200cc012832f049a010c7b5805920e641040c080c70bce042caab85e10146419c288809b20e1010e1bc8027004a00cc12682d9009e490c0218a3b00b5013e01283790066009c126804f0432016e0c0848a809f0cbc1b8869f043236ea021c3790fc2490c0638a3b0eaa407a013c3790066009402181ef026e1804143818b0c9623c4013832f009a013c9218415011e46447c883db07ce2c62027c3710d3e050c127404d9ed63fc4735904100aa06f43fe9204804f00cc1bc802503de062c4788659018e18043258193035e0ffc79e80a30a72585433683710d3e069410c9316804b009c0268111004a457c02783ab0ed6016c0c5404f806602c40138025009e01348af80330ea60e8c880404f804e01d49b18997009a457c289802502f200cc02780790ea6440400883f3066a0c7c1da935d240202e203cc02700ea4d8c4cb804d22be144c01985ef004a05e40278089086e230c45f891f27d202e49ed832907e64d740d9813080eb009c0129641004e00949588027004a013c3df801107e64b64013803327b602e4027912f07860ed40128179009a457c03a833526ba4eb4760920080eb08c413680bd057e0f5202dc149006601d4289890926c5013e013804e809b009c026804f822249aa026c3370686016a013c003004e0d1402d4027809e07bc3008071009a58dc496804f000601c419f802680e3000c02dc18b0099013e001804d031658d41a280170ed64e5c038822f00f20cb44e5804f0222520c289805b1e1101e614b804c80e33b54026404f844a0a0c77a402783de0a94013804d011a062c0a4804f00b6144c113405ba0ee0b8c02d404f8222520a013cef91e123bd470d80271dc901360388079009a000c08880330ed64e5c058404d822200cc038800303de1964058804f0032013404a924103260e2c05b404f80e207bc02780790cb20a1c152800302220264054833f065a3cc404e8cc2815300cc03c8071009e026419f9241290602a470d82e31cd502a60c18215018e01543a98ffe81333df471a8f6d1ed2009c7aa407980e2013c1a28ec5022200cc17183411ed5013e027807182220092027c11100f201c40274079824e000c4784071806601e40568094809f04440128003009e3bd40c080190129013e088802500063bd40c08033009e3c243a980d1018d013e08880331df200940018ef50be20cbc0df8ef2804b49ac026803326c600944e8804f1db201c404c935d030214240548079821e1a2c03c4099809e3b640269363006601c44b688bf123e00944e885f10686457c3a993e906523ea2038c04d00e24d8a027c025009a4d8c02780718a26145404c404f817a0a1c9b1805d0771009619b8025006601349b1915f0a2651ccabe88bf123e0c7c0278fa912d60cd49ae404f85c210247794025809a4d8c019804f004a457ca39833526ba25ac060402580661a2c2f8833d00c24d7428a80250a4651cc038800b00f20b840548b7b1f6d013e19b804d26c610742868033009e14f406540c1863e02e67d482e11de5013605c80030032013404a40b980320254478833f253e2744019801722be02f432c947303061d4c06340a396961a2c012409983ea457a049c3ff005101d6137802480bb006495a4053831605140ed4051819200ca024cd7500920064699805d00a6) (ReplayFast.packedGroup 6 0x4440058001000e39a4002824b004a0acc00481c101863e34b1a810500ce234a005c111004200249f38007050e00941288855118201a4005400d849619da005d5791cd9001e08880330046002c003802b00190056abe809e801b0174003c0010836000412582b3050e002c01281c1000e0baca2c8023002608cc82b80590dfe00bc9068164800f092c00082b300160a1c011802906860034016804b0306001a006c00104960acc01882872d5e215440280250382024401c86b107f60aac1309459109a040c2f98005012e419c6f680272086005401a863d286621fc240800d06a61bcc186402984960004155828728b200c4b578853112e21544028025004e08dc01440358cc21e3c213402f850e516401896af109a21942f98001049637b4809896f0c7900a66f6804f0355009e6f6947f005d008e000818b011e01d4000818b011e0252010c24b00020aca005c001049600241594001822200cc005802d00020084005833d050e008c25490311c5d008e000828700160cd40108e6b05be5b744c2402180020a1c01896af10aa230490480128003002c016800100260444012857700ba0192005c00b000a008403081a1035d0086000846480170a1c12580010222008c005813f1cd6008460a887d1c29008614385f3000a38ec73f8e2302162f0c0dd94eb1cbe00dc288854b1d3a1d9c751400b850e092c000803d2d5e215446085f30016526c43e8ec48017008c143824b000200f4b578855074e0094005817f00ea3be4010906680470a1c19b80af000239b40128337050e0004002800b20863cf40fe400b9eda00060888001067a0cd41d383a90015003e00480450069002e0128019001614bc4fd400b804a084a000c001004e002473b4001822200040078287001200140058029004600940028f79209e42b428881fc80530684007c11100020094143803104a221544168009001e009c8398031001200147bc904f003e3c12013c1110086004a007c009050e0cdc0058025000a3de4827800f2169002e01282870062094442789250032002c0094023a81609140d7401f82fe08f2007c51703f9002e14386cf2926170ca4b40078bfa092c0e080be800b0014007800701260014005800f864a01c2005c0070012005c0078025000e0024125811106460794760825910aa2044005400f800a001c004824b063e260c0264005800e002412582b3064a00a4003800904960acc00f8025064a0c8c1d383a9003200144fd400b800e00640128111012200240f2889d03e6004c005800f02fe0bd2002c111006600640128009012a31dc9e38057000a08e46b2401f800e002412594d2802b1ac40134007804a092c0038287002a0444191832510c2061c42a88c11e7a530c0c791eb08b9005614380bc800f0094125800702220c8c192803d1e7a007c248811f0165001e05e8049004a092c003811106460c94153886100ed001e0248007002a092c155827704e6010419885fd0316017cb8280230836092c01283610b5d01060888049002a092c00382ab04ee0104328805e80830094125886104a6214c48f8049002a001c1558273280e018c1d696372c6a01040e0822505f23132031c41b000e092c1558273004a21841298853123e01240e085af00810126031807b06460c94024407b84960eba031c025000e00541258c0105660ab4088832307520c9413b860f00be501c29c8f9500f6320a02fc319024a13a41608c13262d010600a824b055e501c37683131ad629fc0414007800e044400a824b064a0c8c430802500823cf402482992832063c03b40499e7a00941259419183e0132020c025000e0444125832510c20c8c1438041054e01da020c24b1fd5001e05e8007002a092c0318331009208ac02083d5034a073c157953d0e390106003822b0092018c020814b04960aac14381b306c6072c1b5807d069e044402f4063831623c403c4007817a009400a824b050e0acc00383310dfa02143f084cb009613ec53f8062810b001c198824b0566062c155862502220a1c0128085050a4e4c53a81c10b5d021601282870496001c198803d04a2214449782b30556189437e85fd024a19740c58111060a0c44035803311e217cc578807515de311c34c4007850e02140bc8006810b106c00a824b06a20acc1558625050e00940428285102613ec0448111272616bc072408984960752042c01504960a1c0128d9f02222184129885511820be473590672afa41da041d0f312e643d200ac32906560052038c24b009a27b44c185fd0382020a00ac1a10029018e8fe8e69030238ea00ac31f00c604440128015015d018e031811100e1018e125806280e3092c01e8e6d1eda00cc79e811e802b092ca5c96df2832215403884fb01ae230414a8015010a2d1451e40859bd2250c700407189f608fc3ee8b451c8901a60ec8e9e80bf009412580330d12277c37f40598122022402c400780220094035804d008200e4b1b83a700be001c01282310736476c91283d519120ec42aa8c92800f00e40258025008201ac026800702ae4c54050400780960094035803900820134b1b805f0b2a4c441f288b3115620f443a83a7004a09fc0358041007208c40c5839b244a049c1ea81c5067e0cb41a281f720aa39ac8209077000e0b4a02fc19501563212026c1110109012e02580250072)) (q (ReplayFast.packedGroup 5 0x7a009c005004a02440058111000600cc010807f0023001401280910016000c088803307560034007c06f0d1205ea005c0bd000b00140bc8287074e004c00482310022062cb0c829700a60054328864b022206b400582a5238a037c20c89b28017002c00e800f044a144c1a18006802b00141d381c1002700141d383af03160d1400b8464800b00540018111050e004c0048061054e00740038005001a55f402a88c3100e481400c8001866a0c8c0004013802a000c08880250026024200ac01500120a1c011800b20ae0a947348fef0c96044401985f1005241941a288f100ea2b82014c00b0012045482b4023804601e40c1800d068a3b22011c079002a008c01285af06a600240c1800d1cda39ec764923f0ea60cb43568e668047070400ac1110046002c03c9235068a0cfc06f832d002e0052011c111004a02440118051272e1d54010825d04b60d141a08ec9113a119418b8b708047009451f8887004a024408880330d121f2a009c0210116004a00dc0290012008a00ac03320ae3bd400d9054800300740038001002a00fc28980f8805300740038019002a25ac0064027a5b608c46bb81208047008400c8015000e512c0064001800201b2010c0011f75007e00082a0803b00047d7401980023d3a00ac0011f51003e0008fac801b0004724400b80023eaa003c0011f7d00167cd80018222001400080bc800b002c0128091006617cc0078379000a092c003800900c206bc01685ad042e0964429891f001a0e941d583990eba1d940408079010e22bc42f8015031e32ac13291450a260b3a00ac631004a00040028261249244b4ba3829f098200740bd83b727910036005800700c200240128005035e00b410b8587024e18c4007837924260034145802501220004040805b04fe025cb48806b0ff622bc42f888f00290036012800c802b009401985f30b5a096442a88c1109a040c14f8019002a023200cc0052086421c77c830b1a8a03640af93a4800f002c01985f3004a003c002824b15b6001c500803b0216096442a882d0032030c01081b3296a307a00cc025006617cc500803b04b22154416800504962b6c9408091134a007c17a8bfa800f00940488033001e092c0168007134a0064023400b804a00cc2f981a10b5a0964429891f10aa20b419b83350122003c00280230012002c79e91f9013e1a245f04023800a092c4c48adb1402145ca1b810b06b65502010c0c3013606cc0398134801f00040264007867a0094002824b15b6262437883352502001c3cb8093001e16b431c8bda80170094002824b1e7a52ec5e490431df232fc7234007804a092cb6f8c1e8003) (q (ReplayFast.packedGroup 2 0x106c0004005a426000600980090016044400180610002004c00480050016000c00e8061000e144c008800f02f20034abe88bf1202157c1cb8025012202041bc805b04fe5a44457888f016a0064013896b26c23122007c013000a002c012809101020de4008805b04fe5a44457885f022200cc318804d001e) (ReplayFast.packedGroup 0 0x140008003066e0c7c19a801a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32112 : (runProg 6 (evenMask 217) (s32112,get4 s32112 0) p32112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h68 h86 h88 h90 h100 h102 h104 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7343,(R u1 Z3 1)⟩,⟨(R u15 Z739 15),(R Z4466 u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5246 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),Z6607,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3553,(R (R Z7527 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z966,(R Z4788 u86 86),Z966,Z966⟩,⟨(R Z1920 u102 102),(R Z5400 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2756,(R Z6809 u68 68),Z2756,Z2756⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3729,Z7687,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1180 u88 88),Z4959,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2139 44),(R Z5737 u126 126),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2953 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u44 Z581 44),Z3955,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1402,(R Z5083 u86 86),Z1402,Z1402⟩,⟨(R Z2344 u111 111),(R Z6015 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3163 127),Z7099,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3405,(R (R Z7409 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),(R Z4598 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5289,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6720 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z247,Z3594,(R (R (R Z7549 u24 24) u88 88) u104 104),Z247⟩,⟨(R Z996 u24 24),(R Z4870 u102 102),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1939,Z5489,Z1939,Z1939⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6842 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3792,(R Z7717 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1316 90),Z5006,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2167,(R (R Z5801 u102 102) u126 126),Z2167,Z2167⟩,⟨(R u90 Z3001 90),Z6982,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4058 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1431 90),(R Z5139 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 Z2378 112),Z6107,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3200,(R (R Z7188 u24 24) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R Z7490 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4698,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1782,(R Z5320 u86 86),Z1782,Z1782⟩,⟨(R Z2672 u36 36),(R Z6744 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3639,Z7585,(R (R Z296 u86 86) u102 102)⟩,⟨Z1064,(R Z4893 u126 126),Z1064,Z1064⟩,⟨(R Z2029 u111 111),(R Z5637 u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2849 127),Z6884,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3831,Z7817,(R u90 Z497 90)⟩,⟨(R u90 Z1332 90),Z5034,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 Z2191 44),Z5825,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),(R Z7019 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,Z4166,Z691,Z691⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨(R u49 Z2513 49),Z6219,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3250 127),Z7219,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,(R (R Z7509 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z917,(R Z4752 u86 86),Z917,Z917⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5365 u86 86),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u49 Z2705 49),(R Z6789 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3684,Z7629,(R u79 Z344 79)⟩,⟨Z1095,Z4930,Z1095,Z1095⟩,⟨Z2108,(R Z5717 u102 102),Z2108,Z2108⟩,⟨(R Z2906 u104 104),Z6915,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z529 15),Z3875,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1369,Z5062,Z1369,Z1369⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5851 u126 126),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3110,Z7076,Z3110,Z3110⟩⟩,⟨⟨Z716,(R (R Z4278 u86 86) u102 102),Z716,Z716⟩,⟨Z1514,(R Z5195 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2538 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z7290,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3365,Z7352,(R u1 Z7 1)⟩,⟨(R u79 Z744 79),Z4502,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),(R Z5257 u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),Z6659,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3560,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z213 1)⟩,⟨Z972,(R Z4797 u86 86),Z972,Z972⟩,⟨Z1927,(R (R Z5407 u86 86) u126 126),Z1927,Z1927⟩,⟨Z2767,(R Z6815 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z411 1),Z3738,Z7694,(R u1 Z411 1)⟩,⟨(R Z1256 u26 26),(R Z4982 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2145,(R Z5746 u126 126),Z2145,Z2145⟩,⟨Z2961,(R (R Z6958 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z614 u108 108),Z3982,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1412,(R Z5093 u102 102),Z1412,Z1412⟩,⟨Z2353,(R (R Z6045 u24 24) u88 88),Z2353,Z2353⟩,⟨(R Z3175 u126 126),Z7116,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,Z7423,(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z4622,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5296,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6727 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z261,Z3613,(R (R Z7555 u24 24) u88 88),Z261⟩,⟨Z1011,Z4876,Z1011,Z1011⟩,⟨Z1943,(R Z5599 u102 102),Z1943,Z1943⟩,⟨Z2806,(R Z6854 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z470,Z3799,Z7729,Z470⟩,⟨(R u90 Z1320 90),(R Z5011 u126 126),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2171,(R (R Z5806 u102 102) u126 126),Z2171,Z2171⟩,⟨(R u90 Z3011 90),Z6988,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4086 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1435 90),Z5145,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7202 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4733,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5345 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2681 100),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z300,Z3645,Z7594,Z300⟩,⟨(R Z1071 u86 86),(R Z4905 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2046,Z5655,Z2046,Z2046⟩,⟨Z2859,Z6889,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z501 90),Z3845,Z7850,(R u90 Z501 90)⟩,⟨(R u90 Z1336 90),Z5040,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2230,Z5830,Z2230,Z2230⟩,⟨Z3068,Z7031,Z3068,Z3068⟩⟩,⟨⟨Z696,Z4202,Z696,Z696⟩,⟨Z1494,Z5172,Z1494,Z1494⟩,⟨(R u49 Z2522 49),(R Z6323 u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),Z7234,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z147,Z3522,(R (R Z7513 u24 24) u88 88),Z147⟩,⟨Z926,Z4760,Z926,Z926⟩,⟨Z1873,(R Z5371 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2727 113),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z354,Z3692,Z7641,Z354⟩,⟨(R Z1102 u24 24),Z4935,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2115,(R Z5722 u102 102),Z2115,Z2115⟩,⟨(R (R Z2910 u88 88) u104 104),Z6933,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3879,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1377,Z5068,Z1377,Z1377⟩,⟨Z2300,(R Z5856 u126 126),Z2300,Z2300⟩,⟨(R Z3120 u108 108),(R (R Z7083 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z720,(R Z4302 u86 86),Z720,Z720⟩,⟨(R Z1525 u26 26),(R Z5202 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2543 49),Z6419,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z7295,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R (R Z7400 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R Z4519 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1644,Z5266,Z1644,Z1644⟩,⟨Z2594,Z6695,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3579,(R (R Z7538 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z979,Z4838,Z979,Z979⟩,⟨Z1931,(R (R Z5416 u86 86) u126 126),Z1931,Z1931⟩,⟨Z2774,(R Z6829 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z429,Z3756,Z7702,Z429⟩,⟨(R u90 Z1262 90),Z4989,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2149 44),(R Z5789 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2986,Z6968,Z2986,Z2986⟩⟩,⟨⟨Z618,(R Z4014 u102 102),Z618,Z618⟩,⟨(R Z1420 u26 26),Z5120,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2365,Z6067,Z2365,Z2365⟩,⟨Z3189,Z7127,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R Z7437 u104 104),(R u1 Z38 1)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4642,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1734 u36 36),(R Z5302 u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2647,(R Z6731 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z270,Z3617,(R (R Z7563 u24 24) u88 88),Z270⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4882 u126 126),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1978,Z5606,Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R (R Z6867 u68 68) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3816,Z7747,(R Z482 u26 26)⟩,⟨(R u90 Z1324 90),(R Z5024 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2181,(R (R Z5815 u102 102) u126 126),Z2181,Z2181⟩,⟨(R u63 Z3024 63),Z6993,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4122,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1440,(R Z5158 u102 102),Z1440,Z1440⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z6155,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3238 63),(R (R Z7206 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R (R Z7499 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z885 u26 26),(R Z4742 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1798 100),(R (R Z5354 u86 86) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2689 100),(R Z6762 u68 68),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3661,Z7611,(R u15 Z320 15)⟩,⟨Z1081,Z4913,Z1081,Z1081⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5662 u126 126),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z2873,(R Z6894 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u90 Z505 90),Z3854,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1340 90),Z5045,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5837 u126 126),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3086,Z7043,Z3086,Z3086⟩⟩,⟨⟨Z705,Z4234,Z705,Z705⟩,⟨Z1499,(R Z5177 u126 126),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z7245,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z162,Z3528,(R (R Z7518 u24 24) u88 88),Z162⟩,⟨Z941,(R Z4767 u126 126),Z941,Z941⟩,⟨Z1894,(R (R Z5384 u86 86) u102 102),Z1894,Z1894⟩,⟨(R u113 Z2738 113),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3699,Z7648,(R Z374 u24 24)⟩,⟨(R Z1153 u24 24),(R Z4941 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2130,Z5726,Z2130,Z2130⟩,⟨(R u49 Z2921 49),Z6944,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3884,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R Z5073 u86 86),Z1389,Z1389⟩,⟨Z2319,(R Z5872 u126 126),Z2319,Z2319⟩,⟨Z3124,(R (R Z7087 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4311 u86 86) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u90 Z1538 90),Z5215,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2547 49),Z6527,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R (R Z7309 u24 24) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3394,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4550 u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1656 u88 88),(R Z5279 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),(R Z6716 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3586,(R (R Z7544 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z986,Z4857,Z986,Z986⟩,⟨Z1935,Z5457,Z1935,Z1935⟩,⟨Z2778,(R Z6837 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z3773,(R Z7712 u104 104),(R u65 Z441 65)⟩,⟨(R u90 Z1268 90),(R Z5001 u126 126),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2153,(R (R Z5795 u102 102) u126 126),Z2153,Z2153⟩,⟨(R Z2990 u26 26),(R Z6975 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z630 15),Z4030,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1424 90),Z5131,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2369 u48 48),Z6087,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3196,Z7150,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z7442,(R u1 Z42 1)⟩,⟨Z811,Z4663,Z811,Z811⟩,⟨(R u100 Z1752 100),Z5310,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2665,(R Z6737 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z275,Z3632,Z7578,Z275⟩,⟨Z1027,(R Z4888 u126 126),Z1027,Z1027⟩,⟨(R (R Z2024 u104 104) u111 111),Z5626,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z2840 127),(R Z6879 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3827,Z7767,(R u90 Z488 90)⟩,⟨(R u90 Z1328 90),Z5029,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2186 u108 108),Z5820,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3049 127),Z7000,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z685,Z4142,Z685,Z685⟩,⟨Z1464,(R Z5163 u102 102),Z1464,Z1464⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z6191,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3244 63),(R (R Z7211 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R (R Z7503 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z889 u26 26),Z4748,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1817,(R Z5360 u86 86),Z1817,Z1817⟩,⟨(R u100 Z2693 100),(R Z6777 u68 68),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3670,(R Z7617 u104 104),(R u79 Z335 79)⟩,⟨Z1085,Z4924,Z1085,Z1085⟩,⟨Z2095,(R Z5686 u126 126),Z2095,Z2095⟩,⟨(R Z2884 u24 24),(R (R Z6903 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z517 15),Z3866,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1349,(R Z5056 u126 126),Z1349,Z1349⟩,⟨(R u44 Z2252 44),(R Z5842 u126 126),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3099,Z7069,Z3099,Z3099⟩⟩,⟨⟨Z711,(R Z4254 u86 86),Z711,Z711⟩,⟨Z1504,(R Z5182 u126 126),Z1504,Z1504⟩,⟨(R u113 Z2533 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z7256,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3539,(R (R Z7522 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z951,Z4781,Z951,Z951⟩,⟨Z1912,(R (R (R Z5389 u86 86) u102 102) u126 126),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3719,(R Z7669 u104 104),(R Z379 u24 24)⟩,⟨Z1171,(R Z4950 u86 86),Z1171,Z1171⟩,⟨Z2135,Z5732,Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z565,Z3907,Z565,Z565⟩,⟨Z1394,(R (R Z5079 u86 86) u102 102),Z1394,Z1394⟩,⟨Z2329,(R (R (R Z5973 u24 24) u68 68) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4366 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5238 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z6555,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,Z7344,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z4470,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5247,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6615,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3555,(R (R Z7528 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z967,(R (R Z4790 u86 86) u102 102),Z967,Z967⟩,⟨(R Z1922 u102 102),(R Z5401 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2757,(R (R Z6811 u68 68) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3730,Z7689,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1181,Z4961,Z1181,Z1181⟩,⟨(R u44 Z2140 44),Z5738,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2955 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u44 Z585 44),(R Z3971 u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1403,(R Z5085 u86 86),Z1403,Z1403⟩,⟨(R Z2345 u111 111),(R Z6023 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3164 127),(R Z7100 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3408,(R (R Z7410 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R Z4602 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5290,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6721 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z249,Z3595,(R (R (R Z7550 u24 24) u88 88) u104 104),Z249⟩,⟨Z998,(R Z4873 u102 102),Z998,Z998⟩,⟨Z1940,Z5491,Z1940,Z1940⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z6844 u68 68),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z3793,Z7720,(R u65 Z452 65)⟩,⟨(R u90 Z1317 90),Z5007,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2168,(R Z5802 u102 102),Z2168,Z2168⟩,⟨Z3005,Z6983,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z646 79),(R Z4060 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1432 90),Z5140,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2381,(R (R Z6114 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3201,Z7190,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R (R Z7491 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4706 u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1783,(R (R Z5326 u86 86) u126 126),Z1783,Z1783⟩,⟨(R Z2673 u36 36),(R Z6746 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3641,Z7586,(R (R Z297 u86 86) u102 102)⟩,⟨Z1065,Z4901,Z1065,Z1065⟩,⟨Z2033,Z5638,Z2033,Z2033⟩,⟨(R u127 Z2850 127),Z6886,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z498,Z3832,(R Z7821 u104 104),Z498⟩,⟨(R u90 Z1333 90),(R Z5035 u126 126),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2192 44),Z5826,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3061 127),(R Z7020 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z692,Z4178,Z692,Z692⟩,⟨Z1481,Z5169,Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6227,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z7220 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3514,(R (R Z7510 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z922,Z4756,Z922,Z922⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R Z5366 u86 86),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108)⟩,⟨(R u49 Z2706 49),(R Z6791 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,Z7630,(R u79 Z346 79)⟩,⟨Z1096,Z4931,Z1096,Z1096⟩,⟨Z2110,(R Z5718 u102 102),Z2110,Z2110⟩,⟨(R Z2907 u88 88),Z6917,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3876,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R Z5064 u102 102),Z1371,Z1371⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R Z5852 u126 126),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3112,Z7078,Z3112,Z3112⟩⟩,⟨⟨Z717,(R Z4282 u86 86),Z717,Z717⟩,⟨Z1515,(R Z5197 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2540 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7292,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7395,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R Z4510 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,(R Z5259 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2576 113),Z6663,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z218,Z3561,(R (R Z7533 u24 24) u88 88),Z218⟩,⟨Z973,(R (R Z4798 u86 86) u126 126),Z973,Z973⟩,⟨Z1928,(R Z5409 u86 86),Z1928,Z1928⟩,⟨Z2768,(R Z6816 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z414 1),Z3739,Z7695,(R u1 Z414 1)⟩,⟨(R Z1257 u26 26),Z4984,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2146,Z5750,Z2146,Z2146⟩,⟨Z2965,Z6960,Z2965,Z2965⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z3986 u86 86),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1413,Z5095,Z1413,Z1413⟩,⟨Z2356,(R (R Z6046 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3182,Z7117,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7432,Z35⟩,⟨(R u112 (R u79 Z788 79) 112),Z4626,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5297 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6728 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z262,Z3614,(R (R Z7556 u24 24) u88 88),Z262⟩,⟨(R (R Z1017 u68 68) u88 88),Z4877,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1944,Z5601,Z1944,Z1944⟩,⟨(R u63 Z2808 63),(R Z6855 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z472,Z3810,Z7730,Z472⟩,⟨(R u90 Z1321 90),(R Z5021 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2172,(R Z5808 u102 102),Z2172,Z2172⟩,⟨(R Z3012 u126 126),Z6989,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4087 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1436 90),Z5146,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6135,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7203 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R (R Z7495 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z864,Z4734,Z864,Z864⟩,⟨(R Z1789 u36 36),(R Z5350 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2683 100),(R Z6753 u68 68),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3647,Z7595,(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),Z4909,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2051 u36 36) u48 48),Z5656,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2862,Z6890,Z2862,Z2862⟩⟩,⟨⟨(R u90 Z502 90),Z3847,Z7852,(R u90 Z502 90)⟩,⟨(R u90 Z1337 90),(R Z5041 u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5831 u126 126),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3071,Z7035,Z3071,Z3071⟩⟩,⟨⟨Z697,Z4206,Z697,Z697⟩,⟨Z1495,Z5173,Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z7236,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z152,Z3524,(R (R Z7514 u24 24) u88 88),Z152⟩,⟨Z934,Z4761,Z934,Z934⟩,⟨Z1885,(R (R Z5372 u86 86) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2731 113),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z357,Z3694,Z7644,Z357⟩,⟨Z1129,(R Z4936 u126 126),Z1129,Z1129⟩,⟨Z2116,(R Z5723 u102 102),Z2116,Z2116⟩,⟨(R (R Z2911 u88 88) u104 104),Z6934,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z545 79),Z3880,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1381,Z5070,Z1381,Z1381⟩,⟨Z2301,Z5860,Z2301,Z2301⟩,⟨(R Z3121 u108 108),(R (R Z7084 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z721,(R Z4306 u86 86),Z721,Z721⟩,⟨(R u90 Z1527 90),(R Z5205 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2544 49),Z6455,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z7296,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R (R Z7401 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R Z4520 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),(R Z5267 u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2595 49),Z6703,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z227 65)⟩,⟨Z980,(R Z4850 u102 102),Z980,Z980⟩,⟨Z1932,(R (R Z5417 u86 86) u126 126),Z1932,Z1932⟩,⟨Z2775,(R Z6833 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3763,Z7704,(R u65 Z434 65)⟩,⟨(R u90 Z1264 90),Z4991,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2150 44),(R Z5790 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2987 u26 26),Z6969,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z620 15),Z4018,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 Z1421 90),Z5125,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2366,Z6071,Z2366,Z2366⟩,⟨Z3191,Z7129,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7438,(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R Z4646 u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1735 u36 36),Z5304,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2652,(R Z6733 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z271,Z3618,(R (R Z7564 u24 24) u88 88),Z271⟩,⟨(R (R Z1022 u68 68) u88 88),Z4883,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2001,(R Z5607 u126 126),Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R (R Z6868 u68 68) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3817,(R Z7752 u104 104),(R Z483 u26 26)⟩,⟨(R u90 Z1325 90),(R Z5026 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2182,(R (R Z5816 u102 102) u126 126),Z2182,Z2182⟩,⟨(R u63 Z3025 63),(R Z6994 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,(R Z4126 u86 86),Z671,Z671⟩,⟨Z1445,(R Z5159 u102 102),Z1445,Z1445⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z6159,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3239 63),(R (R Z7207 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R (R Z7500 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z886 u26 26),Z4743,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 Z1799 100),(R Z5355 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2690 100),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3663,(R Z7612 u104 104),(R u79 Z328 79)⟩,⟨Z1082,Z4915,Z1082,Z1082⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5673 u102 102),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R Z2881 u24 24),Z6898,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,⟨Z1341,(R Z5046 u126 126),Z1341,Z1341⟩,⟨(R Z2241 u111 111),Z5838,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u44 Z3087 44),(R Z7046 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z706,Z4242,Z706,Z706⟩,⟨Z1500,Z5178,Z1500,Z1500⟩,⟨(R u113 Z2529 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z7246,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3531,(R (R Z7519 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z948,(R Z4768 u86 86),Z948,Z948⟩,⟨Z1896,(R (R Z5385 u86 86) u102 102),Z1896,Z1896⟩,⟨(R u113 Z2739 113),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3703,Z7650,(R Z376 u24 24)⟩,⟨(R Z1154 u24 24),(R (R Z4943 u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2131,Z5727,Z2131,Z2131⟩,⟨(R u49 Z2927 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3885,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R Z5075 u86 86),Z1390,Z1390⟩,⟨Z2326,(R Z5955 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3125 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4334 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5219,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2548 49),Z6535,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3323,(R (R Z7310 u24 24) u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R (R Z7405 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R Z4590 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),(R Z5282 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3589,(R (R Z7545 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z990,(R Z4858 u126 126),Z990,Z990⟩,⟨Z1936,(R Z5474 u102 102),Z1936,Z1936⟩,⟨Z2779,(R Z6838 u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R Z7714 u104 104),(R u65 Z446 65)⟩,⟨Z1280,(R Z5003 u102 102),Z1280,Z1280⟩,⟨Z2154,(R Z5796 u102 102),Z2154,Z2154⟩,⟨(R Z2991 u26 26),Z6978,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z631 15),Z4038,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1428,Z5135,Z1428,Z1428⟩,⟨(R Z2372 u48 48),Z6091,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3197,(R (R Z7174 u24 24) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z7445,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4682,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1754 100),(R Z5311 u126 126),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2668 u36 36),(R Z6738 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z284,Z3633,(R Z7581 u104 104),Z284⟩,⟨Z1046,Z4889,Z1046,Z1046⟩,⟨(R (R Z2025 u104 104) u111 111),Z5630,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z2841 127),(R Z6881 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z489,Z3828,Z7768,Z489⟩,⟨(R u90 Z1329 90),Z5030,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2187,Z5821,Z2187,Z2187⟩,⟨(R u127 Z3050 127),(R Z7009 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,Z4146,Z688,Z688⟩,⟨Z1468,(R (R Z5164 u102 102) u126 126),Z1468,Z1468⟩,⟨(R u49 Z2509 49),Z6195,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R (R Z7212 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R (R Z7504 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u90 Z904 90),Z4749,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u100 Z1847 100),(R Z5361 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2695,(R Z6778 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3677,Z7621,(R u79 Z340 79)⟩,⟨Z1086,Z4925,Z1086,Z1086⟩,⟨Z2096,Z5690,Z2096,Z2096⟩,⟨(R Z2885 u24 24),Z6906,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3868,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1355,(R Z5057 u86 86),Z1355,Z1355⟩,⟨(R u44 Z2258 44),Z5844,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3101,Z7071,Z3101,Z3101⟩⟩,⟨⟨Z712,(R Z4262 u86 86),Z712,Z712⟩,⟨Z1508,(R Z5186 u126 126),Z1508,Z1508⟩,⟨(R u113 Z2534 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7265 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3540,(R (R Z7523 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z952,Z4782,Z952,Z952⟩,⟨Z1917,(R Z5395 u86 86),Z1917,Z1917⟩,⟨Z2750,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3725,(R Z7671 u104 104),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1176 u88 88),(R (R Z4951 u86 86) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨(R u113 Z2946 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z568,(R Z3911 u86 86),Z568,Z568⟩,⟨Z1399,(R Z5080 u86 86),Z1399,Z1399⟩,⟨Z2330,(R Z5991 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3137 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4422,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5240,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z6559,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,(R (R Z7317 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7350,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4478 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,Z5255,Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z6619,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3557,(R (R Z7529 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z969,(R Z4792 u86 86),Z969,Z969⟩,⟨Z1925,(R (R Z5402 u86 86) u126 126),Z1925,Z1925⟩,⟨Z2764,(R Z6812 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z406,Z3732,(R Z7690 u104 104),Z406⟩,⟨Z1235,Z4979,Z1235,Z1235⟩,⟨Z2142,Z5740,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z586,Z3974,Z586,Z586⟩,⟨Z1404,(R Z5086 u86 86),Z1404,Z1404⟩,⟨(R Z2347 u111 111),Z6031,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3165 127),Z7108,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z7411,(R u65 Z29 65)⟩,⟨(R u79 Z785 79),(R Z4610 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5292,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6723 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z256,Z3598,(R (R (R Z7551 u24 24) u88 88) u104 104),Z256⟩,⟨Z1000,(R Z4874 u102 102),Z1000,Z1000⟩,⟨Z1941,Z5492,Z1941,Z1941⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z6846 u68 68),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z455,Z3794,Z7722,Z455⟩,⟨(R u90 Z1318 90),Z5009,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2169,(R Z5804 u102 102),Z2169,Z2169⟩,⟨(R u90 Z3006 90),(R Z6985 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4074,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1433 90),Z5141,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2387 112),Z6119,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3202,Z7191,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R (R Z7492 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4726 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5341 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2678,(R Z6747 u68 68),Z2678,Z2678⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3642,(R Z7590 u104 104),(R (R Z298 u86 86) u102 102)⟩,⟨Z1069,(R Z4903 u126 126),Z1069,Z1069⟩,⟨Z2034,Z5650,Z2034,Z2034⟩,⟨(R u127 Z2852 127),(R (R Z6887 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3842,(R Z7832 u104 104),(R u90 Z499 90)⟩,⟨(R u90 Z1334 90),Z5036,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2215,(R Z5827 u126 126),Z2215,Z2215⟩,⟨(R u127 Z3062 127),(R Z7021 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,(R Z4186 u126 126),Z694,Z694⟩,⟨Z1490,Z5170,Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z6255,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z7223,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3517,(R (R Z7511 u24 24) u88 88),(R Z139 u68 68)⟩,⟨Z924,Z4757,Z924,Z924⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R Z5367 u86 86),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R Z6792 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z349,Z3690,Z7633,Z349⟩,⟨(R Z1097 u24 24),Z4932,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2112,(R Z5719 u102 102),Z2112,Z2112⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6918 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z539 79),Z3877,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,Z5066,Z1375,Z1375⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z5854,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3115,Z7079,Z3115,Z3115⟩⟩,⟨⟨Z718,(R Z4290 u86 86),Z718,Z718⟩,⟨Z1516,(R (R Z5199 u86 86) u102 102),Z1516,Z1516⟩,⟨Z2541,(R (R Z6399 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R (R Z7398 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R Z4517 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),Z5261,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2577 113),Z6667,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R (R Z7536 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z974,Z4806,Z974,Z974⟩,⟨Z1929,(R (R Z5411 u86 86) u126 126),Z1929,Z1929⟩,⟨Z2769,(R Z6817 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z415 1),Z3741,Z7696,(R u1 Z415 1)⟩,⟨(R Z1259 u26 26),Z4986,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2147 44),(R Z5751 u126 126),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2976,Z6965,Z2976,Z2976⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4002,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1414,Z5115,Z1414,Z1414⟩,⟨Z2357,Z6051,Z2357,Z2357⟩,⟨Z3183,Z7118,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,Z7434,(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4630,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1712,Z5300,Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6729 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z263,Z3615,(R (R Z7561 u24 24) u88 88),Z263⟩,⟨(R (R Z1019 u68 68) u88 88),Z4878,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1949,Z5603,Z1949,Z1949⟩,⟨(R u63 Z2811 63),(R Z6861 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3811,(R Z7741 u104 104),(R Z480 u26 26)⟩,⟨(R u90 Z1322 90),(R Z5022 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2179,(R Z5809 u102 102),Z2179,Z2179⟩,⟨Z3018,Z6990,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),Z4090,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1437,(R Z5147 u126 126),Z1437,Z1437⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6139,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7204 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3488,(R (R Z7497 u24 24) u88 88),(R Z87 u68 68)⟩,⟨Z876,(R Z4735 u86 86),Z876,Z876⟩,⟨(R u100 Z1796 100),(R (R Z5351 u86 86) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2685 100),(R Z6754 u68 68),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3649,(R Z7598 u104 104),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),Z4910,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2052 u36 36) u48 48),Z5660,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2865,Z6891,Z2865,Z2865⟩⟩,⟨⟨Z503,Z3848,Z503,Z503⟩,⟨(R u90 Z1338 90),Z5042,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2237 u108 108) u111 111),Z5835,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u44 Z3074 44),Z7036,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z702,Z4210,Z702,Z702⟩,⟨Z1496,Z5175,Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7238,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z153,Z3525,(R (R (R Z7515 u24 24) u88 88) u104 104),Z153⟩,⟨Z935,Z4762,Z935,Z935⟩,⟨Z1886,(R (R Z5382 u86 86) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2732 113),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z360,Z3696,(R Z7645 u104 104),Z360⟩,⟨Z1141,(R Z4939 u86 86),Z1141,Z1141⟩,⟨Z2121,(R (R Z5724 u102 102) u126 126),Z2121,Z2121⟩,⟨Z2912,Z6935,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z550 79),Z3881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,Z5071,Z1382,Z1382⟩,⟨Z2316,(R Z5861 u126 126),Z2316,Z2316⟩,⟨(R Z3122 u108 108),(R (R Z7085 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z722,(R Z4308 u86 86),Z722,Z722⟩,⟨Z1529,(R Z5206 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2545 49),Z6487,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R (R Z7307 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R (R Z7402 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z4522,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1654 u88 88),(R Z5277 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2596 49),(R Z6713 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R (R Z7542 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z984,Z4852,Z984,Z984⟩,⟨Z1933,Z5436,Z1933,Z1933⟩,⟨Z2776,(R Z6835 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z437 65),Z3765,(R Z7705 u104 104),(R u65 Z437 65)⟩,⟨(R u90 Z1265 90),(R Z4993 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2151 44),(R Z5791 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2988 u26 26),Z6972,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z4022,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1422 90),Z5127,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2367,(R Z6075 u104 104),Z2367,Z2367⟩,⟨Z3194,Z7131,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,Z7440,(R u1 Z40 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4650,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1736 u36 36),Z5305,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2654,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2654,Z2654⟩⟩,⟨⟨Z272,Z3619,(R (R Z7565 u24 24) u88 88),Z272⟩,⟨Z1023,Z4886,Z1023,Z1023⟩,⟨Z2002,(R Z5618 u102 102),Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R Z6872 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3823,(R Z7753 u104 104),(R Z484 u26 26)⟩,⟨(R u90 Z1326 90),(R Z5027 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2183 u108 108),Z5817,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),Z6998,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z676,(R Z4127 u86 86),Z676,Z676⟩,⟨Z1447,(R Z5160 u102 102),Z1447,Z1447⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6163,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3241 63),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R (R Z7501 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z887,Z4744,Z887,Z887⟩,⟨(R u100 Z1800 100),(R Z5356 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2691,(R Z6766 u68 68),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z331 79),Z3665,(R Z7614 u104 104),(R u79 Z331 79)⟩,⟨Z1083,(R Z4920 u126 126),Z1083,Z1083⟩,⟨Z2083,(R Z5677 u102 102),Z2083,Z2083⟩,⟨(R Z2882 u24 24),Z6899,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨Z1343,Z5054,Z1343,Z1343⟩,⟨(R u44 Z2245 44),Z5840,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3091 44),(R (R Z7054 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z708,Z4243,Z708,Z708⟩,⟨Z1502,Z5180,Z1502,Z1502⟩,⟨(R u113 Z2530 113),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z7247,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3536,(R (R Z7520 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z949,(R Z4775 u102 102),Z949,Z949⟩,⟨Z1897,(R (R Z5387 u86 86) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3704,Z7651,(R Z377 u24 24)⟩,⟨Z1167,(R Z4944 u86 86),Z1167,Z1167⟩,⟨Z2133,Z5730,Z2133,Z2133⟩,⟨(R u49 Z2932 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3886,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,(R Z5076 u86 86),Z1392,Z1392⟩,⟨Z2327,(R Z5959 u68 68),Z2327,Z2327⟩,⟨(R u63 Z3126 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4342,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5220,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6539,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R (R Z7311 u24 24) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R (R Z7407 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4594 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5283 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2619,(R Z6718 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z239 65),Z3591,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z239 65)⟩,⟨(R Z992 u24 24),(R Z4868 u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1937,Z5481,Z1937,Z1937⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6840 u68 68),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z3787,(R Z7715 u104 104),(R u65 Z447 65)⟩,⟨Z1287,Z5004,Z1287,Z1287⟩,⟨Z2155,(R Z5799 u102 102),Z2155,Z2155⟩,⟨Z2994,Z6979,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z632 15),(R Z4046 u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1429,Z5136,Z1429,Z1429⟩,⟨(R Z2374 u48 48),Z6095,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3198,Z7177,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z7472 u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4686,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5312 u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2670 u36 36),(R (R Z6741 u68 68) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3635,Z7582,(R Z294 u86 86)⟩,⟨Z1048,Z4891,Z1048,Z1048⟩,⟨(R (R Z2027 u104 104) u111 111),Z5635,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z2846 127),(R Z6882 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3829,(R Z7800 u104 104),(R u90 Z491 90)⟩,⟨(R u90 Z1330 90),Z5031,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2188 u108 108),(R Z5822 u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3051 127),Z7014,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,(R Z4154 u102 102),Z689,Z689⟩,⟨Z1470,Z5165,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6203,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u65 Z127 65)⟩,⟨(R u90 Z905 90),(R Z4750 u126 126),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R (R Z5362 u86 86) u126 126),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108)⟩,⟨Z2700,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3680,Z7627,(R u79 Z341 79)⟩,⟨Z1093,Z4926,Z1093,Z1093⟩,⟨Z2104,(R Z5692 u126 126),Z2104,Z2104⟩,⟨Z2886,Z6907,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z519 15),Z3873,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1364,Z5060,Z1364,Z1364⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z5846 u126 126),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3106,Z7072,Z3106,Z3106⟩⟩,⟨⟨Z714,(R Z4266 u86 86),Z714,Z714⟩,⟨Z1509,(R Z5192 u126 126),Z1509,Z1509⟩,⟨(R u113 Z2536 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),(R Z7272 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z194,Z3542,(R (R (R Z7524 u24 24) u88 88) u104 104),Z194⟩,⟨Z964,(R Z4786 u86 86),Z964,Z964⟩,⟨(R Z1918 u102 102),(R (R Z5396 u86 86) u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R Z6807 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3726,Z7677,(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1177 u88 88),Z4954,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2137 44),Z5735,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2947 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z579,Z3927,Z579,Z579⟩,⟨Z1400,(R Z5081 u86 86),Z1400,Z1400⟩,⟨(R Z2342 u111 111),(R Z5999 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3140 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4426,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5244,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6563,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R (R Z7318 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z7351,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z4482,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),Z5256,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2574 113),Z6623,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3559,(R (R Z7530 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z970,(R Z4796 u86 86),Z970,Z970⟩,⟨Z1926,(R Z5405 u86 86),Z1926,Z1926⟩,⟨Z2765,(R Z6814 u68 68),Z2765,Z2765⟩⟩,⟨⟨(R u1 Z408 1),Z3735,Z7691,(R u1 Z408 1)⟩,⟨Z1247,Z4980,Z1247,Z1247⟩,⟨Z2144,Z5741,Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3978,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1411,(R (R Z5087 u86 86) u126 126),Z1411,Z1411⟩,⟨Z2348,Z6035,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z7112,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R Z7416 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R (R Z4618 u102 102) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5295,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6724 u68 68) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z258,Z3602,(R (R Z7554 u24 24) u88 88),Z258⟩,⟨Z1005,(R (R Z4875 u102 102) u126 126),Z1005,Z1005⟩,⟨Z1942,(R Z5493 u126 126),Z1942,Z1942⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R Z6847 u68 68),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z459,Z3797,Z7727,Z459⟩,⟨(R u90 Z1319 90),Z5010,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2170,(R Z5805 u102 102),Z2170,Z2170⟩,⟨(R u90 Z3007 90),Z6986,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4085 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1434 90),Z5143,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R (R Z2399 u102 102) u126 126),Z6123,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3203,Z7200,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R (R Z7493 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4730 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),(R (R Z5343 u86 86) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6749 u68 68),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3644,Z7593,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),Z4904,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,(R Z5654 u102 102),Z2040,Z2040⟩,⟨Z2855,Z6888,Z2855,Z2855⟩⟩,⟨⟨Z500,Z3843,Z7849,Z500⟩,⟨(R u90 Z1335 90),Z5039,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2229,Z5829,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7024,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,(R Z4190 u86 86),Z695,Z695⟩,⟨Z1491,(R Z5171 u126 126),Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6319,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z7227,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z146,Z3521,(R (R Z7512 u24 24) u88 88),Z146⟩,⟨Z925,(R Z4759 u102 102),Z925,Z925⟩,⟨Z1871,(R Z5370 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3691,Z7637,Z353⟩,⟨(R Z1100 u24 24),Z4934,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2113,(R Z5720 u102 102),Z2113,Z2113⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6932 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z543 79),Z3878,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,Z5067,Z1376,Z1376⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨(R Z3118 u108 108),(R (R Z7082 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z719,(R Z4294 u86 86),Z719,Z719⟩,⟨Z1520,(R Z5201 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z6411,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7294,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,(R (R Z7399 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4518 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),Z5265,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2593,Z6691,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z225 65),Z3575,(R (R Z7537 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z978,Z4831,Z978,Z978⟩,⟨Z1930,(R Z5415 u86 86),Z1930,Z1930⟩,⟨Z2773,(R Z6827 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z426 1),Z3746,(R Z7698 u104 104),(R u1 Z426 1)⟩,⟨(R Z1260 u26 26),Z4988,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2148 44),(R Z5752 u126 126),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2977,Z6967,Z2977,Z2977⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4006,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R Z1418 u26 26),(R Z5118 u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2358,Z6063,Z2358,Z2358⟩,⟨Z3186,Z7126,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z7435,(R u1 Z37 1)⟩,⟨(R u79 Z790 79),Z4638,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1733 u36 36),Z5301,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6730 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z267,Z3616,(R (R Z7562 u24 24) u88 88),Z267⟩,⟨(R Z1020 u68 68),Z4881,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z1977,Z5605,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6862 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z481,Z3813,Z7746,Z481⟩,⟨(R u90 Z1323 90),(R Z5023 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2180,(R Z5814 u102 102),Z2180,Z2180⟩,⟨(R u63 Z3019 63),Z6991,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4118 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1438,(R Z5157 u102 102),Z1438,Z1438⟩,⟨(R u112 Z2496 112),Z6147,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u63 Z3237 63),(R (R Z7205 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R (R Z7498 u24 24) u88 88),Z88⟩,⟨Z877,Z4740,Z877,Z877⟩,⟨(R u100 Z1797 100),(R Z5352 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2687 100),(R (R Z6757 u68 68) u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3651,(R Z7605 u104 104),(R u15 Z309 15)⟩,⟨Z1075,(R Z4912 u102 102),Z1075,Z1075⟩,⟨(R Z2053 u36 36),Z5661,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2871,Z6893,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z504 90),Z3849,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1339 90),Z5044,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5836 u126 126),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u44 Z3085 44),(R (R Z7039 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z704,Z4230,Z704,Z704⟩,⟨Z1497,Z5176,Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R Z7241 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3527,(R (R Z7516 u24 24) u88 88),Z158⟩,⟨Z940,Z4766,Z940,Z940⟩,⟨Z1892,(R (R Z5383 u86 86) u102 102),Z1892,Z1892⟩,⟨(R u113 Z2733 113),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z366,Z3697,Z7646,Z366⟩,⟨Z1142,(R Z4940 u86 86),Z1142,Z1142⟩,⟨Z2122,Z5725,Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R Z6939 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3883,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,(R Z5072 u126 126),Z1388,Z1388⟩,⟨Z2318,(R Z5862 u126 126),Z2318,Z2318⟩,⟨(R Z3123 u108 108),(R (R Z7086 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z723,(R (R Z4310 u86 86) u126 126),Z723,Z723⟩,⟨(R u90 Z1532 90),(R (R Z5207 u86 86) u126 126),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2546 49),Z6495,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R (R Z7308 u24 24) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R (R Z7403 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z758,Z4542,Z758,Z758⟩,⟨Z1655,(R Z5278 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2597 49),(R Z6714 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R (R Z7543 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z985,Z4853,Z985,Z985⟩,⟨Z1934,(R Z5455 u102 102),Z1934,Z1934⟩,⟨Z2777,(R Z6836 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z3767,Z7710,(R u65 Z440 65)⟩,⟨(R u90 Z1267 90),Z4995,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2152 44),(R Z5794 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2989 u26 26),Z6974,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4024,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1423 90),(R Z5129 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2368,Z6079,Z2368,Z2368⟩,⟨Z3195,Z7135,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z7441,(R u1 Z41 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4662,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1737,(R Z5306 u126 126),Z1737,Z1737⟩,⟨Z2658,(R Z6735 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z273,Z3620,(R (R Z7566 u24 24) u88 88),Z273⟩,⟨Z1025,Z4887,Z1025,Z1025⟩,⟨Z2016,(R Z5623 u102 102),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R Z6873 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3826,Z7766,(R Z485 u26 26)⟩,⟨(R u90 Z1327 90),(R (R Z5028 u102 102) u126 126),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2185 u108 108),Z5818,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3045 127),Z6999,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z677,Z4138,Z677,Z677⟩,⟨Z1452,(R Z5162 u102 102),Z1452,Z1452⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z6178 u24 24) u88 88),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3242 63),(R (R Z7209 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R (R Z7502 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z888 u26 26),Z4745,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1808,(R Z5357 u86 86),Z1808,Z1808⟩,⟨(R u100 Z2692 100),(R Z6768 u68 68),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3668,(R Z7615 u104 104),(R u79 Z334 79)⟩,⟨Z1084,(R Z4921 u86 86),Z1084,Z1084⟩,⟨Z2084,(R (R Z5679 u102 102) u126 126),Z2084,Z2084⟩,⟨(R Z2883 u24 24),Z6902,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z513 15),Z3864,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1344,(R Z5055 u126 126),Z1344,Z1344⟩,⟨(R u44 Z2246 44),Z5841,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3093,(R (R Z7068 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z710,(R Z4250 u126 126),Z710,Z710⟩,⟨Z1503,Z5181,Z1503,Z1503⟩,⟨(R u113 Z2531 113),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z7255,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3538,(R (R Z7521 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z950,Z4777,Z950,Z950⟩,⟨Z1911,(R (R Z5388 u86 86) u102 102),Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3706,(R Z7660 u104 104),(R Z378 u24 24)⟩,⟨Z1168,(R Z4949 u86 86),Z1168,Z1168⟩,⟨Z2134,(R Z5731 u126 126),Z2134,Z2134⟩,⟨(R u113 Z2940 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z562,Z3903,Z562,Z562⟩,⟨Z1393,(R Z5077 u86 86),Z1393,Z1393⟩,⟨Z2328,(R Z5963 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4358,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5236,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z6547,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R (R Z7312 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R (R Z7408 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z4596 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5284 u102 102) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6719 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z244,Z3593,(R (R (R Z7548 u24 24) u88 88) u104 104),Z244⟩,⟨(R Z995 u24 24),(R Z4869 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1938,Z5488,Z1938,Z1938⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z6841 u68 68) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z3791,(R Z7716 u104 104),(R u65 Z449 65)⟩,⟨(R u90 Z1315 90),Z5005,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2156,(R Z5800 u102 102),Z2156,Z2156⟩,⟨(R u90 Z2995 90),Z6980,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4054,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1430,(R Z5137 u126 126),Z1430,Z1430⟩,⟨(R u112 Z2375 112),Z6103,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3199,Z7186,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R (R Z7489 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4690 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,(R (R Z5318 u86 86) u102 102),Z1765,Z1765⟩,⟨(R Z2671 u36 36),(R Z6742 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z295 u102 102),Z3637,Z7584,(R Z295 u102 102)⟩,⟨Z1063,Z4892,Z1063,Z1063⟩,⟨(R (R Z2028 u104 104) u111 111),Z5636,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z2847 127),(R Z6883 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3830,(R Z7801 u104 104),(R u90 Z495 90)⟩,⟨(R u90 Z1331 90),Z5033,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2189,Z5823,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z7015,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z6211,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3510,(R (R Z7506 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z913 u86 86),Z4751,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R Z5364 u86 86) u102 102),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u49 Z2701 49),(R Z6783 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3682,Z7628,(R u79 Z343 79)⟩,⟨Z1094,(R Z4928 u102 102),Z1094,Z1094⟩,⟨Z2107,Z5693,Z2107,Z2107⟩,⟨Z2896,Z6914,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z524 15),Z3874,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1366,Z5061,Z1366,Z1366⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z5850,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3108,(R Z7075 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z715,(R Z4270 u86 86),Z715,Z715⟩,⟨Z1510,(R Z5193 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7274 u104 104),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3543,(R (R Z7525 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z965,(R Z4787 u86 86),Z965,Z965⟩,⟨(R Z1919 u102 102),(R Z5397 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2755,(R Z6808 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3727,Z7685,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R Z1179 u88 88),(R Z4957 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2138 44),Z5736,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2952 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u44 Z580 44),Z3931,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1401,(R Z5082 u86 86),Z1401,Z1401⟩,⟨(R Z2343 u111 111),(R Z6007 u68 68),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3162 127),Z7097,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4450,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5245,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6579,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R (R Z7319 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32112 ok32112)
