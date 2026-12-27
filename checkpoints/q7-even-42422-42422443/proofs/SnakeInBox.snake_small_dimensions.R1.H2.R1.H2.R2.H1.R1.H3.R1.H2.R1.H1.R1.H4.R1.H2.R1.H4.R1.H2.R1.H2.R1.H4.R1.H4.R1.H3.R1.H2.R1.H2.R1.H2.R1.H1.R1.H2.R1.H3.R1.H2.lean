import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s30493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 33538124898317) (lf 94563637493788) (lf 33538124898317) (lf 33538124898317)) (node (lf 1549291054346977364) (lf 122609103093823) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880247) (lf 7231889365801174908940) (lf 16577880247) (lf 16577880247))) (node (node (lf 24740957921293) (lf 123156241842204) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524816023593) (lf 9150368779262130241576) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 111057050353700) (lf 942183) (lf 942183)) (node (lf 141304224653533) (lf 972880879511109668) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 11543412780) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 16376389748) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 14496235576) (lf 3350935) (lf 3350935))) (node (node (lf 10773096719422698307588) (lf 1080987066810892384) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16040714439) (lf 131954281152576) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 1004423677276291154) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 990910671452045368) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 129754989961356) (lf 1008908577555300380) (lf 129754989961356) (lf 129754989961356)) (node (lf 120410684874907) (lf 882810539452432392) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943320) (lf 127552744914956) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154239495) (lf 819749701120606252) (lf 3154239495) (lf 3154239495)) (node (lf 138001260044443) (lf 8043645199630836695080) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 122606687027238) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 1099005860212703268) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 1135012670153392192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 100067235512366) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 122610042732600) (lf 16846266603) (lf 16846266603)) (node (lf 3522833) (lf 118760409858116) (lf 3522833) (lf 3522833))) (node (node (lf 127005875364007) (lf 7084306408210998558736) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033483997203) (lf 131955220676686) (lf 50033483997203) (lf 50033483997203)) (node (lf 17248952557) (lf 630578718380752904) (lf 17248952557) (lf 17248952557)) (node (lf 3244363) (lf 9003056046445689634876) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355901063) (lf 756694357259911184) (lf 13355901063) (lf 13355901063)) (node (lf 32439284424723) (lf 1008919572671741980) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555767837) (lf 122604942032908) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 8707854071681992327180) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 1135001675037114412) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723570745373) (lf 1116985074618368040) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 1004410480452206634) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 990883183661088806) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 16912449603) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 9298276001523035996206) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429734148749317144620) (lf 1004411581708681284) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326245) (lf 134154512400466) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999397) (lf 8265006115321614434320) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995625029) (lf 136354072559706) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 120955406614536) (lf 16846315699) (lf 16846315699)) (node (lf 3277145) (lf 9003074066341757288518) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2885787659) (lf 92369915805724) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 7084324435803647606824) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 1062926485121916940) (lf 1827031) (lf 1827031)) (node (lf 68727732019293) (lf 11945787428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3691175943) (lf 963877534855512118) (lf 3691175943) (lf 3691175943)) (node (lf 1581247) (lf 7084369473998944649260) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 14966931530) (lf 16040911015) (lf 16040911015)) (node (lf 17249018097) (lf 8117414162626811232298) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830161) (lf 131952334995540) (lf 6509830161) (lf 6509830161)) (node (lf 14832722061) (lf 105565599039546) (lf 14832722061) (lf 14832722061)) (node (lf 15906676909) (lf 1004421477447696454) (lf 15906676909) (lf 15906676909)) (node (lf 3162419) (lf 9002956961756329164850) (lf 3162419) (lf 3162419))) (node (node (lf 129204361732267) (lf 9298167898639304491024) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804250415315) (lf 9298167932724164952142) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549875) (lf 76969572335628) (lf 16980549875) (lf 16980549875)) (lf 3228003)))) (node (node (node (node (lf 548869) (lf 3178869) (lf 548869) (lf 548869)) (node (lf 59927477723173) (lf 864786790262095900) (lf 59927477723173) (lf 59927477723173)) (node (lf 16711950553) (lf 105012487553032) (lf 16711950553) (lf 16711950553)) (node (lf 9150697582724241866934) (lf 8560054939110678544396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887652997285959254020) (lf 138549404860444) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 67624059232299) (lf 8264961092519480180776) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 118753631862820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104127525053) (lf 990899676335603748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959644179) (lf 1135009371618508858) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 136350985551916) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 1004423675128807474) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293449) (lf 16375513144) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923200854310916) (lf 1135030264486920288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1974479) (lf 1008911876090396736) (lf 1974479) (lf 1974479)) (node (lf 62129856946281) (lf 1004423677678944344) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 1098999263142838328) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 1008911876090232860) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191345281055680184474) (lf 909801897895477256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554777) (lf 1044912086343680012) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956871) (lf 11544059948) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150619963546) (lf 113260972589096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 909818390569893926) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 765703199876530214) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 14362894422) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 105564793733166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 127550328922168) (lf 16040943787) (lf 16040943787)) (node (lf 3473693) (lf 134153572876356) (lf 3473693) (lf 3473693))) (node (node (lf 8486322024707362447522) (lf 8855193839290336739344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438002440724053245970) (lf 14630469716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 990866690986508296) (lf 7852679251) (lf 7852679251)) (node (lf 3359055) (lf 8117513256112264724548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541129293829) (lf 864780748316999696) (lf 22541129293829) (lf 22541129293829)) (node (lf 16308953267) (lf 136347495596060) (lf 16308953267) (lf 16308953267)) (node (lf 15101305051) (lf 12818939916) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 11140382756) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 11678277678) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12685107373) (lf 9150566937645734903848) (lf 12685107373) (lf 12685107373)) (node (lf 16443547845) (lf 14966734898) (lf 16443547845) (lf 16443547845)) (node (lf 8658067553) (lf 107763548586026) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 963883583041880142) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 8265006136212335362102) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 1004418178778546244) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326247) (lf 134154915053656) (lf 3326247) (lf 3326247))) (node (node (lf 11342758024) (lf 131951059927056) (lf 11342758024) (lf 11342758024)) (node (lf 64327672078421) (lf 138553498501216) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415253) (lf 990866690986672136) (lf 68727329415253) (lf 68727329415253)) (node (lf 3178845) (lf 9003074068540780544074) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10403029131) (lf 107214597963804) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 7895981175048344272936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12986944728738600517664) (lf 778276) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68727329235005) (lf 13288128548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1761431) (lf 1080963977066709046) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 9150404810258172526636) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 14496292952) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952513) (lf 8707854088174666743850) (lf 17248952513) (lf 17248952513))) (node (node (lf 1843361) (lf 138551552344148) (lf 1843361) (lf 1843361)) (node (lf 1941725) (lf 131953878499386) (lf 1941725) (lf 1941725)) (node (lf 7584211047) (lf 1099000917913403462) (lf 7584211047) (lf 7584211047)) (node (lf 3424567) (lf 1098981670956531768) (lf 3424567) (lf 3424567))) (node (node (lf 102816082649227) (lf 864783491727163420) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116066455) (lf 1080983764853276756) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 909804095509135372) (lf 16980549861) (lf 16980549861)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 1116988373152940060) (lf 103915460059277) (lf 103915460059277)) (node (lf 67626206978131) (lf 860280996443275272) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528440295513) (lf 9395699724) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 94567664820362) (lf 864783498371137576) (lf 94567664820362) (lf 94567664820362)) (node (lf 94905178124558541550665754) (lf 102265856147496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 127556167467044) (lf 1876163) (lf 1876163)) (node (lf 9445872513899808129212) (lf 1098987168514752548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 13087801408) (lf 14698111115) (lf 14698111115)) (node (lf 1459221260487139394) (lf 1008900880974118956) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925227) (lf 107758515421240) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 118759872987196) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1135039060579942512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1843345) (lf 8855446067257749012544) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723052) (lf 1098997064119550015) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342661) (lf 7969876248729490063420) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 14362001436) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 1004421473286946824) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 8117450174931155845132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13892706443) (lf 107213927120940) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026781) (lf 123156577386536) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 1004423674323501094) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 107763280150566) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 15033983072) (lf 778267) (lf 778267)) (node (lf 963883583311200390) (lf 11677630510) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234301610) (lf 882808887433527356) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408159) (lf 129755660517446) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 94567664025616) (lf 1384489) (lf 1384489)) (node (lf 1089990970954113218) (lf 16912449620) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 8560036922513145774088) (lf 7718199347) (lf 7718199347)) (node (lf 3227987) (lf 8707836088069808390212) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1188972292462395396) (lf 89619862028304) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16443220147) (lf 1135026961187029020) (lf 16443220147) (lf 16443220147)) (node (lf 138553499295962) (lf 882782499154460684) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980598971) (lf 882798990016725028) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805715081) (lf 1008913530592428078) (lf 10805715081) (lf 10805715081)) (node (lf 16980123837) (lf 9150666016837537234984) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 14966816828) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 118758665027626) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 1080977171206242382) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 119858981978166) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726061) (lf 1004423676336767044) (lf 15906726061) (lf 15906726061)) (node (lf 3326251) (lf 129757942218856) (lf 3326251) (lf 3326251))) (node (node (lf 15570641032) (lf 1008885487811330064) (lf 15570641032) (lf 15570641032)) (node (lf 12544308438262711230532) (lf 963883575726997582) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 112434676557187077582389332) (lf 8117450172732132589576) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3375457) (lf 9003002015344788996178) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624270987) (lf 1335324) (lf 13624270987) (lf 13624270987)) (node (lf 855784546461073558) (lf 9150359772062875484200) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305049) (lf 6375800868) (lf 15101305049) (lf 15101305049)) (node (lf 114852675792889672121417788) (lf 14764703780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237129) (lf 13087752250) (lf 1237129) (lf 1237129)) (node (lf 11806492703664705601568) (lf 8264979109117012951084) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 14967079004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3187075) (lf 107764085456946) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 1135024764781297750) (lf 1335331) (lf 1335331)) (node (lf 14832672909) (lf 8265069188806141919290) (lf 14832672909) (lf 14832672909)) (node (lf 7449927759) (lf 990902975072010314) (lf 7449927759) (lf 7449927759)) (node (lf 3473723) (lf 1098986069003108408) (lf 3473723) (lf 3473723))) (node (node (lf 8633913991695816810658) (lf 981877083783626780) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798002144061472918) (lf 1117015860944044116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 1044912086343516172) (lf 8121147447) (lf 8121147447)) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 129754989961386) (lf 1080963973643681820) (lf 129754989961386) (lf 129754989961386)) (node (lf 121510733439179) (lf 105012487716872) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077785) (lf 111060070252556) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154255887) (lf 1008898686447255592) (lf 3154255887) (lf 3154255887)) (node (lf 103916399583387) (lf 9297996775047603634216) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 134155384815652) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 1098997064119549988) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 981890282822516800) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 8265123224305089069100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 122609103093816) (lf 7315742763) (lf 7315742763)) (node (lf 3408145) (lf 134153036005436) (lf 3408145) (lf 3408145))) (node (node (lf 127005338443943) (lf 9663905808) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728595) (lf 13825114190) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 1098999263142838335) (lf 16175194349) (lf 16175194349)) (node (lf 3293511) (lf 9002956967253887303740) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 89619861889040) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 16643981340) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718605909) (lf 1062954524547579912) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284696) (lf 7969939272735994298380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7600842263877932630150) (lf 1008913530458210348) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860061) (lf 927833887852838952) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 14966669354) (lf 7852564549) (lf 7852564549)) (node (lf 2023647) (lf 120957419880486) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 16107724912) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 136351119769646) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 1004418178241675324) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195173) (lf 134153975529546) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174537) (lf 9150368766067990708240) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970954113218) (lf 136353804124246) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 103363220307976) (lf 16443662515) (lf 16443662515)) (node (lf 3408215) (lf 9003074065242245660740) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11342520455) (lf 1008895936393117712) (lf 11342520455) (lf 11342520455)) (node (lf 1499191) (lf 1135043453861691420) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 972854491702034444) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 990885382684229668) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570256915) (lf 12215148598) (lf 5570256915) (lf 5570256915)) (node (lf 532543) (lf 95669054717996) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 14966882372) (lf 16577798375) (lf 16577798375)) (node (lf 17249050873) (lf 134151828045866) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830097) (lf 117660831105108) (lf 2214830097) (lf 2214830097)) (node (lf 1941707) (lf 138550679928886) (lf 1941707) (lf 1941707)) (node (lf 139104396091565) (lf 1099000917779185732) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408175) (lf 7748479285549995622450) (lf 3408175) (lf 3408175))) (node (node (lf 90068884478223274941366282) (lf 9150548910053085855760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426780905495) (lf 8043744299713359953998) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798484) (lf 9003001974662858768392) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3490145) (lf 9003074076237361938520) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7453250302387237781643) (lf 10939432988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 7600842277067709333544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 107758515421220) (lf 843877) (lf 843877)) (node (lf 139105067180253) (lf 120952453529636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1777825) (lf 963872585778118714) (lf 1777825) (lf 1777825)) (node (lf 1153027620231151776) (lf 8265006130714777223212) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789404841) (lf 15838576735) (lf 132506789404841) (lf 132506789404841)) (node (lf 3285391) (lf 13153894456) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 1080983768276009050) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 12885590080) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 1062972121162809418) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 1098989367538040888) (lf 3375425) (lf 3375425))) (node (node (lf 1417261) (lf 1134999473395925020) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 9298167937122211463254) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 747674507715854348) (lf 16712130791) (lf 16712130791)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 59927477723179) (lf 1008900880973791260) (lf 59927477723179) (lf 59927477723179)) (node (lf 136904298930391) (lf 860264503768612872) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 7305676342096147333132) (lf 16577781975) (lf 16577781975))) (node (node (lf 24740957888517) (lf 123158389325852) (lf 24740957888517) (lf 24740957888517)) (node (lf 1405189058262908968) (lf 6863008542915004121128) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 942187) (lf 122609103093796) (lf 942187) (lf 942187)) (node (lf 141304224653501) (lf 990895278289027108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1946378251) (lf 1080966176089964602) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 136905372803241) (lf 1004406082942500914) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178761) (lf 14764703800) (lf 3178761) (lf 3178761))) (node (node (lf 10773348923201055662114) (lf 1080987068958376032) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13893165199) (lf 136352327729216) (lf 13893165199) (lf 13893165199)) (node (lf 16040714415) (lf 1044950569250971730) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 1098997064119550008) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 12885426204) (lf 1433647) (lf 1433647)) (node (lf 138003407855771) (lf 882780300131205128) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950812216) (lf 129751768203276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301723143) (lf 837764099630121004) (lf 5301723143) (lf 5301723143)) (node (lf 7010609527555859234970) (lf 8265006128515753967656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 882796792805621798) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 1099008059235991588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164998020038606860) (lf 13826023502) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027664488512300269574) (lf 8855256906177794457646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 120952655151160) (lf 15906726091) (lf 15906726091)) (node (lf 3375389) (lf 120959433146436) (lf 3375389) (lf 3375389))) (node (node (lf 127005338427527) (lf 92368640737296) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033618214931) (lf 136353267253326) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 7231754255613330292744) (lf 17248952553) (lf 17248952553)) (node (lf 3260747) (lf 7969885260326791331908) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13356032135) (lf 774708755769425936) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 119852807913500) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 1004393985764278284) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 8707908114877520871436) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224988445433233416) (lf 878301994572759086) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953559227) (lf 1134999473396285480) (lf 12953559227) (lf 12953559227)) (node (lf 15638241477) (lf 909820589593149482) (lf 15638241477) (lf 15638241477)) (node (lf 2105473) (lf 97867943788586) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 16913031292) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 102266795671606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314407980) (lf 909834883244310596) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162407) (lf 120960775323736) (lf 3162407) (lf 3162407))) (node (node (lf 57727112224777) (lf 9664364560) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 138553095848026) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 127552476479496) (lf 16309182643) (lf 16309182643)) (node (lf 3359067) (lf 8117513259410799607882) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033271307) (lf 94568939094044) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 94569274638376) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 91265840758820) (lf 1827023) (lf 1827023)) (node (lf 68727732019261) (lf 458788) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838921751) (lf 981884785264377910) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 100067101294636) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 14093639762) (lf 16577781959) (lf 16577781959)) (node (lf 17249018081) (lf 8707709972986590625834) (lf 17249018081) (lf 17249018081))) (node (node (lf 6510092321) (lf 131954482479188) (lf 6510092321) (lf 6510092321)) (node (lf 1810629) (lf 864793388674187322) (lf 1810629) (lf 1810629)) (node (lf 16980484269) (lf 990900776048754758) (lf 16980484269) (lf 16980484269)) (node (lf 3227955) (lf 972880879511109688) (lf 3227955) (lf 3227955))) (node (node (lf 102815948431499) (lf 774711497837576220) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311441748119) (lf 981902372551442516) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028069) (lf 846753699786424332) (lf 139104933028069) (lf 139104933028069)) (lf 3260771)))) (node (node (node (node (lf 90119) (lf 3195253) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 11677319196) (lf 59926403915789) (lf 59926403915789)) (node (lf 136354476007638) (lf 74773166325768) (lf 136354476007638) (lf 136354476007638)) (node (lf 2039929) (lf 8707628891700623392780) (lf 2039929) (lf 2039929))) (node (node (lf 9731940491) (lf 138551552344092) (lf 9731940491) (lf 9731940491)) (node (lf 67623924949035) (lf 9150404808059149271080) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 122610042732580) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 1062957271447273508) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107127827) (lf 12885426211) (lf 6107127827) (lf 6107127827)) (node (lf 1663171) (lf 138550008840236) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 1044932977064927282) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326217) (lf 107764756545596) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1117024659922944112) (lf 1368103) (lf 1368103)) (node (lf 1695889) (lf 1116998268757901376) (lf 1695889) (lf 1695889)) (node (lf 13577380161132323242088) (lf 1044953867785855064) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 1062977062656868408) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 1116998268757737500) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675162) (lf 1004413776705437704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456473) (lf 1062926485121597452) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745239183) (lf 13087637548) (lf 11745239183) (lf 11745239183)) (node (lf 9224227823600260169882) (lf 11274977320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 1004413778718703654) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 8707628905994274553894) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 14631067738) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 8855301942174068244526) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 129749620613176) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 115462009143366) (lf 3490077) (lf 3490077))) (node (node (lf 8486285992611741450374) (lf 9150341744470226436112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 15033172052) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 1098953083654012936) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 8707809066472044118084) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740061023700435124228) (lf 10939924496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308986035) (lf 138546787287068) (lf 16308986035) (lf 16308986035)) (node (lf 139103322218715) (lf 9396019212) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 11408850980) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956877) (lf 11677491246) (lf 9731956877) (lf 9731956877)) (node (lf 16980091067) (lf 8855446054063609479208) (lf 16980091067) (lf 16980091067)) (node (lf 1099008067021611204) (lf 1564728) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067521) (lf 108863060230186) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 981897981551394894) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 113261912113206) (lf 15772377291) (lf 15772377291)) (node (lf 16175177963) (lf 972885278027612228) (lf 16175177963) (lf 16175177963)) (node (lf 3162411) (lf 127558113624156) (lf 3162411) (lf 3162411))) (node (node (lf 15570641062) (lf 136349106503696) (lf 15570641062) (lf 15570641062)) (node (lf 64327403610181) (lf 136355548954736) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867109) (lf 1044909887320424456) (lf 68727597867109) (lf 68727597867109)) (node (lf 3244381) (lf 8117540285406610391122) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11476770955) (lf 102265520603164) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 8043555127638289121320) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106390194929471084095537184) (lf 1826852) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68726792364093) (lf 13556596772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 12282159239) (lf 12282159239)) (node (lf 11806208975238779568160) (lf 7084387488397454164012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 14967046232) (lf 1908841) (lf 1908841)) (node (lf 17248821441) (lf 8707908131370195288106) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 981902377450422358) (lf 12953329809) (lf 12953329809)) (node (lf 1810573) (lf 136351925076026) (lf 1810573) (lf 1810573)) (node (lf 7584211023) (lf 945866978798223434) (lf 7584211023) (lf 7584211023)) (node (lf 3277113) (lf 945863679390810168) (lf 3277113) (lf 3277113))) (node (node (lf 129204361715851) (lf 11274616860) (lf 129204361715851) (lf 129204361715851)) (node (lf 9076798002144061571270) (lf 1117012562409111636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863588) (lf 945832893064970252) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 130304812884139) (lf 864791188308672540) (lf 130304812884139) (lf 130304812884139)) (node (lf 67626072694859) (lf 12818907144) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440295481) (lf 103363488743436) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1171471) (lf 11275624488) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 837761895305265192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 127550328922148) (lf 1876131) (lf 1876131)) (node (lf 9335178535360133824700) (lf 990907372917112868) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 927847087293972544) (lf 14698373275) (lf 14698373275)) (node (lf 1459212463387459588) (lf 1080958476085788716) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449976939) (lf 122608700391480) (lf 7449976939) (lf 7449976939)) (node (lf 3293453) (lf 120958896275516) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120682653817520134) (lf 1135043456478969976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1974417) (lf 9150593972437638709312) (lf 1974417) (lf 1974417)) (node (lf 1657395039200723048) (lf 1099000919121363032) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162439) (lf 8117450201319434911804) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 14630469660) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555817045) (lf 990866691188293640) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185305) (lf 8560172032700990390284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11745222791) (lf 963864889196724268) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 131952670539816) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 1062940778773078054) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 111061815083046) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 16107044899) (lf 188431) (lf 188431)) (node (lf 1035941177349128326) (lf 117659421818926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 1004410481660166204) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 118760812511306) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174565) (lf 7600833256674315042832) (lf 31338833174565) (lf 31338833174565)) (node (lf 119861130453186) (lf 119861129461846) (lf 119861130453186) (lf 119861130453186)) (node (lf 16577896691) (lf 93467615510536) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 9002983993249698086980) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188972292932182022) (lf 107212048072720) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 2007219) (lf 1117015860944044060) (lf 2007219) (lf 2007219)) (node (lf 1826911) (lf 1004410478438940684) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 891806189405683748) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 837769597188259894) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139101174472877) (lf 9298275998224501112872) (lf 139101174472877) (lf 139101174472877)) (node (lf 7986798663) (lf 13153894463) (lf 7986798663) (lf 7986798663)) (node (lf 8657969249) (lf 120957688315946) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 1080977173353726030) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 123157516910646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091621) (lf 1044942872669577284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375405) (lf 134155988795496) (lf 3375405) (lf 3375405))) (node (node (lf 1400875) (lf 1116971880478834704) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 981897974504915022) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681444) (lf 9002893888271801679880) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3408225) (lf 9003074072938827055186) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476885643) (lf 1597468) (lf 11476885643) (lf 11476885643)) (node (lf 1107989974220161190) (lf 9297933724652820332584) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248821465) (lf 14965735460) (lf 17248821465) (lf 17248821465)) (node (lf 114852675792886373586534460) (lf 15570108452) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1777815) (lf 927848738104918074) (lf 1777815) (lf 1777815)) (node (lf 11806492703664705568800) (lf 9297996777246626889772) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 15570821224) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195139) (lf 118759201898546) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 1135024766928781398) (lf 303139) (lf 303139)) (node (lf 15906414733) (lf 8265105217603160948794) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119)) (node (lf 3506491) (lf 1062958370958917688) (lf 3506491) (lf 3506491))) (node (node (lf 8633859947400709554314) (lf 1008898681950502940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798001593970114710) (lf 1135030259721961556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 1098955282677268492) (lf 7986896951) (lf 7986896951)) (lf 3506539)))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 129753983303820) (lf 1116992771199516700) (lf 129753983303820) (lf 129753983303820)) (node (lf 138003542139091) (lf 74773166489608) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 115458116829196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 1008913530189774888) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393259) (lf 105564391079976) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 765703202493775910) (lf 1892515) (lf 1892515)) (node (lf 1056863) (lf 1062970465587003428) (lf 1056863) (lf 1056863))) (node (node (lf 10478020867438799962124) (lf 1008911880586788928) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15302435010) (lf 9150593961442522431532) (lf 15302435010) (lf 15302435010)) (node (lf 7181262891) (lf 122609640030264) (lf 7181262891) (lf 7181262891)) (node (lf 3440913) (lf 108864805060676) (lf 3440913) (lf 3440913))) (node (node (lf 100616656707719) (lf 79170474573840) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618231379) (lf 117661569302606) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 1062977062656868447) (lf 16175194345) (lf 16175194345)) (node (lf 3342663) (lf 8560262131081817030716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 13086916643) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 16912449564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398294557) (lf 1062924286098661384) (lf 51133398294557) (lf 51133398294557)) (node (lf 1121531563521933528) (lf 8117513225325939146764) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1187857) (lf 1080958479508570156) (lf 1187857) (lf 1187857)) (node (lf 35738221912093) (lf 8265069178910537269288) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564517) (lf 801734198536060970) (lf 7852564517) (lf 7852564517)) (node (lf 2023615) (lf 127554489745446) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 16644595832) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 138550143057966) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722662957) (lf 1004423675799896124) (lf 62129722662957) (lf 62129722662957)) (node (lf 3227941) (lf 118761349382226) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999399) (lf 100065222246416) (lf 57728185999399) (lf 57728185999399)) (node (lf 51133264076883) (lf 138552827412566) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275)) (node (lf 3424599) (lf 7969939304621831503942) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342585993) (lf 1008913528579162128) (lf 11342585993) (lf 11342585993)) (node (lf 31339772796967) (lf 6420241649148895789096) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 1004421473555382284) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 1044928579017981988) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 13087719478) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 783720898799976492) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 13288333382) (lf 15638257863) (lf 15638257863)) (node (lf 17249050865) (lf 801734195918815274) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346525) (lf 119857706909780) (lf 4362346525) (lf 4362346525)) (node (lf 1663117) (lf 1116992771199762486) (lf 1663117) (lf 1663117)) (node (lf 16175177901) (lf 909835982755938374) (lf 16175177901) (lf 16175177901)) (node (lf 3457327) (lf 8117414167024857743410) (lf 3457327) (lf 3457327))) (node (node (lf 90068884532266470469812234) (lf 8265123208911926280208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 103367511432038939215151126) (lf 8265105228598277226574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250566740) (lf 8707908112678497615880) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3514795) (lf 9003056064037875679324) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 117658683621404) (lf 1155085) (lf 1155085)) (node (lf 35737953558569) (lf 783718699776720936) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 122608700391460) (lf 876645) (lf 876645)) (node (lf 139105067180221) (lf 127550328602660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1777801) (lf 963877535123947578) (lf 1777801) (lf 1777801)) (node (lf 140750441922720) (lf 9150449846254446313516) (lf 140750441922720) (lf 140750441922720)) (node (lf 136904835915945) (lf 15839518828) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293443) (lf 13288128568) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1117012565295038554) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 117660629778496) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 972892974139195448) (lf 3408193) (lf 3408193))) (node (node (lf 33538124898341) (lf 819749693805658140) (lf 33538124898341) (lf 33538124898341)) (node (lf 66526963769431) (lf 9298167939321234718810) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 93467883945996) (lf 16712130775) (lf 16712130775)) (lf 3375473))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 59926403964941) (lf 1116987273641295900) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101272279) (lf 630578720997998600) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 7969759128750899150860) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 131952334995484) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1531963) (lf 100066832859176) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 115455096930340) (lf 876579) (lf 876579)) (node (lf 139104664527069) (lf 1062952873400696868) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 1080971125435793466) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 882803389875388466) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211529) (lf 15570108472) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1117015865977405536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092016033906830) (lf 138551351017536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1099000918718709842) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 1044956066809086008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 105558753935388) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407790235) (lf 891787499385962504) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445145505848) (lf 134149814779916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301985295) (lf 878304193461829676) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 9150449844055423057960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 1004410480183771174) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 93469628776486) (lf 2105595) (lf 2105595))) (node (node (lf 10478164998020239958028) (lf 1335380) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12027736546106338197510) (lf 102266258800686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 122610311200824) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 127556503011396) (lf 3391773) (lf 3391773))) (node (node (lf 127005875298439) (lf 756683907872915472) (lf 127005875298439) (lf 127005875298439)) (node (lf 63227757748243) (lf 138552290541646) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153054011731837160) (lf 9127100424) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3293515) (lf 8117477227315245695044) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7305658333200028598407) (lf 819744752043212816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920815357025861650) (lf 123151745450012) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556701) (lf 860280996711710732) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 9003074034455920082956) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784716) (lf 878304193596047406) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 106115557187757) (lf 9150548923247225389096) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443613413) (lf 1062972119015325738) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 11408965674) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 113262784577614) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 105565330604086) (lf 14698537163) (lf 14698537163)) (node (lf 13429788191944845590572) (lf 1004413780731969604) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227943) (lf 127557845188696) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999369) (lf 117657408552976) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 131956428636256) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157)) (node (lf 3391835) (lf 9002983996548232970314) (lf 3391835) (lf 3391835)))) (node (node (node (lf 5033517067) (lf 107213926793244) (lf 5033517067) (lf 5033517067)) (node (lf 65424633159703) (lf 7600833269868454576168) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 122606686879780) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 12616957988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237127) (lf 981891933365026870) (lf 1237127) (lf 1237127)) (node (lf 1564855) (lf 819749695819005996) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 14966997074) (lf 16577781927) (lf 16577781927)) (node (lf 17249018049) (lf 8707746001783609655338) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319057) (lf 136352529055828) (lf 1319057) (lf 1319057)) (node (lf 1941701) (lf 8265006138411358617658) (lf 1941701) (lf 1941701)) (node (lf 9298240007368016167084) (lf 1004423676470984774) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309875) (lf 990895278289027128) (lf 3309875) (lf 3309875))) (node (node (lf 129205167038635) (lf 819747494782369820) (lf 129205167038635) (lf 129205167038635)) (node (lf 135804250415303) (lf 1008923970718318676) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 882782497342259212) (lf 16980582645) (lf 16980582645)) (lf 3309923)))) (node (node (node (node (lf 155655) (lf 3277173) (lf 155655) (lf 155655)) (node (lf 59927477723149) (lf 95663149137948) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 122604673597448) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 9002776796880513089548) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11610988683) (lf 819747502097350696) (lf 11610988683) (lf 11610988683)) (node (lf 94902964506261946789871642) (lf 9297978760649094119464) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 120952655151140) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131196) (lf 1098986069003108388) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107389979) (lf 12886237248) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 8043708252224643252268) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465768) (lf 1062972119552196658) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178765) (lf 108864268189756) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 1117024662070427760) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079631) (lf 1135012667535818816) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242088) (lf 1062968266563772504) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 7305793462074738245692) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 13825064988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029609626) (lf 945830694914506760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 7969840193544191967244) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892722831) (lf 927836092177694764) (lf 13892722831) (lf 13892722831)) (node (lf 1548349) (lf 117659019165736) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1004418176765280294) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 11140530214) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 14631329882) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 9298023799943902789678) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 129757338239032) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 118760544075846) (lf 3522845) (lf 3522845))) (node (node (lf 8486322021408760414342) (lf 9297915697060171284496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222074355730) (lf 16107044948) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 91268592222216) (lf 7986896947) (lf 7986896947)) (node (lf 3539279) (lf 9002956971651933814852) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188959098322862084) (lf 13087408144) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1089973376620322978) (lf 1008923970718318620) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980353243) (lf 14966423564) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 93462246801444) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956873) (lf 13087653934) (lf 9731956873) (lf 9731956873)) (node (lf 139100906021037) (lf 9150593959243499175976) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 1826872) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 111062083518506) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 1008919577168183374) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 12214501430) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 1004421477313478724) (lf 16980484331) (lf 16980484331)) (node (lf 3244331) (lf 129757136912476) (lf 3244331) (lf 3244331))) (node (node (lf 127554691580040) (lf 138548129792016) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045637) (lf 138554572243056) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 1062924286098341896) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277149) (lf 8707836095766389784658) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13624254603) (lf 107214866432028) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 8264916056523206393896) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 122607492284452) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 14093533220) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642887) (lf 864793393975787578) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601592) (lf 102266124582956) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642343) (lf 14765514844) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482761497348356702400) (lf 9003074050948594499626) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15100813457) (lf 1008923977362178134) (lf 15100813457) (lf 15100813457)) (node (lf 1941645) (lf 138550948364346) (lf 1941645) (lf 1941645)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 972885277557686328) (lf 3359035) (lf 3359035))) (node (node (lf 129205167022219) (lf 927833887449874460) (lf 129205167022219) (lf 129205167022219)) (node (lf 8191327264458147414166) (lf 1135026961187029076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 972854491231846412) (lf 2023543) (lf 2023543)) (lf 3260777)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 12214255644) (lf 130304812884109) (lf 130304812884109)) (node (lf 104576584825608357357961242) (lf 14966390792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 107761535320076) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140973579) (lf 13087604776) (lf 1140973579) (lf 1140973579)) (node (lf 103916399648939) (lf 8264979106917989695528) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 129749620613156) (lf 1925351) (lf 1925351)) (node (lf 9445872510601273245884) (lf 1062964968028782628) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 119859250946186) (lf 105564055699520) (lf 119859250946186) (lf 119859250946186)) (node (lf 1459221259480481796) (lf 1116987273641623596) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 122608834625592) (lf 8255283307) (lf 8255283307)) (node (lf 3326221) (lf 127555966140476) (lf 3326221) (lf 3326221))) (node (node (lf 100617059377319) (lf 756683904920027152) (lf 100617059377319) (lf 100617059377319)) (node (lf 16175079569) (lf 9298167925027583557696) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200706664) (lf 1044956066809110620) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3211591) (lf 9002893916859104002108) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 15033171996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057755) (lf 1004423672310235144) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 8707745985290935238668) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13892706439) (lf 981879287706239020) (lf 13892706439) (lf 13892706439)) (node (lf 33539064438813) (lf 136350717116456) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 1099000915765919782) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 115459861659686) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 16107462768) (lf 778263) (lf 778263)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 909830485197799484) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522847) (lf 120959835799626) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 774698306382430224) (lf 22542605918217) (lf 22542605918217)) (node (lf 133055269986498) (lf 123159664394326) (lf 133055269986498) (lf 133055269986498)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147)) (node (lf 3391829) (lf 9003002007648207601732) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188972292932182020) (lf 963859940119330832) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 2007229) (lf 1135030259721961500) (lf 2007229) (lf 2007229)) (node (lf 794719) (lf 1004411577950584844) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 945849385739436068) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570224147) (lf 878304194132918326) (lf 5570224147) (lf 5570224147)) (node (lf 16980091053) (lf 6862972516317008347180) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 13154902084) (lf 6912794663) (lf 6912794663)) (node (lf 8657969217) (lf 127554758180906) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 1135020368882270286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663173) (lf 131953610063926) (lf 1663173) (lf 1663173)) (node (lf 16175177957) (lf 1062957271447494724) (lf 16175177957) (lf 16175177957)) (node (lf 3457325) (lf 134156257230956) (lf 3457325) (lf 3457325))) (node (node (lf 32438747504683) (lf 1134986279256752144) (lf 32438747504683) (lf 32438747504683)) (node (lf 48934106587207) (lf 1008919572671791182) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681428) (lf 8117513223126915891208) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3440993) (lf 8560280160873489334360) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13624369291) (lf 113260637044764) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974220161174) (lf 7084333443002902364200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272225) (lf 103360468844580) (lf 15101272225) (lf 15101272225)) (node (lf 139105067245805) (lf 15838576676) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14563860617) (lf 102265520816186) (lf 14563860617) (lf 14563860617)) (node (lf 106115624304800) (lf 105564659515436) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282196222757368004648) (lf 15571083368) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3219847) (lf 120958225186866) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1008926174237950042) (lf 319523) (lf 319523)) (node (lf 1062970471896088716) (lf 9298167921729048674362) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194347) (lf 1044946171204460618) (lf 16175194347) (lf 16175194347)) (node (lf 3522875) (lf 972888576092618808) (lf 3522875) (lf 3522875))) (node (node (lf 8633913990596238000266) (lf 1080956277062172700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1777753) (lf 1135043453861691476) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 6272640659568023879692) (lf 7986667575) (lf 7986667575)) (lf 3178861)))) (node (node (node (node (lf 106663500660870) (lf 3187075) (lf 106663500660870) (lf 106663500660870)) (node (lf 1062952877763674252) (lf 1135007169977434140) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510733439131) (lf 122604673761288) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528305946681) (lf 118756651761676) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154239499) (lf 1116985077504344104) (lf 3154239499) (lf 3154239499)) (node (lf 102816351084699) (lf 864783493069537320) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 12819152934) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 1098999263142838308) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875817996) (lf 1080969474624847936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261412394) (lf 118760074313784) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457297) (lf 111063828348996) (lf 3457297) (lf 3457297))) (node (node (lf 127005875314855) (lf 6346436645261274316816) (lf 127005875314855) (lf 127005875314855)) (node (lf 63227757764691) (lf 119860592590926) (lf 63227757764691) (lf 63227757764691)) (node (lf 141303419347177) (lf 630578717038575624) (lf 141303419347177) (lf 141303419347177)) (node (lf 3162443) (lf 9002983988851651575868) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 117658683621443) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 113255335444508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605853) (lf 1062972116733624328) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186392) (lf 9002956940865608237068) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 9346855575561) (lf 1116987276527599660) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723839311917) (lf 1008898681950863400) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778560549) (lf 93464864161834) (lf 6778560549) (lf 6778560549)) (node (lf 1958111) (lf 129753513033766) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 16912449571) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 9150512897748741242926) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 1062952873400983612) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260709) (lf 120960372670546) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972369477) (lf 123159932829786) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 115457848393736) (lf 16577880243) (lf 16577880243)) (node (lf 3178841) (lf 9002983994349209714758) (lf 3178841) (lf 3178841)))) (node (node (node (lf 92368641532038) (lf 1080953530431176720) (lf 92368641532038) (lf 92368641532038)) (node (lf 31339772796951) (lf 6715389554328785485864) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843423) (lf 990868890211549196) (lf 1843423) (lf 1843423)) (node (lf 9298289549712696230074) (lf 1062942977795899428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 9150368781461153497132) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 14966898758) (lf 15638257831) (lf 15638257831)) (node (lf 17249050849) (lf 1062942977796014122) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830173) (lf 123156241842260) (lf 6509830173) (lf 6509830173)) (node (lf 15906463941) (lf 8855446061760190873654) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 1004413780866187334) (lf 16980484325) (lf 16980484325)) (node (lf 3506479) (lf 7748515314347014651954) (lf 3506479) (lf 3506479))) (node (node (lf 102816082665643) (lf 8855446040869469945872) (lf 102816082665643) (lf 102816082665643)) (node (lf 103367511432038389123694614) (lf 9298122896727891165262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028083) (lf 747674506507878412) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539297) (lf 9003074078436385194076) (lf 3539297) (lf 3539297)))) (node (node (node (lf 15944059559947) (lf 119857706909724) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524816023607) (lf 7895990182247599030312) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 108858027065380) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 129749620293668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14563942537) (lf 981886984287633466) (lf 14563942537) (lf 14563942537)) (node (lf 1597507) (lf 9298023798844391161900) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 16376127604) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 13556596792) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1135026963804553306) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 119859653066816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 1004421478253002834) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 990907372917112888) (lf 3440961) (lf 3440961))) (node (node (lf 24741897609229) (lf 864785690750451740) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 9150666047623862812768) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 6567806579146423091212) (lf 16712130743) (lf 16712130743)) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 33538124849165) (lf 1135001672419213340) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711885015) (lf 1004379691844468744) (lf 16711885015) (lf 16711885015)) (node (lf 16577650871) (lf 8117333081340843999244) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652990688889487364) (lf 131954482479132) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064487979) (lf 819747496795750440) (lf 33539064487979) (lf 33539064487979)) (node (lf 942115) (lf 122609640030244) (lf 942115) (lf 942115)) (node (lf 139104664527037) (lf 945863679390810148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063144) (lf 1004413779524010034) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227913) (lf 15838576696) (lf 3227913) (lf 3227913))) (node (node (lf 10773348921001831055364) (lf 1135030262339436640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1843407) (lf 981890277923520576) (lf 1843407) (lf 1843407)) (node (lf 1974385) (lf 990910671653404760) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 1062970465587003448) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 981890277923356700) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 882782497342423052) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956875) (lf 864785697394393132) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029082) (lf 9298023796645367906344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 1004411579695415334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 6567806593440074252326) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 1597524) (lf 270363) (lf 270363)) (node (lf 12027736550504384708614) (lf 8855274920576303972398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 127556167467064) (lf 16040943819) (lf 16040943819)) (node (lf 3440925) (lf 129755526299716) (lf 3440925) (lf 3440925))) (node (node (lf 6715398561535624495238) (lf 8264898028930557345808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020456222141603906) (lf 14362001492) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255348851) (lf 882780298319003656) (lf 8255348851) (lf 8255348851)) (node (lf 3342667) (lf 7969939303522319876164) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 837759150552727568) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 131948912214044) (lf 12550856883) (lf 12550856883)) (node (lf 12839492374438441861204) (lf 765688908842614796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255266907) (lf 765703198936973348) (lf 8255266907) (lf 8255266907))) (node (node (lf 1224996691971784712) (lf 11677319203) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 139101174472891) (lf 8265123222106065813544) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676933) (lf 12819251250) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 103365502009386) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 963883580894396494) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 864791189650931766) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314358828) (lf 945863680263340100) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309863) (lf 129756868477016) (lf 3309863) (lf 3309863))) (node (node (lf 128104447402121) (lf 123154966773776) (lf 128104447402121) (lf 128104447402121)) (node (lf 51133264076869) (lf 136354475212896) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867123) (lf 134149546344456) (lf 68727597867123) (lf 68727597867123)) (node (lf 3539291) (lf 9003002010946742485066) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597722763) (lf 100066497314844) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 774711500521963560) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695256) (lf 1564708) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727329366077) (lf 13153894436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1499287) (lf 1008913531129298998) (lf 1499287) (lf 1499287)) (node (lf 1564847) (lf 8264961094718503436332) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 14497079384) (lf 15503777959) (lf 15503777959)) (node (lf 17248952545) (lf 8707755008982864412714) (lf 17248952545) (lf 17248952545))) (node (node (lf 1581217) (lf 138549404860500) (lf 1581217) (lf 1581217)) (node (lf 1613965) (lf 123157785346106) (lf 1613965) (lf 1613965)) (node (lf 1957999) (lf 1044943972181205062) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 1044938474622779448) (lf 3326259) (lf 3326259))) (node (node (lf 129204227498123) (lf 837761893560287260) (lf 129204227498123) (lf 129204227498123)) (node (lf 135804116164807) (lf 1008926169741606996) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114405) (lf 891789696731217932) (lf 16712114405) (lf 16712114405)) (lf 3342691)))) (node (node (node (node (lf 155659) (lf 3309941) (lf 155659) (lf 155659)) (node (lf 11068532865973856059404) (lf 1080959575597105180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133398278219) (lf 1004393985495842824) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393785) (lf 97865930522636) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11611021453) (lf 837761900606865448) (lf 11611021453) (lf 11611021453)) (node (lf 94905178124558541550665770) (lf 7084387486198430908456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 122610311200804) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345000124) (lf 1062958370958917668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 12885450816) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 981879282807242796) (lf 1613893) (lf 1613893)) (node (lf 1117024664621449384) (lf 103360468844600) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195149) (lf 115461338054716) (lf 3195149) (lf 3195149))) (node (node (lf 56628540203047) (lf 1135039058432458864) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974497) (lf 8265123235300205346880) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171752) (lf 1062972122102333528) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293509) (lf 7748515319844572790844) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 688156) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 972852292678778888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283609) (lf 8707709956493916209164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222795) (lf 94568939421740) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026797) (lf 119858042454056) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 1004421475300212774) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 103365233573926) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 15033720928) (lf 221199) (lf 221199)) (node (lf 1035945575865442498) (lf 113261375242286) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 134155384815672) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 120959567364166) (lf 3359007) (lf 3359007))) (node (node (lf 8486322024707295297670) (lf 7084324422609508073488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 16643981396) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332435) (lf 747672308692598792) (lf 8255332435) (lf 8255332435)) (node (lf 3162451) (lf 8117540277710028996676) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061023700435124228) (lf 927831143100301328) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1548467) (lf 1008926169741606940) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 122604942196748) (lf 16980386013) (lf 16980386013)) (node (lf 16980599003) (lf 846770192460890148) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731940489) (lf 107214061338670) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 9298167911833444024360) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 12617244732) (lf 7047274567) (lf 7047274567)) (node (lf 8658034785) (lf 115460130095146) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 1008919579315667022) (lf 1826967) (lf 1826967)) (node (lf 15772246155) (lf 117659958689846) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 990899676537126980) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309867) (lf 134155183489116) (lf 3309867) (lf 3309867))) (node (node (lf 127554691580040) (lf 963849490866536464) (lf 127554691580040) (lf 127554691580040)) (node (lf 12544308438262711230546) (lf 138555109113976) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329300565) (lf 7748515291257270468616) (lf 68727329300565) (lf 68727329300565)) (node (lf 3318163) (lf 9002984000946279481426) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476787339) (lf 105564055535644) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 8855211866882985787432) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450662432) (lf 12818251812) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 114852675792889672658288700) (lf 14496235556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 12483584058) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 837764094328520748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 14764728412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162371) (lf 103366038880306) (lf 3162371) (lf 3162371))) (node (node (lf 15101075617) (lf 1080981569252753494) (lf 15101075617) (lf 15101075617)) (node (lf 15906611397) (lf 7896134307331279798330) (lf 15906611397) (lf 15906611397)) (node (lf 7449960527) (lf 972888576562495562) (lf 7449960527) (lf 7449960527)) (node (lf 3391803) (lf 990899676335603768) (lf 3391803) (lf 3391803))) (node (node (lf 6862972516324592599178) (lf 92364614205468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798002144061571222) (lf 1080987063388209236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 990868890009763852) (lf 8121147479) (lf 8121147479)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 103365704237196) (lf 100061195714588) (lf 103365704237196) (lf 103365704237196)) (node (lf 104576584825608357357895706) (lf 1004400582565707784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122617) (lf 108861046964236) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1140973575) (lf 92369916166184) (lf 1140973575) (lf 1140973575)) (node (lf 138001394393267) (lf 9150422822457658785832) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 129757338239012) (lf 1990887) (lf 1990887)) (node (lf 1056891) (lf 1098993765584617508) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 963875884313002048) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940565910645915652) (lf 1135001672419541036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 111057050353720) (lf 7315742795) (lf 7315742795)) (node (lf 3375377) (lf 129754989428796) (lf 3375377) (lf 3375377))) (node (node (lf 96218610196615) (lf 783705503086903312) (lf 96218610196615) (lf 96218610196615)) (node (lf 131956429406352) (lf 9298239982621621616704) (lf 131956429406352) (lf 131956429406352)) (node (lf 132507192107241) (lf 1062970465587028060) (lf 132507192107241) (lf 132507192107241)) (node (lf 3227975) (lf 7969939299124273365052) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 16107044892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555816989) (lf 1044909887320743944) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284712) (lf 8707754992490189996044) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892968591) (lf 1008900885470511148) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860077) (lf 138549740404776) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 12819185706) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 118758396592166) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 16107044931) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 131953073193006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722712109) (lf 1004413780195098684) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178789) (lf 127556905664586) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 95667175669776) (lf 57727112241189) (lf 57727112241189)) (node (lf 133055538421954) (lf 131955757547606) (lf 133055538421954) (lf 133055538421954)) (node (lf 16443662547) (lf 9127264264) (lf 16443662547) (lf 16443662547)) (node (lf 3424597) (lf 8707908145663846449220) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9731907719) (lf 981874338628845584) (lf 9731907719) (lf 9731907719)) (node (lf 16376103090) (lf 1117024657037197340) (lf 16376103090) (lf 16376103090)) (node (lf 778331) (lf 909804096918732812) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 972870983906312228) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422773267) (lf 864791194952532022) (lf 3422773267) (lf 3422773267)) (node (lf 1135012671898730668) (lf 7084333445201925619756) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040927463) (lf 13154115652) (lf 16040927463) (lf 16040927463)) (node (lf 8657838145) (lf 129753781469226) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 117658683621460) (lf 1318945) (lf 1318945)) (node (lf 1810635) (lf 136351656640566) (lf 1810635) (lf 1810635)) (node (lf 16980517101) (lf 1062972120760156228) (lf 16980517101) (lf 16980517101)) (node (lf 3359023) (lf 7231970451485188653106) (lf 3359023) (lf 3359023))) (node (node (lf 58827831894059) (lf 8265105194513416765456) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426915254343) (lf 1117005965339295822) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724918087124272316500) (lf 9002956938666584981512) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3473761) (lf 9003002018643323879512) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13624500363) (lf 113262784528412) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220062870) (lf 95668786282536) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9445746397716005191840) (lf 122608163455012) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105067245789) (lf 16375513124) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319049) (lf 107214866645050) (lf 1319049) (lf 1319049)) (node (lf 1153027620231151776) (lf 864785692092792876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803303) (lf 15839256684) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227907) (lf 12616958008) (lf 3227907) (lf 3227907))) (node (node (lf 352291) (lf 1008926176385433690) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 113262583201856) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1062960569982378058) (lf 16175194343) (lf 16175194343)) (node (lf 3350935) (lf 1044946171204288568) (lf 3350935) (lf 3350935))) (node (node (lf 8633913991695749628042) (lf 1116985074618007580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348821) (lf 8265123247394833252438) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130803) (lf 91268860657676) (lf 16712130803) (lf 16712130803)) (lf 3244397)))) (node (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674252) (lf 12482723868) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 138003542139035) (lf 846751503112175624) (lf 138003542139035) (lf 138003542139035)) (node (lf 66527500640313) (lf 120955675049996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301723147) (lf 783720897659125804) (lf 5301723147) (lf 5301723147)) (node (lf 138001260109995) (lf 7896071247040891846696) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 14966636582) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 1062977062656868388) (lf 1007711) (lf 1007711))) (node (node (lf 10478164998020239958042) (lf 1116998271643877440) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 47834057990151) (lf 9298276000423524368428) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 118753631862840) (lf 16040960235) (lf 16040960235)) (node (lf 3490065) (lf 115461874925636) (lf 3490065) (lf 3490065))) (node (node (lf 100617059360903) (lf 6715371526736136437776) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026200147) (lf 123159127523406) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175177961) (lf 76974940848136) (lf 16175177961) (lf 16175177961)) (node (lf 3195211) (lf 8707854098070271393852) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208417415) (lf 89619861569552) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 963883575726948380) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 76972189581324) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410180968664) (lf 9002983962463372509196) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 18143082815497) (lf 1116999921515298860) (lf 18143082815497) (lf 18143082815497)) (node (lf 68723839311901) (lf 1080956277062533160) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 882798991828877354) (lf 15906709733) (lf 15906709733)) (node (lf 1958079) (lf 134151559610406) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 16912769148) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 9150666020136072118318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 891820484734795844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309861) (lf 129756465823826) (lf 3309861) (lf 3309861))) (node (node (lf 31338833158153) (lf 864770298930003984) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327403610195) (lf 131956025983066) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 118756383326216) (lf 16846315731) (lf 16846315731)) (node (lf 3211609) (lf 9003002008747719229510) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1138699) (lf 1134996725959720976) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 6862963506918730334248) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827035) (lf 1044912086343999500) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 1098971775351734308) (lf 2072701) (lf 2072701))) (node (node (lf 3691175955) (lf 107214598209590) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 13557555274) (lf 16040911047) (lf 16040911047)) (node (lf 17249050817) (lf 7969840210036866383914) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 123158389325908) (lf 4362346513) (lf 4362346513)) (node (lf 13624713357) (lf 9150593966940080570422) (lf 13624713357) (lf 13624713357)) (node (lf 139104127590573) (lf 1004418178912763974) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522863) (lf 9002893911361545863218) (lf 3522863) (lf 3522863))) (node (node (lf 96218878664843) (lf 9150593946049359642640) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311441748167) (lf 8265123242996786741326) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114419) (lf 9395535884) (lf 16712114419) (lf 16712114419)) (lf 3162467))) (node (node (node (lf 15944059559941) (lf 119859854393372) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524279136297) (lf 8264925063722461151272) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 122608834625572) (lf 876647) (lf 876647)) (node (lf 141304224719069) (lf 134148203675684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118757994446984) (lf 1008908582051905594) (lf 118757994446984) (lf 118757994446984)) (node (lf 565315) (lf 113261241024556) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 16375513183) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326211) (lf 14093533240) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 1135026965952036954) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 123158187999296) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 990907373118521426) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 1098993765584617528) (lf 3473729) (lf 3473729))) (node (node (lf 59926403964965) (lf 11543085084) (lf 59926403964965) (lf 59926403964965)) (node (lf 12691900407449987498068) (lf 9298276029010826690656) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577880279) (lf 6936741460621285212172) (lf 16577880279) (lf 16577880279)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p30493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xede18683b687d711841f543ed88c20fb217ac2e105e911de22e8476885f117c217442b88be10aa214c45f085110b622f842c866f0c2419b43b1861a0ec2847c17d211d37762308ddca02b0b9480a4239834e06b42708238a1ef39dc3328e708e631cc409b4769902e1da287ac5790b4943ce2eb90f1862e203e3c7880ea1df059c17c50ed8076439c0d550eb89ca137431b50e98a92154c25342338d8208cc0aa43378086139c19b50e7816602bc00e50e5806e00fc220815d0d863f9c07f810107ea047483190ba862f0bfc18b50e38932005c0d550e185ca17f40738274a1bf115436b846aa1bb0ac486c43b5861a0ed286dc2bb21b3110485850d782b60ac486ac105023d434e08880a702a9434625f850aa19f1b3c1fe8441217643360ae87dd023e1cb63c2872ca163058c85850cb821a19241cd8414a193194415250c7a0a60472237c45508dd4316230845d0815430e26e850aa18315dc2ba84a6a17f0b940738270a17b1f5440ac817102942ee22a815d088211aa54fca9d153e0e6c55050b989ba141a85bc6a70d5e1a2a1dac5c3076942d636d85590d1942ce23087452152180c1f850b188aa1b5c235904d05e142be185852f094d0a9e17182a6a15b1464030848903b21f9c3a8c7770ea142ae85390a9806e06b21d8c45f08c20ec2853c4e509c21b02121c179048542961068ddea147194415350438db6410a850c30d0769427e267802f09ea4276028909b8fde1c263e78708a133059407f509781ce09da84ac30909b60cca816c17b09ba06a217bc2e102ce0b4417b4757a05a1d5a849c09904590aa617182a8a1230b8c32882a8a11f14bc03b81f484770b9c11d508d9bf6384c1018e22a11712bc27a5089846e421e2c0857d094d0c4e17f8312a10b05dc03081da85f71bac17d470da0521c32808c6af0d4a18f27fac0e907dd3756181851b202237460bb806503b50c6625a83188f1f1f3c3c7474f8272050c07f474d9baa37641e28dd08e8b139c7fa41a38d6a1ac40d1823c8e3b1b7c34845f382c21b4c22a856d05be026414287d10fae20bc401872f0eae20b438e8801210208b406280c70b22164c0e984d1005a018400f85190956076c3a7874d0f9e204c37d87e10e8a0044244819301be17cc09b86a30202190415450838dd605bc17c50818ada0b7c04c822aa0ff208c41287fca0fb1b7c17c507b8ada14f42c850798d960bba83bc4550da611b2813c4b3204d41d682c86d90d8141ce03281d88ec320743b05071a0e212ec25b8fb8a0e33a2c2598e8c84cf0b74133506f80460c54026906d8e0a1e22824c2d9209141ae0118314a0d31de4833c82f0ead419622a846d023a418e3e98725904a1c92830c16720bf03a407f505d8da611542b5837d0b26416e81687a8a0b3193432584a6835705ec0d54ff582f63fd282bc2e10dca0bea82ac2e105f5414e09780c4a0a315b42c9504f88aa058c824846d209b1e043ecc7db0fb1412e16e827b2093058c17950478c920434148504585c61964821c5750d814106055816b01a5409624490250a8940fe2588186a07b13540188326a0771ce4382c81f0e0940e6067805c8c7f1944360463b8c7e1a9c31d50378db61a2a81ac7f70e7540ce0e18fe8a06306443c350258fea20743ef501782e6009480b50218a2e150280ec3150a8a406e3c587f790261fda80bc20b0311405630380ef04e91e763ce881d0f0d404e3ce881d0e6d0616013817703fa12f40c2500b80ce402607b8de981e205526eec60701de0fba3f4c15d026e11ac397882f0fa11e66313862d0d811e5609e813b04761adc13b47498af208ea3a1c64f08551c0603580908a8f18ac31986c08a87151c23d85428deb145c2a2453f8cb20a92003c0070a7e0d9c011836d1e4d14fe80b8365003e388a003c53f000d1bc617382388d2b118c2c183848d27080c72c453f86ce404a18dc6930d4a1a52024c7010e9100263e78798800f0264024809b0046008400f8de5060e001c6ee80091be6132418d40098042007c0118de5060e4024255800900064054245835506c637a46f78517067e19943ce879f0de21bd43f487f510121e5480d853f204a13b46f3902100860f0c1e483351bd60f7c6f64007a012134400387430de21fa480e474ba0161d2a817c6a30b2620b4816c82f0ff51e4e40e879c83231bc43c94007800e00042688190a0571e4c40e87e8a05320743a550158042007c0119014a04f199c2a247b381d2055237cc6f90f6540960048001099e0c92811c4f50fd71bd43f5502189ea12042e8501f8dea1e5280ec0230042007c6f283070636406e25484c909ea37cc30d8de0a033186471250178046007c70a50098046008400f9009202b40146f247b18f42204c3d85013804600847335011867e1bf43a7500f8a8a40363ce900b903a1fd23d2c6c70b2508d617382348dfb1bf43d250099bca130c6f85007903a1d0a802c30706351d8e3b1900390261d32800c7d71fff200c38e4ffd81da00727fdc0eb00393fe6072801c85f30b8417c4ff78132031a7fac04303593fce3b6882f10410bc616c82f09fe302040604fef9bf6082c76b4fed9bbe39d41028e4a93a7082c71249cf93a627441fd89ce9fd70f341e08f7e9fd305cc0c24fe78d5a1aac7f2c03b007e05527f1c20d040637ea7f0c2030412392a7efc16305dd) (ReplayFast.packedGroup 6 0x14b40fb51b78cb20aa28dac64f08961a428d9c0990ada425a8d8c1dd22c2051484851af820a0ac409051ad857e1b2c17851ab82b246a68d2916f857245ba8d3c0990189469622186c908d9468e36f90eea343077435286a9055205148b050518fae20047ff87d120ce02642b69051103a06f4063519fa2c2467635882a8a33704148ccc6450525465e29281f0a32b132480247b388c21eca8c9c6cb23230bc4338880d0ef5463e0ea8292a31b101482f470f811213d43f5870ea237446c2c8518b8a660dd2876c6d321da43f28bec08122f9457e36a915ea31308d411d857d03e9461e25e918580520c448c1c18723031d043c8517fa00211ba8bec09903aa0314840917ba0ce1c5a8bcc16908ed45de7fd8276a2eb02941be5173888644d28b8c65b085d44d60ae808121fa44d43eb812f1ffe03128b7c105088643328b6c05b22d70594069516981ce09d2894c56b2251459e04c916585e244e406251638ada457a8b0c1dd0de1457e89e911f0b211cc63928730a2bb19c48adc72d105545660868649052503060da80c0a2af04848aac7290189454e01b81aaa2a340c4192514fa1da11b2829d0530241453626e81aaa29744e417851498ad60dea20bc107087a190c20b5147868a10b28a2c4b70416405c8a1d0350a8944d60ae9134a233191441a856d03aa1fec833876d223208aa8a0c345227f044c32d842c8b2b1adc1f8458f8b2a1a642c7513d82b644ee36a82f0a2731c7c3c051378dae0bc289ad0fd2267418c09051318fb21d72897c0ab221544b636b82f122574134236512981360dea893c4c10a1544964008592a247193c21651218d2e0bc288fc783100d447678083cb1df1446e887846ea23304bc1495117806a017288ac1070c860e6c20a51138ad6164a888c46d221f1f64402510d8f521c5a885c5790de144262c186f0a20f15cc11651059b7e36ec1e58dc6a207031c390c7210b251ca67ff8728a2031be43c650ff8c86105283fd07f0ce143ce0a580fea1db19c4869c80d0fa5432e87e9001018d42ce0de8e728ea30b8417d47358ea21cd2856c7e30fa100d6019803502a9141e25f8506a157059c82a50a5826e1f9284bc0c50b221c863908806a12712e487950898136031a83dce67097239da83cc6c9088611aa839c8010b2141be2bc8236a0d71dd43ee50658cde12cc33845f385c617ca119c2e70465413e0bb90ac8fd311543f4501d85fe407211cc17b0471412e1729096a0870b9c844503f82f642aa805c15d20c93fc617f906e9fbf01a48054dd582f643b241bc17b216520d6363907a90670b64827483182b23fc2417c45f21a520b622b90ca904b1934821482380ca375240fc2092149207616f9092902f0b6483c431985fe0c62409c2ff20d5200e28d90728f2b04fc3ca47db82e640fa3e7c6d7209506060b9818085e70b64179422b85be08aa0edc17703b507660bb81d886870c0c1a147ab82be3fda236c45508d90c861808320864f0c04193426985ba09a20c9c175032508b616f822c84530b7c114433f86060cfa135c2dd04d50a3e16d828e830f05cc0c3418382e6060a0c4c173031109160bc82448f0b0b647ef42ef85b20bba176c2d905d90bae16c82ea862b0bfc18a431185fe0c421d4c30507510c8e1808322864b0c04192432986020ca21d3c305074d0eb618283ac882f115c20b437b88b60dea397c7850e5d1e0e3c287828eeb1e143ba475f8f0a1d7a390c7850e4104de3ed81368e571f6c39547778fb61eaa38fc7db0e3d00463bb80108e831ddc3a047158eee1c52385c7770e151d9e3bb87668df71f3c37d47138f9e1c4a400c80310011d6e401875a8eab200c3aa47b7902e1eda3ddc8170f75203641288228f8b20943e247b5904a1ed23b7c8250edd1f8e41787e28dff20bc37f47c3905e1f0a3d4c82f0f511db6417876c8ff31fe440647cd8ff21f323e0c7f90f811dae3fc876a8f97204c3e547a190261e82388c8130e211efe40f87be8fbf20743ef46ef903a1bba3d7c81d0f5d1a8e41986a28fe720dc35147e790621a8a3f2c8350d451f8e41686a28a3b1fcc28e44898fc612223f0c7e109111f7e3ef84888e6b1f9c24447338fca122209bc733026d1cbe39a81368dff1cbc09b40118dfe004237dc6fb00211bde37b80108de71bcc00846ef8dde0042146c2db05190a4616d829085270b6c149441588ae10521edc45907b50f7622c83dc86fb116c1be433d86060cf21a0c30306810cee181833a87570c141d5446b88aa11aa233c45508cd11a622a8468a1bf058c86f50c985c643223a1c45f0e850bee0b782faa15305ec8544ff588c23fd2857c17d215d428e17190a2a1fb058483b50498dae41226e8c51b1ba1068e05981a28773170c1dc5017896e405a823c2db208d40f6180903c8e930b9c3a450fb8986401229fc2e30a7d08de1738236847b0b9c11e438588c60e120f7c17d03dd07ce0be81f283e305f40f8442788be109a1a9c30b06a509ce172827284ef0b9413b427985ca09e2155c2e305550a9617182a485470b8c15141ad82f606b20d4c17b035106be0bd81ae83eb05f40fa50f9861a0ee21d9c30d0765069e0bd81a6866b0c2419a43f388c20fca1f8c46107e10fbe23083ee84e30b94138427585ca09d2126c17f049907de0be81f686670c24199432f86120cba198c3090661)) (q (ReplayFast.packedGroup 6 0x1fe42e9526d8b6e17aa935c2e305ca49a62e1824ca4cf0604932d259010d498e001800503b61d8c12252618ebe1fca92fc2e305ce495a92ec2e305ce465a92dc06101114966388873aa4af01ac0f75255899e00bc1935253899e422a928c3df21410ea62d880db0751493e0c485d70ff21cf2926c5b7076d492e17282e7248b00dc0d352438ada164291cc2db0c8a1f8a915c6d522cb057c8b2522180520c448c08fe8a40b05f40bd8236a3d71ba485551d38dc2140c2d245bd8b8216f28e5c6450ce1471600e90e723d5466e378823b03c20664253518982d203a423b86a707e144e605291c4a1cb1a9c35b85a485eb059c17a50d3804206fc25d90b980a23f9e81d8186862700b4011805120da0c4a215c1130cb610aa7dbc6c924093dce37186389bd3029c8e94bfd80ae00725aed13905e52b2e0828abb8c8a0a4252bc44f0dba158c1668690943b1b2421a846c93f705848e549f58bea038c134416b82d6415a309c2c103aa466a17dc16b015648ac6f4808f02d602ac9128de9247248a4309875105f627ec4fa4a1982d60bd24fdc9fb0a7a2c124fac98320ae2ff4565806b231208c40be82f5058607d4246924d217244cc91e920f04fe2d7217dc61302d6415c91480ab1bd201ac8c4923902fa0b844fa82fb05ea2b2c4c182c3059e07d42468525249a42e44f649f59bd2023c309816b20ae48a40558de900d64624118923903a605f491282e105f60bd415682c3178e07d4246849f0a4a493485c838b2266483c4f68a95159e191416d86c713e62a2455d919b0be227d24fdc391179127d63b7845b249d184e0b59229015637a40359189247201ec912905505ea0b0c16781f5093e184c4fd9133143227e44f1853d13e928667f381010d8643948058443158527ee3098de902fa01ac91c816b0156462482a82f5059e0b0c0fa849f249a415c914848d21720ab4361823100f6489491e9133241e00fc7f3909902020fd44fd815d21a527ee50c89fb0a7a296413f8a1c93f7281413f89fa9433295c13f8a189bb706fc73946139bd205f4035923902d602ac8c482f5059e0b0c0fa849f249a415c914848d2172149430989eda48a48f2309c6131bd205f4035923902d602ac8c4905505ea0b3c16181f5092a127c92690572452123485c8525055a1b0c03d922501760e2c4f68ddb1d3e0084899802b00960d9c3858fb721ca1e446e6c4bd062d27b64f68e7d1b9a00843ed873f0e12012c015802f06663dca4f6c15d13da2b4c54c861f020a434e23787d313e31c9408d49ed82ba490c22191a50c36434c33946139bd201ac91c816b0156462482a82f5059e0b0c0fa90572452123485c8525211e0ab435286c308aa074c912924b1e0e49144fc89e713c627d416d864513e21ff41c5922113da184c927c56b0fcd493601b801ca44305ac91c922913ea4154361838b0b1615ac4f649f18c8a1dbc40682930ce248840808431085a27c2925c9f724934914783515d85724572923c2c305e9491673a81c11ea1490e3648a71152e27dc56884430a7a457291ecdb71e0a070c731518984761aa417c82c3059e4622899c06b226548e60b5905505ea37a403582cf01561aa411d82c303ea127c0cb913382fa0072820d13308d537a6055916d02d602ac820922b05c248b435286a90d5608ec17a82c3059e48f401b9239247637a2920ce21041639ca91fce110416398a91ec2e102d61aac186803702fa0b0c91f801d105e03a4073923d214148fe91d815501d2039c87c923d892e42a291dc073022948e6847817d085e01cc0fa849f0039444e2789112a46f39bc7a3820b1c3948d607783f2a467190c8a749d39cee274c7aa52318bde188a917c24f22d148b60b59054a4571bc43549054a45305ac913c6e920a94896168907ca44710f41a052218da614f432184350ce144de0b18779226d487e0fe8c66a43b399470981fd1d8d456615781d522b1486e14991e105e1486614991e18ede1dea3aad1e106291d4e0b19136841f0754157820f0ea61d54833877f04561a6417852178102377a287c64923d91436286848b0a1d414e0ac871f0e56414a90ac09b02b2484e8d29211a0020312907c0b3033e08ea8ffc58323fd483611a814b04f1482e29681f4a41303bc1f8520781d20fc2902c46b21a619ba8a7c6c9229d480e873823aa4030c341858428a3ff02dc11d51ed83aa42048f68292a3fb0d34088842ca3f71b1c0ac853d23f3020484b47ad8e5e1eb28fbc047018d443688680c6a3eb031c394811ea3e741548f8c6a70d52479a8f7d15b024147b63b78758a2bb0414322915d024141ce29e86c921fa43b43eb869d20e547ae0ef86f08dfb0df41bd84cf0dfa0d028f4c357085d479e0ca823b029609da8f2c4e700860cd28cfc2c5233d478e0ee9109816e44228f0c4f523bf1fac3c451dd806a00728edd0d308d547662718334a28f193c8a351d78e4a04828eac1632259474e054801ca3a31f143e951cf85e204848e6c72b0f01472e04d80c4a343460418b519fa342077417c8139027a467a8ccc1050572466283ec16b20f946fe2b680990fa21f5c8338fff100242048df80c4a3931a9c3578690a38f17fc36051c58ae60dea2dec5bd0d81470e37482f8a38315cc11551bf840a16428dec4f50fd61ce2399c7810fb211ba37ec6fd0e6546ee0138088a373) (ReplayFast.packedGroup 6 0x1fae35c839f0d5618d46788cf5186a1fac30c8cea991f00bc26784af08ba118c96c80bb256931de2308463195e0cdc6b04c3599ea364c35c86ab0c6a1fac30f8d2e9633103c5f383fb17c5290e2308463196a0cdc6b447eb8fd635ec6c983c725ce117c6c2840f17d51fae01384af08ba117c1e683170f1a1fe45f58bf1086a176a3c4c6ab0d724c321d8c4c720090e86230846309a2133c65883371ac90e7e03d8cf50762465458c830300c6290c6c08d51095e009c1ba8c771a0e0ef46c480fb186a0c543c387910f121e4c3a087eb191e0d041cf83a10fbe1bbc2678d031ac9323e262847f0a22323c0e18fe909e607e410385870aca1a1c69d4d0799ea465458c8a431aa2009c25783b11b02018c18b87870f5e341c95e8d089a0f31dc1d88d810606341c97c4d0984a63422683c3a30dde340c6b283d5005e362407d8c349a0700ac2308463066131de0b98c8e9487290c5f683c119b12fb61d88ce494872c641d88a43081e3392587c5250ac9290e22f8a4308ba117c5f3807b06ea0ec408c8b0f08864c243438d0318ed2c661d88d6d1ae63514257802707820c5c3c387af16322fb495e8d0697db35cc1d88d6d078235e45f68d368a3b0dec3bb851c9a6f11745d54bed9ae610d421b8a4b0ac61a1c69b8c83040e280258cc07b23152c3e22e845f16322f9c58784430ac62fb258cc45d08be11042228b190ac62fea98cc4b1004a06223edc1c10fb534e620792bc9a0f094c6834d3384a631b2692c40f1a49340e01284b1040e09546998d3b1a7234dc20783170f0e1ebc95e82531a054c5e85e8624a62b16ac2ec53138f3a0c62988c66517d94c3e7f392a0a61b18dc862530b893a43e2984c45d08be292c5f6843717e54c1e22f8463260b01dc29783528147004c048409f813e028c37743b988c2117c1dc530388c2117c231832f066212540098352a60309d413b824925ff067425351c1814a470297ec15d25f74bbc23652f988c22e9a97bc5570b494bd620087bf8f7e1e22383c7110e0d4bce36a856b02be449417952f18da643f4977d10f0b254bb638886f6a5d7023c8b652e988ba11845da5125a24a1dfa938c70b25411fbe93887eea5cf118422f83b2876316dc1d843b9861a0ee262ac68908a1310e62a833718854b9601c83308ce71b2433952e3886a290a970c65b02260aa28c8c6cb0c86464296fc17b03954b7616590a2a5b71b8431e463f8db618fa96cc4af072e161c18892d7a3be13ca27ac61f037613d296ac741202d4b4e3278426a5a3086c11082c903ed021e0318086a59f018c9674325899e00bc19252cf8a2e0cfa842c519040a4212966c4cf09e94b2e35786a7259317a434652358c0e48d2807c0630a2e403c19f4da3804a00846d142a383c6043c151476181b609143b08188a58f440418b4dcd80523732962c6d105de206c31152c384861d863b08736a58346b437f8778a57f450c0c351cf82b6473a95ec0db2579468625e802923414af62d883aaa57712f40148314a57314642a2481b8f06206a958c7ef0f1e0c42956c47d062d4aae368862310361e0c17952938da20bca579c2bf15e5488e24690b9893a17aa676c4810485337e01681b52171327625f92b098331c4c0d981b5183131161e285d69843186c2eb4c1384163fa2608c063081e0d02604c183180740d42a0471398220d9c3898c0918ce32740d881c318251c4e6048c211806319c2588fe90e6e1cfc39d87930e261fdc6228c211822300c6338c09096231241aa836319be33b437a85172445311667b836518213086608830f18ce32749558c2118893046608929318924aae64e81f9255a319c0fe8cb6a527300c6338c09096206246018c67181212c439f878f062a3352608cc1119a930e6955873e982330446018c389827492c6094c3998ce3024258927318ce302425881889823300c64e8cd51822492c0d88c67181212c494983149823300c66a8c9d03f24ab46338c0909620c5495c8c1103fe0db461c52b98f221d046018c6718124a5e0e187da988b32740fc92ad18ce31140ff92b898430dcc1af92972571300e64e8c6700520b941738c03006e06bc245900519a9300e6338021004a00a461083671805498e14392629813302467952b9993a07e49568cd519ee32dc1b981fd1891302687d8cd518ce12f41728c9d05ce40b40e38c090362460e8c18314981300a40118c08a56f12740fb52b580460c5c836804ea56749cc7f452b18b3e1412957c1c500461e443858050a55b0b8c17282e7250707c494181eea5571c2495052a985c60b941264b5b84f62d6a20cc41921f14a9601492a5030d4a9e2db90a0a54b1ce43f59252a5474a540c352a1805e014294fc1f704314a7603581f6a537018404352998fd613ca94bc6b505c61afc17282e703f24a5c24a8531035e004c0f7529785c60b9c0fc81ff03e232da94ac73f0f1e204a949c7910e821f6a948c52f00ee07da947c0210fb54a3628d833ea37b12c48de87daa51712ec0c3503ba0763fa2944c4ad0c32427a943c45b014a04da942c4e7008606ba941c495002606ba940c4b7031240d437a522380c6488c0445275897a00a493a527fa39a047a937c06324dd46868d08188a4fb133c190527b87be49e601c8334a4ef019428d8340a4eb0624939c73f24e31e3c18a526f8e7e1c4c04445d38e7a))) (q (q (ReplayFast.packedGroup 6 0x329e36a9162994b0adc88c4ca182be459a64fd24b207d2fb626b8bec90130574404436f886e0dba609c025182518fe171863e992f009c18b4c8f896a1bd2645c2df250d320e0af91a698ff0b048b94c7782c244b2635c43b2229309e0e38c26953f03ac54f4c65857644f208bc021022d316e0148da298ab10148c44acb85722b2a52bc65114ad313e0ad91ac989b05748d24c43889a451a61ec1692319200e0bb88028f0b1b5c3c242f78dbe0bda61ac4af102530c625c83169857181c9044c27898218c48614c2189ae13643604c17888643b2608c1dd25c1303e03580670de1301e24c84910a093006020833097db147c25f84a697cf137c1994b9d8d7e1adc23080ed07e22c6601e8154953f066c13b4a43a47a28760e28dda90671c4c0db81b31a4d02b623180ad02a9202621b846a8fd70b4c83e47ad8af6129a3c4c6d71065191e29e86c70b210df604d856b06f905be0b786eb08ed185603581f48c1b1aa4358868a8a3b1b6431a448182ca20bc5fe44538dca42aa1d4c56b25e10dbe083836e87470fdc41691d108d10e860ae811e873b058450e436f82ba04821afc15b0102026c8aa91ae81ab1f743c19048817b465497380d519b213ac00680bc82f30f541d440bd82f202f219bc06b042202420bcc6b909d61aac31e817918b6322c6be8d210382001422e846306d636242298c8f25b2033c618417988c2117c0bc861f1a36313c1ea835b06d62ecc6928d1882f311742308bb9178e0fdc5d740d581aa465466c40d589d603546668337038205e219bc0d506be03ec19b435f895e13ac011800d2546310219bc4eb001a301a0bcc00d188103565f680d5017a05e40d884af09d60e8c64b8029030e1cfc38480fb254230f20bcc0d5017a12bc35584610282117c27583a304aa094c64b8d2d05f2343401481c1153e16c406d8187254a09f496140d581aa33340e08c6a81ab02f406a84af230a0cdc0118178866f12bc18b87910e1603ec9508c0c81ab02f406a8023005205e607d8c0c81ab12bc180800501aa0cdc0c8835f0fbe05cc0bc8d3286bf00141ce85b1064e00bc12980fb182d0cde3c3831481ab12bc288851706de320c0c3929501f630aa004c32500121cfa05ec46108c6337419b8c9e800b133c26884eb0c2a31dc006851d25ce1e2400283bb077a0e841b88c34800b134426792e70f12183427580d50382003428e84790902461461a835f017a46545218647101220443d78741030e00141d5840f06e20e823c4c46108c632b419b8d5e8c2b1e2412986148f1313ac3c4464788f212046104615829e1ae413a84d1099e183423c84cd09d603540e080fb0c8e00840c3873f0e1218546538051005607440d6464788c2118c6138337181d18562308463065d183623084631a2a0cdc65045d183864a3a28ec46108c6310a06ac46108c60352242c06b03e5114e1e083bb1a990e8e006836d18990e7e014918286df117c231806d06a500360068c6a86bb04640444313887a110c5f34085a3be422a006c00d19ea0c4c04284b1260e0d74012836f1fd21cfc3c7831506aa355a1b7c1c11a5902161b7800d260e0c4c1ae8cf5010a05cc2588025073e4c0c66e439f860a1464267835506ae3364678901d062a19943c38d010fbe094c2d88cc886df00349838cb886bb082c0fe8cc486270034983831303fa32e2189c02519ea12c41ae8791062a0c4a1aeccf50e824c62189c00d06ba3362006c00d18d60dbc67a84b119c233ec10590170a2e0c4a1b7c02519ea12c41b78cd9062a1e443a083a3073e33421d1c45d08be31521cfc20726310c7e0ac91f48627117422f873b0fee151417fc65f08a1045e258903281b314940fa40d589a2133c632833718fd02fe0b186d705e6413486f409f947210dc5e3400d873e33c4006809f017e1e2497386ab0d72117c31a80d501b2103c1dd8bea81b31acc355845d08be36141e48beb17e210d45fa83650d15035622f8d7d081e2f0205fccf1073e003404f92e7017e1174230845f01aa364c6c283bb1631035667a86b30d56117c30c8d7d0786103c1b2868b2622363a05fc60b2189027e67a8d7b017e027c30d8d18817f1aac35c8636813f35ec9738d6d07862eba006ccf1073e33d49738cd905fe12bc013800d013e35b46bd83c10b520c5c3c380bd0fbe05cc64140bd88c2118c26884cf19560cdc6ae409f99ea12bc0428027078230443ce8316801b0034042d2e719c900362418cf1073e1fac66c802719ea12bc22983c1062e1e1c3c887af0e2a32946008d7b196a30ac04f83ab001e003406a80d9062615bc04280bf017a4ad40e28d18817f1eb41bd4085804e045c05f80848627117c2318b9c813f009c25783c1062e1e1c0c8846108c6027c1928d5d066e32ac0de8312813f191c6008027095e0f0418b87870f22121417f83f508a6174497483a3063e027c030851c863f118423183a3063e00446ae802d066e32aa28ec07b0a3917462b78647004e12bc1e083170f1a1fe424184350ba2183430a87e30fca1f44681812908dd340e3bb837a996b03ec3f5451d8ade0dd4299851c863f0e8c18f86ee9963026c0b08cafa2fe031a652ccf119b20f04207845f175130d6230846309a2133c65283371a811fae678839f19ea1aac35c86350fd635146ac8d4d0792186461a845f17d530d620792e71a91) (ReplayFast.packedGroup 6 0x1b4c97d532f956a2ac41fd8aaca63f2a6c5558ab121b227aa7eccab515560ff45584fd39a6e4262775c1fd1dd53b3628b8ecc9f9b1aa435b93609f7312dc025c02100953ec67fc80fe9f573f347d88fb9077e3eaa7e6cfcd077a0f2c7e94fcd9fb20f147e6530d82fe0072958d30d256202ac8b652b1a61a0e2c1c992b1267637a48b6530d80b64c3435886a9270e4c7c2bc930d06d64cba98fd30d0d621aa498f93878bca0dac345531f83a20e4c98f51438416450a9c2c5c3076d499e03081fd24cd4e0e25b8186a6f712d48385297804630d48c0929696cb2d945144ed79dae4dea9c0c5e909953b567398ed503fe3d42997c6b10d524cbc345537f9d9207fc7334ecb9cd207fc7654fe1943e288c57a82b516c13b5e7f08ed703f639d29bec2011fc63b5a997d32f03a14dee7638f1703fe39929bcc6d325dd449636a912522792d965b282b515f14dde5e5827d16a9287e50f82bb05622bb250fc9ff055e287a771c15b05dd3a1616582a88ee31dc43ad91c09c5f38bc77181fd1d094c3698680ab06da45b2986c5570a3e016c986838b0b09360670e8f451cde3b442588d80a6eb10dc49553738daa0bca9b8cf211b2639ba9b7ce210c3638929b6c6d50b21443e887858ea6d73c047a2861b1e91446e369911aa6d3058c9b3c6d708de41343a953018e56046a510d30114420abc50153658d521adc9b1c5e50c6d4d862f286388b1b1b542c6935fa23e44ea980c2bb05622bc297fd29b26014ad694d80ef202646bc97f4d8183fa3602851d0c9256a428a9aed35d05660afc510535d96ea0ac452a515b8c8a04148ad535b85aa077412590c8882b190c083843d0829456e8ad8670a6b307741648218a0d731348359198852304b4148535785aa0882918c17d042d00c601881929037206c91853559fb211c47ee535385920aa29a8c16308dd1c76169871ca69f157c253534d8ac61a429a5c1d1039601640d7471d8ac61c728edc6b123b615649a190c09a671b3c2f783fb1a654d26225868aa68f4c641f95345859e43ba177c5f104fa0bba9a1c2d519b9364e25e8d92865300c41945341865a011299fc5f116414c862cb9320a07740ec02842a38592091c151533d83c601e299dc49b094216125caca2916ca0ae45ca53398566287a5c8c6cf0da22e42177c6d105dd4cde0548044a66b2a7c00e531f87164c7a999c52903ed4cc621b844117512e3e21d8b8ea65f130492c532d89be0cba69bc13b1a6d476e16a85e12169466e8ed919aa65705f410d53298da21b545e5532796f62e0c1fc8b78a64b0fec599532387f62dea6bdc15d1af54c8625f9258a63f1afc35886bd0d52308492c848d0b09013e25a804ea5631264958531d8ac61a32988c6bf0d621af43549310a63701a40338154a63300f4199531780e60552988d0a7035d4c3626b84e1039d4b7612392dd028609d26b0c61b1fad24660be817f12323584476530381ba09e297cc107026d4bb629481f0a41b05f40bd817f24194ba645588a9094d354626f8d50a5c3135c28452d9802a0cca96bc17b03914b260b0846e902f056c15f881710364882961c497093a16125f3cbe707e54af613a827301d606aa95ac10f03e54ace2ab868aa2e711148b952b1893e1612952c51f0ac94a8e12382a6a53705ec0bf8272a52b11646358643251f1f143f352878f021cac86b525989ae14123d6c57f0f5948ce12582a6a4431b142e68622a413177c7b951f596062c241fc8b009a9b35346848c3ca3e711441ba51df87de0fac0768332a3b70c3418483eaa38b05fc18685c3094d1e568f981950f2922fe45e88bf094d22e645b88b9094d46be1248274a35b09248b451a582fa05ec68c519b9ffa0fc28c6c2c314bd462e35486b70bce18da8c4c5cd0cdd4616226842ca30701bc0f9517f8c86041c8b9c66f22b7456c08f51678316072a147c645051d458e9768088a2ab1c7c3b951478d9e11ba896c247202944ae0778278a23311042344673a3b619ca88ac0e307b54336866846ca1db1b2421f846aa18b1adc3548636a117112462a4705848e4b72379c7050de541b685084268f0b1b5c89587849fcf1b4c237404b9fce012a827c4cf237940fe14e8154a0671b4c2c5846e86531354194501d82260eda809c0ef04ed376e201863c9b4700a40c34d9380524aca6c7c15b057e205a6c4c7c50ef53606012929b1afb49647f44125a0260d02091c123024e04926bdc443189a418c0924d79866602cc11a4d73a562422a6b6c03f035935a603480909acb11343454d6182260aaa6afc04303550bbe177881b0c49357680d83189993008c664473382c61cca6a8c38100860cca4fac77d0ed227d26a6c405240d350612790149a770a640fa40ad815a34de0a580d28e671b5c39987849a674c5c2374d2d832a412a056c48d09161afc68680d3015a02ac2c2404f8046013a693c0392129013e0278d25a0da204a647c3192036323a68cc0ab0469162e3eb88010b15345611885849a1b04e40a280d29a1300e41994d07a5ae0c52681c38117cd340655382c113d133ee238845099cb004c0f94ce1846207c266ec6b10d524b223aac4af0ea9302625b8c088ec316c43b04cd9a40a4712668d08723353336102904e999312d480e43a388660e8a662c4af230932e621a9232996b12f49104cad895e4a92655d2411ea1)) (q (ReplayFast.packedGroup 6 0x13f427b84a6a7e717ec31b4fe59fca06ba9f8c4e706654fbe30183f0a4170a6c90553ed892a1234285524f8976493a9f5c013015e06b43a445bf8b7e16ec36053e98bfe1b042df83f29d0f0f0c7434e93878a3a4a9f3d09509b64c640218748a7cb13740d64ff38d8a19148cc8ff30cdd4f8e2da85b30d81206e0af86d110360bca9f0c1590582020409053df8c8610e433651f982be0af4178510782b247e2690c0a5220d34766908d1d02a94f762b9818d10394f6e0b486dd202a10146ee847708964e129ecc4bf0a094d3e2fc85f7094d43a62a7934e9f071b8487485f70bba18da7bdc56b0b212d760af8b5c9edb3dec7c183c51ed9440e2fe90e104a63dca375c15f01361b542b5910282db05b4375905496bb2d7406353d78da64b221a8c35107094f5636c868a80ab17ec1f8405380aa000402953d39e923d3c1e38f289fc72bd41408b089d773f8c75d81c1037639229e8c4e30d814f3e6108504a79b4edc28653cb89ba07229e4c56b0ada2cba9e3cf031e0e199478441278c92049a996d1e50476160c99653c58dc6102423b53c3a40a0074873803704754f060bd823ca77f057c5c953bd86160c1c1ba53bb82be0bc2930c45b05be15cc930822ca7732d7406250b9898a42e42b253b78392137428253b5892e141296cc49b25b1452e8a580c8a76722a4455801ca75f125c98c53ad891612542b24fe39e0a3f8c73153ab807201729cec56306350a46290856484cf1df43bc87690eda0a44133538f8d621a942d2538985aa0c6a94fc013253d486e27e84f720b1049e15781d50daa15b4093822b025204bc90d41278eb2419c3b787790526049c89d537ba38244e43bb875ca6f313e427f9058817b02f467a535d89b6142297ec6d325f9279e15989e6a5630b3c8414eeb86123baa8d7ca9113d60ac454d4bb993d22a9c15c8a8e972b4d745ca4b978da61b245cb4a27888210cc51346bd97922dfc15f8a34815b1af40568bb926ad46b60f193ac9a2b14a468a51758a664dea742c6511d092e463668b90a02718048d74fef8ae645d2670c52919c1304e25b8c129f9b18048d64e438c0e404a6afc4e71abd378635886a909ae46049bc868c9773158c35ec6bd0d621aa46f0836327112ed67218bb5178e0fdc5dc4de18d7a3fbc9c78fcd244a4ac49b08de0a71f1ac435486b722d248bc129868c9bc302b435e8de0a7134e2480240ad819e02b29bcc5e9271d4d969bc8fe69d773aec0d98e72a6c34eac7f6d36104fe0a045a246bd87223fbc958918126ca02b491286b7019e015c68192071fda1af482593ab275e2ed49b0cb5704f62e0a35ec6b10d7a1aa435b8c9f22d248bc12993869fdb46049b28d030d6e481c7808e631e0a384499781b71fda3ab28c0c59726c13fbe07d80ac9fdb398c28f86b10d7a1aa435b8c9f09c24e7411891ad1d8a07f42ae92e89fc706dc7564eeb89be129a6f0cf071df2384473184b51bc2460480b4de1862a4aec0138de09d3f4dac30e861f1ea538be5b28e2e9ca33fb47278fef03fa388a5dace4307fa2ed2721cbab175e0fec5d34e0195ca063456d4dff9bfe082c1028e509bff38040ff8de496cb3f8c5b24de39d3e3bac7214b6596ca378c0ff8dfe96cb082c5b253b180e60a7408a535ba6b6421a9d7ce6f1e8a06dc75b4b879712289421b8b86942f10dc5be47cb888e1e2e3e5878a941b285c0c68a0c873f12f41cf53ad821e4d4a726ce4d1c5502b61c980ac96bf0b5485a4a8784fa2a1a5a4cb4904f60a045af53a98156034a9c6c4e10351200e0ee93528e6b146c39a8802a2231b4c8888590815b02b416a938d275208829d5ca9b156a09f454253a98ac602b268ac4e11a2908ce6db8f05037a3ab2056c39104664ea49b284d7256214249c680ac9c9b39341028de0a7534ac49d3c50d24794e968588ab084674e34958823326ca135c28480ad82ca02b2119d2b114c64ac49c6922504661434655856715362acc55a8ab102c64e9491f881f0c3e4c7a9d2ce751c46081c5c94edd95ea1e245824e0b840e382a73eca6114e209f452e4e2b9cfa38ac0fe8edc9c9f3fb40ff8fee96cb08141068e4e944328845b2538786d21a3a119c23325624d849c992b1244a14cc2b393871dbf2a6c53182bb13d52e4e76f913a96932e4c13f8b48a7472a8c544827d15994a360b1815d13d116160b18584a23f0f3418b458582ba288a119d38d09c234dc686851f0d621af435486b7071616140b282329dbf447c9b64e8180ca4a32577caf714020ac45774e2d9c5a3a040fe8ede9baf0f341e08dd6a7430f348d0539f82fa0862570c28104fe2b826d6c1bf1b59372e1e290929b6312ec7aa4daf9b5e07040d98db09b5f36bc6e5539d89c206aa6d7c1b71b5d4e6e26881b723794e660119092a0f741ec25d84bd1e514d0e2af93429fe300bc7f853979da207fc7a35393a166370c9c98da4a1674e548598e48a72b070c0da8ebaa47b48f450eca1d1b8607046d25393838606dc6d645d98b5217629c8cdc51b4a07fc6d9538f8bca142a9c6c36d0d621aa41b5869104aa1a2a9c5c4f1178d4e262f4868aa70f2a6c559915f13d54d8626b8cdd897e14225dac3f9176922666df8e6f03863d1244bc40b01d20fca447c5e9111d224635886a90d1a3374447c5e12181218644b8899113a0ff444b88991122218486e888ea5f7) (ReplayFast.packedGroup 6 0x21fc42684311f3e21dc4458167244e221c2b5864728e62192323c6c70c8e20143fe87d9101a43f44419083055a0b0c4c6886c86df244443f899106dd4ef603d935a86df51cc1b7534586120c3422a845908b6253c4a4840522914806184830d080a0fb21b7c8ab0ea22134498815912860b040408431189a1f4c392935b06de472e185830d11e245c4496519f8586420a4c8c2f712211ca6394836e92db239c91a896c931b14f48e5487f90fe21324c1c983130a1b4c4c649838d9a1b3c4c1487f922221fc00d9473012125fe372934490ff21cca4b93bd1f3e21fc3a8855b002e006c4a193b3124624c4040921490ff525c9de85331f3e124424f8565233e0b3c0ac9083240226444bf8989120221fc15c8f1292ff25fc479895512960ae465c4991932224148d58982a4030c2c1869201084e04e435282f892ff15ac8888443086e25faa4bc2d1277a155c7cf9083072d52568b78c4c90ff21fc21e844312ed21fe441843510fd1c0e377870300a145760ee821ca29303a41f64735848e095a2e4c2b9020a191416d86c70ad6026c22d844526b645748f787230a721db43d487e30b9246648a4837d09a61cd2a0fc16927893f2e15c91ca9f5f0c2c186864f283d3e7e2c18309061602dc1c24ee19f963ebc1e28fd68d271a4c7cf8ee103fe3a0a349d4950d263a6aa4ac1fb04123ba2a49c1d5292327ec8bd91c08d2b02dc34a45d98972176246fc8df246a2562a47c5fd04ea04ec82b4e358916125c27b8e34a91b0b3ca284d8f8fa21db41474aa387124fc24f9ca9515462b3c4f991990d0347846c746798d0219e4360548b848e3a2aa44c5e70c75521e2df83b6a67b043c99e504188824102a42ce5114c5520e0ae84372199520616a821c9c033804533514f888605748a752e587164b92a3fc4e30bf649e2a3ec2c9044151ee28f85210d8151b62b08551094d4a66a3681670d4e415281fd087094e149437846738b9a19ca136c26d207d132e2f384ca98131adc354863c8bc717742f184a68e73060c604873908fe4a6271fc2e7015e01d40aa4e3d9ed60efc7b84e399c7a38e41e28e3ea8f3002c0ec54778bfa09e2a3ac5fb07dd51ce16782f4a8e3009c73fc4af09a2341a73dce7b0c3239fa4cfc9a104fa267a544caa304fa2a22a37c22100d60862a36d22f05e951ae055823aa8d303a42fd840707dd451e0b09146a8cf1b6c87a537d81ce35b2846c2ad26fa423240fc81f1cea081c711512b8c0e44aa042c085186913d626884f4874b00b4a334305805e0c140c886ef074a4952a33c1b900a151961bf93f0a8c713f49a75461892e123c282545f835a40b401d86f0a8bb0ddc19252f9832a08ea7bdc09b02b60b6422d937325e61e0497c8f7aa01b17f48254f7b8efe20043c087770e3e1b540af8f7b0ad6026c255837b018a145c040807d0a8a40349fe514b82be0aec040914aa8b7091c870474b856244f2101c2030a8a1d2c6e8535b820a0ae4090435d80c60d729a1c3cd192d49ce01384b524e6405a8e3c461238d470e24b848f0a150b4e16991c2982316f412649f193e21c62094d34326b503261648c108187030c09480c88b97172c29c866ca8b3050c15347b588d60f443da87d2a8af1b2c083843d239d515604d922aa21b026c886837ca4330ac489e8105243143be37290eea8a706e40de8624a8a31ba487752338caa48ca98bc2d32345141e9d68506a21f443c87e41ef83de01bc98b544f85024122a26c1b3036a36da6d6cdad1d59512e2f2863aa89317f431e54478ada4bbe36992ef27ad46fe36991bf27ad45f60ac917ca70b4e1491a540381b6500aa22c4b10305510e27d8501094d5096a1282569f774e1492682569c7b0ef41e58e3c9f473eec7d15441892a123428253c182fa4f02a1fcc2b1abe390a772c2e70dce15e43604e8b8bfa09d271ad0c10b4937fe6ff8ee51d1607f471a543d896e300c60951278c62449a8efc5e523bd50ee13d818d1d593ef682a86e90a19203e2308463286d17661e28c97101e1762339c6c90ce53eee7de83c51f750eae2d483aa9f6f110c0ae8fb6a8734f5c82693728f8b10e441647b98f8a1ee2820c15d208150de26d832ea86b16dc7fa5433889a2f7aa18c1110039505e3299417085947be8f7866ea85f071c286481784fa205a8adc2b922b550b6089865b054d50ae41594298f060bc2a13c4db24f1509624984a50bd5508e26085ea868f0c2c1a3541786161314a0b51df8db218e21d7c3af0bfe477a7b9c5fb1ee50d1e1a384a6a843052c1f95171822645c2a0fc44d084d194e3298657094d4ace36d92b2a83b115c22a8bbca83713642ff84a68007116c22b80029b0f0f346c35419a82a35baa0bc523094d505601394090a371e7418a434388b6115c032851b06851f26a0587c92819504e3a085d0a8231e3418840038f2e06443d08787067a000c18a540988b6115ca04540d88ae1154a06540f83620e7a880c45708b216a41d3431988ae11641e285a922020c62a06c665088d440688083a6a817116c22b8517067549f622d845924f95026031833c8f931e4c3e4540788aa116c5cf5405805e0c8aa01c5b10485500620e83b7076617fc90353ff80ae42629fec51706814abe01692aea7f7101c02a53f988860afc63b473582ee1cd23c2c1630f094fde17285fd0d814fc602193f0a7eb)))) (q (q (q (ReplayFast.packedGroup 6 0x249c49d85cd0e591bce493893b0b9a0c2418692350de61cb62388927094612442f5804d061a15bc7e846f386120c3491a840a8cdb3efc1b48fc08737250c1cd86430ae301348e5439b92761cbc4a18927087e0f44367839b06120c342b892350fa6203423284a3092217ac337866d081616222b8c72f1276249c4a1843f07a21f5c40087d5102a01342b888d50be2488413e836f122223148f58905106a51cc45245718e5e24ec4938943087e0f443ea88150ae217c4910827d1222171e16182f48ae30c3418591710e5e24ec4938943087e0f443e9880d07361b3c47286430cde15c41b782bf10d115c625184910bd60e6c49d86cf1286249c397843f07a21f4c40693df0c8619bc2c487d908ca04b422d8309061a21dc4618573237e1f921cdc93b0ae2249a096c927127615c49638931124e013449d872f0d9e250c21f812d07a21f4c40693df239504b602691cb0e5e24ec493843f07a21f4c40687d5102a1b3c09692c7094612442f586430cde0ab42c4839b124d1626397930f04123a621cdc93b0e5e0c24185830d112e102c2f686a70d6e48d4910838511b609f409e8958825b4b1c493804d12761cbc185830d12aa23cc4a786c522e2115421f83d112961f543e887d30fb2190c3dd88150f8620349ef866f055a162446e85ef07360f6c09690fe8b131b1439782dd0be218843f292210b1209f44a99451122115c62e689428adf24a41cd91ca88cf0c1c185830d1f4a3f0c1e28fc687a31b3c23343cf8e5e0c2c7e384711f890bf632882cd216905de2f8827d0c4505b602682cb05aa2292026c04d10e504d688a87b90f8901369008943009a1114493404d809a04d40ae815b02b2257c488816d10a504d609a9345009a251446f893b0d8a05dc467836f079e15ac2b7857107a201344b1836f10760ae449d86c50c8a041439782fd0fba20ac235866f20ca3f2c4af85c70fc20e543fb88531c0a15021e8c2b928510f3e362864505b60f3a0bbc2b90c8a041416d872f060e0c2c2b987f30fca1f9c39687750fb22034090861308d63f2c03d930f12be14cc2388374826b013446f893b0d8a191408282db1f3e0e2c1c488cf10a6258c0ac80990ada05dc09a83cf8fe61cb44a441778e5e1fa41c3895e809b128c24892010bd60414322893b0d8a0ae42e68ff30cde20843b68acb10521cac41387b70e5e45cc1e883cf0246435c0ac80db06de2444397804d01f64c3c0fe8e98809b009c030817705fa0c247ca92671b563a4401786f300993e560d890e31f2a4e4a900cfaf124e4804496927f127621cc1c7843b10ca192422b82db127224a4366856b0bde4a3c41652c7870e248a93fc923070e480246fc93b06120c3446f52019262249c43989910e5e43728fcc56326ad44561cd911491bf17bc2f888dea39f09f4824502ba0564b328dfc5ed112d21b6184830b061a1abc358886c81ab03549a842d382ce0b4a404c6cf101143567628e6303fe3c1a826c161237d22c6185830d0fc648e432188b09f333b1473181fd1c213e56248849923d614127aec6c923f2413496448e18be22382796c1071c0925b6184830d0bde17c44b6496985b20b7c90049498572435246ec309061a237491a89488217042c87f495985f22442397c3f51eba25a41fa872f12b23cb44984f8d8dc611da4acc95912513dfe21b815d0d9245fa7abc56b172538f628181cc92b3256449d4ded9b26398a4c4ce631b263be24c2ce3d07960ef47bf42458b6209124b4c969125123de1e58f1e8e5f1cbc47b893092e70b6416f836f11a123de47b896987ee249a458c97722e224023e3c6d50b251cbe47b88b1047e116422784491286249c439892d18d60fe408387c71276438446d8391070e0b74071884d1246056404d872e92cb3e641de8f94916321cc45888f712b30fe449348f7a39e24a2458d1cf1bda22c44b2895911ee25a4841891091ef0c1c18688f71f1e3d5c1df82531f2925a615f844f12e525964588ded12ca420c48882bf089e250a4b2cded1f1a249c47bc30d11ed22c68e78ded061a24a44588f8d124e23de1de83cb1eb2094c7cc48b1930a2594877891105620afc15d88f712d249fc45849858946124424f849907ee2614877891105620afc15d8901131222e493fc6510db2179498e4f8d860e0c241868f8f07aa3e328f0d27f2775473e1fa8f5c9ec3190c365866e9bdb37b44934f5f8366461a7aec309061a452272bd1e11595381604091ce9bdb09546f683cb077a0c341278f609bdb09541278307061a3d741df8f5e9ba34c3c6e8820703f638126e8d30f1bda080472b4da3a72e39ba69cc1490d81311601484bd258e34e2408c4bd1b451d9e25c85ab28061d9c4088c448ec717f4139424581b60a1c12287631ba1525e2ad8508a8b31e7496743ad88b2115c1d6542188a624422f9d0510be54c3e98792751cdd4c3e1838f20a44f008425b8c031fd148061b788cca3a3091c13982710d5e5162796c6e322f1393e7378dbf060e0c2472781b11e42008c79684bd261d393e44a8e6f037e3c02692c4b51025263625e8fe880a33494028488b8d5e1a9431c403189aa00c2443c6af0d19220e27585a490ff14cc727487785ba0b7c461486da8420e12432c0e924011ff6221815d0d920fdc63591d108d50dbe1b782fb1221191e0488e5086df244417b891106de) (ReplayFast.packedGroup 6 0xab44b8922b0e3a245a09ac82b05b6219c435887d10f204d444442db85b623f446988f51206242416e85f50d8e4a5216dc493094205f441d85330aca085c15682db11d225e44c7813512c10b6e0ac8f5705b64ac449042db820a0b6c0ac845b0c8a1b1c7e5882910421ddc09b87e307b20df241dc17d1ca24cac45a88c1114222bc09ac5f5026920ae0be897111f221ec15c81591056394499588b2905725bc24984a10a6615947ab92b1122d209e35b8be690330dac25284930942126c0be83691013394499592e88fe305f490e47eb8a664caa3f4c17f02fa0b3486447c585aa1f123f3c07b26551f160be85630431124608984908f6f05fc0be82cb21911cc62be823c8253005c094472f89ba071c854462f87be4792314c6290c5e1b02396d03106291c2e5e48a35087a2ef2379c4bd095e39ca338c5f909d119b600b86550cb24fd22b8c3cb077e3ea22b7c3c9078e0eec7d6449f887611142208bfa893305740ad8159138112460bf817d0cb60aaa1b7c15b02b22122183c4430ce1013600b80b1016a007200bc017060e01342048930802f005c1b7446782c246ca1d1c6e121e9005e00b872f01a90e563bf82ea81ab1b5c06a430d8422482a184c5a91b950c1e00b872f1e0105b60e38508825b102488140538bfa128a027c385072d006e0b4844f2789005e096804d002e05ac48881b100b6013c00d8938809f01343978e4f081224c40b18927061a51a405d860b060e0c247f387d7100205b46de8f2b1e3e014c027870b0a661fc4929858e809f0c241868f2b005e0c1c78f804f1e7d05b639783950add006e28181d0802f0dbc426804d02da10244988161124e0c34a3489290e5e005c00d9367055a119c9d9849112861b647d78563125a0e8c47886510bca1a32248c2bf10e5119e39790db10e505b60b6836fa84201320b6c72f1c9e011c026830d28d224a4426815f02da24c40b493c506de1c5c3e18449089e249c439892d18d6250a1b7c72f1c9e011c063809b258d05b6426815f0e5e1b5c23784670fae248c7ff8f9f0f562332096c16d025a0134397801700ba1024727412d82da0134186884d12d22254498946902c21154494892709220dbc48890e3119a43bc80688db01c60bdc16782c3128621cc45588f1087e04140964491809a1cbc493827b11b6438412388f1072b4374439416d82da013444a88db04f615c20b6c04d092212642fe816d0dc60e5420485090c7905b60b6804d0bfa0c2418692350e5e124424c8929126243848068163047e438c123892711e2127c28484a326ce0acc4a1449f91e2058c026872f0036127c89781d303ea19b44a185e516be193c1d1892c8cdb058c87682b31b1d05b60b689108b131b8428186368ae305ac488430b8ada0c2a251c6d926c5119e04d8cae87a302041e7c1d51bf50e6ea268dac86f31ac4347430b831608b2177c2d9020e4b02169c5fd04ed05b60b5804c825b026439893e080a3008c028404d82da21cc026839312710136397893b06f224c402691cb10121f743c1812d06120c34169930f1156102c3f592351222473c46d42d38e5e24ec1bc8931009a472c40487dd0f0604b4632899082db21cc1bc812d0e5e006c0b6840b261e07e404882d30aae48da169c72f1c9e011c987837913060b4c1b7914b10990b4e60383791306006c397930f03f2024400b8e4f00ba06c4023812d093e0f3c0f98dd11c5a0b1c488914b1b0105b61bc812d0036127c184830b061a03a41f986a70d6e1abc1cd816d06d20e5c7cf8385079e051474281f3059a1a3412982a682db0e6c184830d01d20fcc35786b70d4e17b491a812d0aae10c47d782d3132210c409682ef0d1a0ab40b6893b0da20de439790b110b63cb44bb42ef88621714441815b12761b441bc872f0946124424f84990c4220643ec83d111ce22e415d82ee85a70de4096893b0e5e0b4c23390b50b8a15c440c87d907a224c22b8c93b12221b4439788830c41119e0fc816d02590e6e184830d01d20fcc35786a7025a006c183830b0736155c1ba869105aa02421cdc309061a03a41f986b70d4e0de4185839710da0e140a2839b079f0134478439b86f20e5c7cf812d0036127c1658e850d22158c0f9437990ca0de4026856f124d0de6096804d002e006c1868391089e249c8e5884d11e2295c0488873276610ec0408e3a825b250c2b8893b025a116c36286430e5e128c24885eb124e17341cd84390fce16249ef88210f6e0f3c1bc87e30be2119c7eb86f311b5119e49d872f094612442f589270b9a0e6c21c858906d24d521cdc589124e24ec2e686c5073604b422d84a3092217ac026830906160c34480897312da45c44bb843927be19b441088b106f2119c1b48fc88b13162449384390ae116262c4872f094612442f589271276173439687e7079e04b43db83790d8a116c43285710c8619bc3e288210fc617bc47047c58e5a1cbc25184910bd6249c49d85cd0fce0f3c09687b706f21b1422d866f10421f143f147e79b2211c46cc47c590ca013449d85ed0bde45a412388fa8f6f1cbc1838309061a3e8c2388fbe8e5b249c49d85cd0d8a0e6c096845b009a1cbc185830d120225cc4b6917112ee190c33788271042205445892210ae623441b7827d0502239c44d8247032a42fa2c4c39b1262128c24885eb124e24ec2e6858910ca)) (q (ReplayFast.packedGroup 6 0xe6e1cd8e491cc606e46d2450f82fe05ec89588b3116e129424984a109360fec44144679c963a940da805d1b650436086850e882305f4725428b9bf607ec6ef42678da6119a107c17b1d7504ee09d839104ce083c00c889510a6218a133c17f02fa21b4864820f10961d5c437420f912a083c0bf817d10da432400c884b04ce210c413885284cf0e4409d420f8276420c40480bb02fe05f443690c900322254048841104ce22543a1887b101204ec107810708ae024c0ac809902fe05f443690c905be1fc437f813705161de43ae877311424eec17590470d32096c40e47f1881a05fc0bd80dd1076037425280e3116610141db838d25b20fb2107c0bb003207e4048820e8e87099c43d8809017604ec00c8895012221b43a1820f116a155c446420f82b2024c04c817d01022d94107474390da05fc0be90c908231fc4451428b8126026416f817f02f61bfc09b87790eba4eec34c86d104561d8c48381d51179099e049887b1012056404c886d027605fc0be90c905be05ec133912b08220a2c481896f020a11643a186ff0ef222c23a1c17f02f60374138428b82fe05ec895809302b20264436817d21920b7c25286d522761de4667906721020a2c37f8101020a23f422587428517024c2b6817f02f60b7c06e82790bda1f8c145817f02fa21b486488ee882305fc0bd8267012621ec4048159013221b40be90c905be115c08384110ada1b5489d87810ef204dc06e82790bda1f8c32488ee882305fc0bd841111634eec3688763131510460bf817d10da432448180930ef21db48ac88951175099e049887b1012056404c813b02fe05f443690c905be05ec45888c508ae041c208890311d2262c32486d104fa17c49dd878104ce04dc1308eae8823041c22b840d0126056404c817f02fa21b486482df094a15b436a913b0f021de409b9067103a230c46488d3115609843f18f5b08220edc7ac48c9812615b489d877920ce2074840876d0daa115c04c82df208e098c46c48c5916221ec404813b10da24d4667844f01260564404913b0ef2419c84086d50ada21b409d86dd02fe05f486482df118a25ec47e88e30be207543f188b50c824d32462c809012615b4436813b111a14cc8af4743a1421d0a458c8b10a66024c43d8809194e02ec46488091189232600c88950121231643685630fe222ea461c44f10d922c609d886d1162113c18d48b18bca21b2446c6dd236921ee05d889502fe05f443690c911da006404888c9114d2026425880905620ad444a88a6901305fc0be886d2192212c4768757912a202237bc75320d208b2145c28b1119089e476810510dd08963fb86f6827704ec4368563273e04ee3ab817f02fa21b4864809302f6230c4518863116e04140ae88c5111a3abc1458227044a22c4450887b0276229a458c093044a089c22a82df04c61b5c45848c582fe05f443690c91012212c453487b88aa024c16f817f02f61b5c3a987810ef204dc43d87e291871d5c0bf817d10da432404981d510d6006446182bb03f6080447692250122377a461c17d1dae0db43f848b185ee229a3abc86d23461d5c0bf817d10da432444a88c3114d1d5e0bf817d10da43243ab88b1118a23b2458c1f902fe05f443690c9003222c404888651bf51d5e0be8757056a3b1a458d07d10d91d5e3ab886d11620abc912886e8eaf07e40be886d012600640488b651192220441f8757110a23342ab817d1c163972466c86d02fa155c71747578ada1b4c84087570b21232615a87f0918b07e40bf817d10da4324461c8091d8d22fe0ea88ee917321bc221891a916305f4763489b9162110c44d48b190fa10d4440489b887a25d2436c8b106da21b444d48b191621fc444d48b1927e226c42582bd058221ba457c6410c86191448c48ab8ef2419c3c082df0132057c40e8265026d229636593bb189e20fa44dc135112b05f4918836d043122360bf8eee9107403445f487b8bda4c0a43cd21108d91d862d892630ec121de0ad919290e705fc0bd876290db05f476b484ba1de212a09dc17f02f609cc13886a702760be2434c533043d21964358081108d216e249849b0a11214e04887f08fd701ec3f54093919205ec0be8d190125213685f888c909705fc17b9424907b05fc0bd90be905b03a49fd47218da615ac39089fa8c8f07e400c817d0c8d0f6627581cc812723241ec8093105a0e5a41dc2711141098e145826104c64292416c17b02fa41ba415c09b16b9209e4248847056220fa410c44323a9206640c8975110210ec4ae4819a6ea21f421988789013202443182b11145202615782bb10d51ee64ad8879115e24544b3808128ad1c760af8f568b930acc9dd43d9816e160c9e042db892605ec24d81c90a11024e0be84a50926128424d809306b20d6c40440939192469442588c9240a1aa40be817b046a04f440c86b1028a11dc1fa842d0d6e48340bf82ab012621c446c85f512562494477911508761ee44164135894a124c250849b25d1024e464920502f647fc0be906f046a024c09e86b7241a124c35488190d6205148028015029611dc252842d076e209c1fa817f0556159c4a3895710f625ac21d82db026a0dd42b188b30102387a16dc87b02b223240bd817d20de25bc41e817f046a051490286b1055623e48ff89470126469400c807b01220db40fc82190b92) (ReplayFast.packedGroup 6 0x1174049856d02760ab465281d510be4dec8e086dd06721d64833876f0ef21fec149874b0d2e190432488490b22215c17085330896109c360816f0d160f849534109802201940848159012602641ce80c50e2e419c8408093117e04d21cec015003202049d9410982760b3c486813b00220ab404980990ada4efc3f5922a80cb019408487e9127d042600a80192766004403281090126026409d82ad010248ac3db82c31241042609d82ad012600640be885f059a0b1c0488843109221fc65340658922004409d806505920422032c093002215b404c91fb00ca04d2084c6c702760ab404988571086190c21e853d20fe20d2008c13b11560044084839d059223fa1cec13b073a0f5c167813b059223b21ebc13b055a47542218437088223d424887e912f90e7609d82ad10d623bc24882c5111221bc44d91d48213042400888ab07ae184c438816102760ab4049839d09a602048d38fff0fae1dfc6268753124223b43288918873b04ec1568437073a47544534613812604ec15688b711fe2204040849102b2469c4ba8719020e1c9440c812087af042400888ab0276024c1eb88b711fe22040408491058e05648d38975130e1c64083889b0a1f1c949f043d780320244084801102760ab40be816107ae218c4358491058e21f4444887f19710f5e0b0813b01260f5c2698081234e3ffc3eb8c4d0a1e0b44484450f82761244163897c89a7228c24888b487af04ec1ce82c311450e760b0813b055a024c0408729234d042600888ab027620fc42c88470922215c21b82c302760ab48ea884880cb0b2409d4011915604ec1568011021220fc42c8031109201948ea4109802204ec1678109002224d41eb84d30ab60e72269c86f235624821ebc7c500210e76049813b055a1b5c3f38ca0821322ac4974049859e246a018c2e911cd004600c8091126a22ac0498109009200c400888b7110207543b886128023024c00881d52356218a008c09320d64704008875c821322ac09d82ad012620fc42788591086057408281d523821d743ac87d90ede463c34b846d00cb110442840499156024c024894d116e22040ea8159010247048bd91a68093024c04c8019012222ac09d82ad0092019443a8913115a1b5c5cb406582760ab4049806510c6229c36b93690ea64754650850f0f021de421b807f11421c7c3bb9067123e1eaa032c13b055a024c0ea949123820204833913710dd012609d809305a200c444488e9118100c6049817d10ea0f444564011812615cc32286c902c2115404c82df0fb21c7c3bb839d259227ec84491391fde007c017801100920f5c3f9875f0061012681e832709a64982008c30300c604ec156809302e21e6c3cb871500221e84044810924ee1dc48c74031923e007c03d809302f605f489c8fef2382348403292770f4e012438a8031011242cc2cf8e50923f44e47f791c127ba49dc93887a6922f024c16f817f02f644ac4398917123e0fec2f790ad228d23a6040949291570e3c4a88bfb131e21744428159012604ec1568bfd12f212444818645020a22ac48e82cf117602048c79155234d22ae42e888502b2024c2b9845b02760ab416f817f02f61b2c45287810ef2322c3f180dd0bda22ac13c88e897fb217444281590126026409d82ad020e190c21e8bfd123a1b2c4649193172e01ec299932b11752ff609d82ad01260b3c16188bb120602048c790530ee52fee1c7885d110a05644a8813b01261f1445d8081234e1c5c83391c103aa0b2c4814bed897e159258cc04116312f9e089865b05924a8a5cbc08122c92d9603b852f03e52d7605a801c94870aec8ea4971859625c40f292cb094d27060b090ca9323126c26e84db008a00724c6c4fd0cda194c08a498b8c9e1a324c1d0c50b4925ee1fb936892ef13740bd84c10c5a1e649f1852d094d05b626e816c89bf137c9e84017802e40fa2f1c0170bc525ce00b946c92e3005c874496f802e38d24b6c017240525ae00b946292d3005ca214967802e505a329c0170ca5258e00b941a92c3005ca18495f802e4f0a4aec01726f1256e00b921a92b3005c7c14957802e4d3a4aac01722ed254e00b93f4929f005c7d8494b802e4c32447c017111d224600b8890928f005c97f4945802e4ad24a1c01723b524ee00b93348f5b005c3d64481802e120249cc01717d924c600b8bfc925b005c66c492b802e37a2494c01719a1249e00b91329247005c8434915802e4772488c0171ba9241e00b90c0920b005c8214901802e41d247ec01720b123ee00b8ffa91f3005c7fc48f3802e3ff200ec0170039129e00b84a691e319942a148ef8fd221aa473c13b059e2122472c2d11181238e09d88e105aa20f447548e1907a228246fc13b055a024c0ea88d311c21244161886711c6237c46b48e18276234c16588ea91bf056c21e88c9040a464246ec17d1c99236e0138dee91b31c4c64881bb18dd23560a38d3891a305fc0bd94768b931b2c2e44571879215c2467c3c118891f1e2b687c6919b0b348d848c9857e515a1d7c497075d23160b1943891874e546d748b3808e290a458c0291319225636b935091073064633487b8af24be2436c64f2309214e25c9342909703949ff483b82be4dca413c45d1dc9202636b8b96861b01ac18647f1802e088c04990e68eaf05748664743887a45fa34cc5f72411))) (q (q (ReplayFast.packedGroup 6 0x134c161886307ae229c21e81070d964782008c17d01260124032809d0032004404883d10276020c14282d702f602840c684531d5a09fc45e40a182fa024c032809d0032004404883d111c102760088049012605ec0be886303aa3a9472581b31d890046024813b059e0044437809302f620f4a1d88668023019409d82cf07ae024c04c8011055a041404e839d014201ec8ab83871171028604e932b0a6604ec167839d115e019400882ad0ab6247460b83871235027602481b10926126c04e932b292e083a04ec06502760b3c1eb8083002202740848389131d027603d810502760ab445293010f010196041813b055a217c04e88e705921b2c4528847107e1e043bd815b0e5620341328533265601ec032935a813b0274041885f02760ab4049801902fa210c0ea884709220b0c42b883f01222124321843d10fe21da04ec049036205ec0be809c81071f140418049012605ec0be87b710c621ac0ea8ea5031a20f44334083809204ec156801902f60b5416887b701220dbc0418105044e211c45188650142485c6fb8fff03660e52041c049036204ec049817b02fa0b543db80831086211c0ea809d9d4a20f438740838cbe04ec16a82d10f6e020c38f801901220124049817b02fa026405083d1018202740908e48813b04ec16a865f013a1de48338093013205ec09a8229103a075c2b691451176155c75e4135812604860c688e08183377c0608df68143024c04c8019012201240bd88a310ca485c41881b51bed020e00c8091009204ec156809302f61e040418099013a485c04087591bee23b40d982ea813b04ec156830705d609ec47140838f021dcc09d82ad0126210c424809d108d012609d82ad01260124090885f05a21edc16a8849108e20fc421815b020a020c3b98781013b44848c740838242012442f87b7108e1cac04e8083048220f4422409d8242012442f813b05aa210c04987b7108e07540bf817d1d85020e0b881210092217c09d82d5108620fc0be82ad1072006404882d11092056c04987b7108e075408281350142027408d80830df61d943a386ef0e6e05ec09b82612516061c23e8243079e38ac12d8eaa879f048409d804910be0b5442180930f6e211c0ea817d0d0e3b62130c1210276012442f82d51086024c3db884703aa104209bc17b02fa14cc1058e4711ba096c6768192826b048409d804910be20fc3db8847020a0b4416a88430eb2024c0ea884902b60b7c0bf817b02fa04d442281371d4e32ec394413781260b7c0bd817d04c21dbc09b426182f605f464d825b197904d6090813b0092217c41f87b7108e041416882d510861d64424815b01260b7c0bf817b225609c442a80dd08b204da090c6610092024c04c801102760ab400c812105a21edc0488261026a218c43581d5079e4eec3bc90670eda08ac8ac869d10fa463c0808c42879f1b5436b8885071a220209ac661026a224c02486610276048416887b70032024413083d700220f3c38c84a10f011c6609d82ad0ea644ec47f838d1205128604980990e3e20c402392d6879f020433080190122024c0be83ce84c30f5c049809905be05fc0bd817d060e089c43788ed010207543ac8c471bfa37d409b826101ba09c446b43d782be05644374121809204840ac88888243198402488c1112604ec24984a10e96242424882c307ae25f44448107118202044908093013204ec15687191062011c3b887810e5604823b8c13b055a05ec9dd86d11c7a264a38cc97d1112041c460808102760ab438c87250243048421d87b88e97198402488c100221d2c08288888e97024c0ea809902760ab43ac874b08aa1a7c4c391ed071a263a3a5c09305be05fc0bd813701ba1d2c13888ea8e9705ec0be874b0edf09741308ea88eb3024c0ea813b055a1d743b9822b0d3a463a3a5c13b055a024c16f817f02f605f41468ea70ee61ca609b825f1db51986024801102760b541ce8889021219844c7410982760ab489e80930ada04ec1568387130e042463b439d82760b3c16a8920860f04ec47288a680cb0044221806484cb1914008813b055a0c1c032c38710b10126008813b055a0e241c3804910ba099442c4049873a024c04c80491302019445d888504c70204909406582760ab4167888510422472024c6c700ca01243ec892f189a11b4049856d0cbe04ec15682cf10de2294084c109277d012609d82ad0f0244ec024813b055a1e0489d8093013215b43ae822d21021dcc36384550126026416f813b059e0b2443788af11da089c48b8acb04c6235a032c8a90926128432f85650d8e024c0be853d00ca46ca387c09310820634422466187120042323c64f1ac919062fd86388c270814751461182fe05ec42643d78aca191a1cec16102b22202084c0930efe20043e3893f0886042213cc161018900c604c89c0802300c400884650b0e0e5a132c26523aa10fc4284265812620fc62687d7100220d44738842821314e429e856d02c20264369845505be1e043bc87d90e3e419c9eb846d018e0314840822d0cc2007c0de806109a21f8c308870e80cb01ec728403190e2024c11180110b0e4cec2b680650212213c42c8847073a210c1eb885f0d8e00c40828093014a116c09d82ad02fe05ec1b7884905e21e043bc8c8b20ce48e406e822d0bda099413c884487af1f14421439d820a) (ReplayFast.packedGroup 6 0x229e33d8683079d22962e0865c87d32574348404180820fa243bc6c10aca02b443b40b980de02e2444c889114a3e8430e8f9a914b186c30f8f9c8d7f1ab435f85a483af075c5d548a392ae18da450c0811445226e07980f902a922267b48f670c323d8a442c8710d5e128a440c65110e121fe86291d290fb04ec36d88910b4921de42f856490eb062c389849104de1b0425348718bca21be36c868c90d71abc352863690af219c42b8a2290cf0af415d8a3a90cb219415e82bb149521965c682c11449218e68082bb057a27e242fc95708b9092e125825690bb19f42de4859899e215242bc2c1170921562578d0690a30e24197484f80ca4312426d2db0c7613144ab40f581fa03d40aa48498cca19ac78c434f869e01e2423c65306a521165bf8b5304fa2f1a421c2e30c7e0072420c9bb139609f44de483f815a117241cc16b2452143241ac653084d0b4e07382d290670b3c50c42d385a609dc26c85048d6b1ad421648319d963cc2412d23f1e0d021e0128d7d010d206647983ec810f0094043480f8f820ffa26ac6bb0d5a18e20a0c20b028105d610585172879003e77d8ead1e0e05d426a8f09001e3c0a092c5170249202e03a807109a5005600a801309ee26323f4c7e9101638dc0fe8ee6901707fc1058e0286a714ac1a947eb88462352101c51904051f86329842c89130a840fb440f871e507c286430385c619b41e7400f9dfa3bfc25985170606103c2d487e109121e8437c800e869b25841a680788fd3379c74782051ca51f9e72c8def040a3a6a3e2cb0916060fec5824435888610d451947b9821e00721f4c3e923b11e6e15793688f330b9407381548ee702c405383968ee305940558154875f0cbc1d7930483d307a4087919d0de11dbe25f935c88971b74225847687cf0f9c20d841d079e001468147658dba113c23b43b9888a0ee23b0c03f007605523acc1c3230d0b1e2fd84070c7109b632882c70d1d034606880cd01ce43840aa848104da48ea3a5c07302a91d1e32282b91f6d1ca67a981c31b8d16d62f587190b6616d42cd85a3079d1c669da85ea830712dc0c14005800a2c62387c00512ed137e00284de8c53001431446fb800a38fa360c00528f51ae600294868cf3001433c426d800a09b22a3c0050a8d07be00281ee8d67001460846ab800a4fa2330c005279d18fe002931a8b7f00142df45bd800a4f8a2ddc0051fc9164600291168af700149fb44d3800a4022250c0051841127e002863e892300142de4467800a245201ac0050069118e002882488c30014853445f800a327a22ec005120110e600287988823001482243d7800a3f7a1e7c0050d810556002815487731b148c4439d820a19148f74395800a16fc87c433392ae18e2114c00516320cca0dac00502f619d433e854d214e129a0a9c4ad073a175a09bc5bb04e9003601b817b00d60072002c137000a1174230840b19d5001600286ab0d72003407d8638826f04dc0da414f806e071c8a64149857e1e1209bc3f5026e33c422e86b908be477c2284141a02e009493240bd892e123c284408587f64c940c68b4e801b04dc678845d08be17942284005982a052400281bf073e04dc678845d08be00341b5836918a6355c17f8394801b04dc1b18cf0800b053c0a080ff001a182c6068153000a33d431890fb193231ec11483c52731003622e86b9000a33d440792e7112d00166068149038a0014275813719e20034620837118f6021405e861b19310e5680b873b0fee12dc18991451982145c9838d448613041ca414153a5ce321a0a4cc73183a054c0a7845d08c205040a483951a3a0c2420543ab8042337a184d2e71a36008430583ab0c6243ec69783091a250eae0108cf5000a070c8de439da046202a1cac14f02820fd407f436f8416364a189c1ff25710c1e26e8508850f0a1c3b042eba6160d4a04fc09f1781003e9fe800f0755099625d931484c30fec5dd42298b5216ac64383b918d9089e3a088108143028451d4137826e08a4113845d08c217942054229845206d4675424385022d6a114c1370bca089a05eccf5017a4abc61a41378d561acc2188227026e1a2a113c229044e4c22114c45d08be127c114843308722952114c45f08ba127c528843f149d04de09b824325ce08a2121c3c307820d946ac42299b0a0f341b28d48826f14cc21886b30d56117422f8463044e4c243478557055a08a45228a3d148e15ac09b82d1170d08a635986ab0862089c984868f055a155c299845d08be118c114843702ba2f4c5f4856b17262e1c369845f08c22f8c12188050fb211bc1fd845317d5090e22f846317a615ac3698590845314cc11393090d661aac218868f08ba155c5f7846308ba2f542b582ad05a2457c5c4422788ba117c11392e31489089e22e845f0625075e9988a2e83ab026c2b5853d212d06d622e8461176905c6009805c826f058c5c9413587fa42ea090c6b70d5215fc2bd810980ca18e2060c83311b1028699c8a22813b39140fe8eec810715342ae895680cb179c2ef84a6809349540e2902a80230124049813b02f6004403282cf0592020a032c065009206c400a817b02fa119a032c0650092024c0bd809d03fa39240c6883d11bd02760328049003205ec0be80911bbe37dc0d98f98810723b441e943b11a501960088065010604ec15688c11146)) (q (ReplayFast.packedGroup 6 0x9c3f74e0b8d0e468a295c5270a5536ce0fc8db2913b360444e4bf185ca17f436045958b2a2fc2704c6d91145237617288dc9c0b3be47318d992341380e14e8dfda56e0932547d06b151d37ee884908f0d2937d616a88849be317f46894def9afa38540128e669afb00a46be4de983ca04526f3c60522a5375624a848d0a11374603289149b970b3c1104dbd888210fc51d4d038072340a31ac6af0d4a18d26d9cb651ca136c61e08fce9b5f2a7456182bf13dd36b615f8b609b234f4c6c88f21079a3d0a6ccd11d1e11240e36c89029b230f2c1e48f22836f3ae47a581b71ce1363e24785649b0b2ba457a4d819d3e4dac78286191e11081e7108e73040e3c526bec0271bbd359608c8f029ab3483c4964d57888a456a6a4ce6524ea3c2a055d24b006e491405582389a8b3be469dd2751cc52e5e7378e1d040e3c421d7c497075d0c0e3708302836b15740da4a9985762e5a177c15b05dd005e69c8016826f170c09b4313896e0c4a0bbc6d102ed04a63db812892db48144b649458c0e2512494cd391251241669c89048ee32a6466541e982ba41e2057c0af03d10b9e173877084db1b7c13641358d9e04d269cd1a50021154e2a9854907260044253446183161182243c15923c10bbe22b82ee860b121c1824d2f8d9a444a68ec2bb1c09172e36685ca9a37082ca1e4d13a5360072448c13b1121341e80a81a1238934067338f270416385267bce6f24ea3c825c5c5ab19992d1e93481e5238924fe1c98011127d09fe75881b31ccd090e1218b4704fe2e2a648d36121aa324453148fb84ea4a6c47d497d92fa05ec1384b4f8dc2166c00a83ce8b3b165c2ce84dd169d33d6138827702fe22d24aad29b12a92a1e5608a87153933c616a887099db079c10d4ceb9126253a5dccc2115621e1454d410989ee1b844b5810895331c4c0d98c66945727ac55b82bf1535284e515827f142527e607492070d762fc24f3c9f913cd2a0e5478a8304fa2a5a4c9c99316fd27e65dc82bf05622a624f3c9f913ce27a266fd1cd02451a065e48a3516fe1a0451a919916cd33669998013262133465c183fd16f1333e2df883499831e1405082bf197b0ac45b6493f920e24fa0c6c95b05790216042818c997750dc99b418d967206345ab4cb9942a0afc5a24cb7961225be57a827d15c525764ae83ce90ff140c96f895925be1b6c35f90e512de21fc23185e2995f194c48383ce917b22f41e74ca78dc225ba652d37d02ca1d843b881aa993f1b6c3484c9b960a035457a490392ae240c33a83ce993301cc00e4c9195c62b64a1d8af499172b9457b943b15b5321e3b081aa98f739948d08f0a95d70ae45754c73821e1eca637cb01160a0ff45844af385622bca636c6510579314e358869095d32c2c15f89fe92131abc4844ae195c22bec13d8ae8983b0b8c60e436186c214c2624c3f507f650fc5344c4595ea4da45824c4195ea2c14581897b160125664ac85f90945213e2ba8577109d2f0e0c581a908c31c4c2304b6396c60ad4512470b8e1610d451d84371785308655b8ab1088627aa60ec7b901e930664b084288d6b051c35a4c17828601e447d4c158222043c32e4c11814a4982606c443145d301e16b8bfd848e45a2155c3f520be4cba14bc2d7052e0aaa5fdc5bd0bd52fc635593ef094d2fbe850842e97d701e408782d697d304ec2f1868c93cb27dc4f2827d13d10aae12382aa97a700a42688bd297c707fc1058e0897a706dc42a48e7849e239a5c9c7b905ad2d6e24584970bd52d4e1e59186969f0b9425388b509224af258cc52d079d2a3654d80d515611e6e54d8ab10f362a4252cc6e112de43942d2863714ab15d40324a539be2081472d4a51955a2aac1fb8ab09497312467b820b18cd29269b08f008847050c1f98423076d291e5468aa704fa2b4a51ed08d1c5d28ce9bf8f26856f4fac0f842af855e2e1415b8b60857b1b6c34642af857a0abc5b64a199cca0e7c785428b9cc607ec7624201a43a0a2c10382011c9517062e08256930f07e492e898693833bdc70882071cc526ee40f8e651c26082c78b4993978e2d4c7718a34931f39bc1cf8f20931b398c1cf8ef8930f32dc90f8c48930712dc6d8498186d2507a4bec8b504e925e645a916892ef03ec0e44975820a1d5a4afc0731a752546127948e929b11241d9493f8a62129a48fc91f039124be03981f4924312fc47f46258d9a189225ec4b9097a45d4751491f89ba16ea48ed16d014e02a448dd2d70039246613e8b20922f12fc9ec93ad0d0619ec33049158d6e1aa431c49138c0e24ea486c6550cb225a245fc4db27dd104620888be921314c44b148f58caa0aaa454c6af11e907be45481ee9207255c31a49018db64bda47fc6c10ac90a6e296829a91eb14c445a48ef8db61692476c5f9035d23ae80a91e485370a6c0f848e98b7e4282473c2ab05ad2396370898282a304fc0a880d291c70a5c15548e1800a0cd246fc761034d205e2f8881691bb22d41e742978d5e0a5c13a48d9807606b246bc01312bd0a5616b829522d1234e36c857a82df0da40b748c18af2088c04982e70dc2255c1e748bf8caa129a45ed1c70c06129a45dc5e32189106620c853091732fc45fa8443149122de52c843f14a522d63028601094d22be4b0842c8a5714ac1e748ad8d9a1b3c5e248ab80e60362454c29902a9) (q (ReplayFast.packedGroup 6 0x110463b46df904a1c0486a435d8bb60ab41ae811905520a540b3906120aa1b7c390916b13ea01ec56d8a6d13c635ec539472182ce415436f872114da29c453789e314d21ed44ce47218e42201e12a8d808f6b0fec9eb87d30e4a1ed417b8a728f6b0574221894923191c8656689f715a226ac63f8ad28bb70a543a782f50bb63b5c5368a7113c6298438387cf2122297c53383fd21b91c1e14a909901ce03a457745db85ea04ec1ae8119052a0ea44dd8a6d14e2278c9468b911b02171453383fd08821ed47a38e1d06de39ba2cecd81159a26ac5608aa513ee110415d8c768753267c380435d8712046414a90e525b647ac1c98a6315622ad44d18aa913d62a6c367809b153109ce76f931e829b03a461593ef035904661548119029a0db48b5414d8b3a053408c827308a604fc14a874f06da00441ae853309d60ea42ed8200875329b4537899d13c61f3c8878437188629aa139c14d055209cc8b5839686bb12fc2928b0f12ae1b6431c8e2f0942178a139c36d023305342ce84eb05520a54139845306ba44241d4916b1ca229b4537899d14c2296c0b0856d0f8e4bc440288070e3e1e0c641913b0232278a1d4c35d07161674229814d04e60d7415482950e9e02440368b13070a0dac26d85090982222c9ea88e71dae1f3a1aec59d08a609cc0a684eb05520a544da916b1ca229b4537899d14ca298439086d302c215ac04d86eb0752007c2c9905d100a201c3bb8783225244ec950870706b926d614a89b502ca022c67549b5829a0e5a390ca6f133a1c845324273855227d4380859d08a605344da829516ca122c24684c11626222c1cb8c49070a0d5c9ea827298930cd49968ce496cb27d40a6839718922d9418391fe989316740a689f505520e5c589850909b60e125f7c17d1cbd26d60a6859d052a03a483085fb117e42643808509098218e436c827384e61f3e5368a61133a278c9fc8a7284e7207c139414d8b3a05341c980110a9604220a6c59d027e0a543e7814c88bb1b8474d414d89fa053422e9484829b0e4c00889150bbe241a09fc13f029a03fa22ec4530726004427b84fd012201b437b8a630606117416b8ed691530e4c00886e101d2417c2fd9475058e04fc2db8caf24991f3e14a859d07261c043e7874f071250dc5318a4b0726004427e8109093a14a4296852f17de48dc72a900502f3274c83d8d01076e35f41e583170f0e1e443d78741102205e23e7c39300221b84074905f28ea0b1c09f85290b6e254a37bc6af0bee24fa2cec50d0b3e14343e782a9052a161c88586f70b3a39445368a7118923b447a38e6f18f638722cec7cf0552442c37b943f0726004414a8091136a01b482586b711521304997859c98f7146468d4aef95b629b45388a6114ba29a413e83fb1e012b6e9978da28def1f3c154910b205a1bdc64847cf8f9e14324fac17d055245ac4cfd09900d623e23e7c59f07261c0414a8a631fb248da37bc1671f79167675b8e6f1e923c046df802d21a50aa609e90f2852f267c4d54295a47a2b6c1cd817b09ba4df407f813d052a12fc8c085090dc20a5c8858e9117e2167214bc52502110a561cd84dd26fa03fc09e874f110632940c58e5d15b6114c4fa8b130a121304261888b052a1bc4748914d21c2234c0518e55052e0aa437b8deb1b310a5656d839b09ba27d428484c11116130c58984530e9e220c652860b0e022bbc63d87cf0bfa234c14a4c7b9cba39546da882495df0e6c4fa874f11061374652937d0e022b6c28484c1098626ec3e789bb1cba114ca458e051bd62bbc63d47cf8736137456d8453031635b43e749f5873613749be80ff027a2b6c37089f5221606a474dd0e10bfa094c31c49f58b362b6c4fa839b0dc2220c0c584530e1e222c163857b0f9d27d61cd84dd26fa03fc09e89b509fa397430588831caa2094870902d0af21c3c8028db48f9f2bd45828ae3160609ec4fa87ce9d2b136c47043098da60c22589c91509824b8256dd23d0a1a39741cd84dd21864df486884c1098603fc09e89b518de39744128e5513a618746da49b58726028c380910b22991bde5898af715b626d45888aef013215b437b4e55849e26ea6f5d105037e39dc1e58e66840b39546f582051d290d3e7e6801d069e129a72ece5d1e011fae3f581549803128425342779c860cbc60084e304ed09ce55989a3156230848398ab6808309cc02082709d33271c0408a349d231374a2f4e8f802604543b04e8585860bec92b4e5f8a520192729c4c3060d37ce95e902c9b6b274c68083cb1afa424c2d58e61037e36d2309cdf30c26397a438c4af096a3e2a294c5290a5a10e2407c8710d5e477a2edc255122a394a11ec145047917563c68619101d11f62ed847d0ba939766df81bf1cdd35b63a28d6d00a90fae6ee874507d60fb42728d6c9cb717f496d4e598ada446a729cdd5097e159428484d9114d2e365c684431449363e24e8d8e9c9f2e0c2788b809c9b2adc15f89ea9c972de45d882bf145d1cc624a90a90e61391e1e583bf1f1d39164328b171c7f2bdc15f8a009c7b360455a44e98aee13a2356c6bb0d5a18f271dc6e3289138de35d86ad0c6d38d65318b0909e22c1a717c4c50d8219d42b243538cee193c1a983749a3302ac68c47eb8fd61ae20bcce691cda05e47304e2d9cca32d47854e2b8db218da3f7c4af24a6) (ReplayFast.packedGroup 6 0x721f4c6db07d126d647c8044935b22d482549ab873647ac4cfca9b156a2a1455b89eb102e2aaa4caca9b145630849d2474b95ca2c5413e8af68a8735742a140bf888202fa037c06f0e95261666a839f18cd25662a190350305253607989038c7e024247ac5fb1bb5239e19a88e100260452464c2af15ea2bb41598b0a9153215c6c243e9872600441f448a18726004452c4889872600444ac4575872600442ba8577117521c645089bc85570a7c15546f78bf21bda431cf191e2e199478940ed9d5e06e46dc40b581da02d22e0c5c10bb5211e1cf8dde8f9f08cc2c388470f9d02d605a934090ab26844ca82bf1359185692f8b190c29211e77c8ead28e23c123e7c7cf1c51209e80d8314900f052c60b47cf9b42389c0118df909a238a442a8e2689e73dbc7c28dc91d82008c73f428b94c24da453640778a5e01dc42388bc827f04fc279818b0e2643949c7874f051647ac403813f21ca4b6c3a78f011e8a36fc9b081c50f9d201e09f938f21ca13cc0c587130e9e201c145c6e702d2209c1454807827e439496d84f3176a2a8c90347cf953627ac5558ab121b239343dac705235d13ce09f90e525b647ac825936105521d2409f90e5031f412c119858714ee2a1477c8db71d5a3c140c78871004600b484e84f28ecf0fe4556475388d2400413c89fb013229e22f5c393002223f45af413f871e04fa2cecaaf13d62a6c4648ab68a0f26147b6445d896e300c0c4413f82320aa409f85eb09ba141c22e81a90b36442c5f7859c8e0f130c8614507a1f6141a1eec9cf07ba275c1fc89de8a0f47ac08c81f90e0e13043a993610e4e141c67b4753823207e470247278af23562383d0c30bd743ec2f546df9f3a3e441e28f968bd70e4c00885eb194e13f4454874f08ba1b7c084849d21420e6c52885750dc2182c09f81190e0e222c39086b31d6e3d247798f211e76096c3b3472183ca4d4a383c25517de086236fc393002217ac65384fd11520e6c5288f00854f23d410882a68bd70aa43a491eb023217ac9b085b3a7da42fc12782190b660882339c8f9132117ae780839b1fb1176e12682568b3b1b841c98011111618e42bd896b0b3a06a22d9c21123a24a722cec1e11d2116562bc896c8a0f4d84a1f8bb487bb0ff41fb89d88537194c22841239eee18647bc41198232048c91e8a62840f2b8473e41198232048c3a782a902d203fc3cc80e527ca05e61cd8a62824705e408c8981024505e6091811902f218eca0f836b04aa26ea0bcc1230232507c1b182a90e9e04640b4879901fe03949f2813f187a3a54091941f07360dac4dd8e51246e39541c78b13017a08ec12a90a11b660a6c21781788247081c091923d04aa38f21d4c9a315362aa438e8ab28247048c1b9c59f0a19048e08c8751040e0ab461e874f055205a407f879901ba0dcc8b58825246e09544e9861d075248f465589e5158a2a2c56089ab0bea0f241df80810246367c6ef872700421eec94483dc8753209491b89d30c3a1d44154874f02d21e648b580ff01ca30f49f2839b13ca2b044d583c9077e020470f894d1c350dce08c816901fe0394154874f0f321d44493936121a90d764d1808113d50aae296865c852b2acc29e8ab68517118464342078232420c3a782a902d21e64145916b052a270491e8b97040e279430f8aa513560aec0408e12852b04640b4813b0bb6167c3b2850685170aa43a7811902d21e64841813b07524d841458ef684ef4fc413b4119852a04641ae853305560dcc31d85c50ce616545368a610dae058ca258a7313c60afc2218f7f22b629ac129942d14bd165608c83730c76179409d859507260d7408c83730c76131458785eb0401165608c83730c7609541ae811906e618ec2628c09027e1654008854d120516561ae811906e618ec262860b05560aa414a88631e2a36e473280210962427c7868595275a363c00b8d5f07563aba2cac0110a9621321b9c373052a29c41558a6114da1d3c4f18a67088204d43e987dd0e4a1e0c86b8a5f2092313c13e8a730e0a29721b9c6df0b2a16cc1ae811905520a54344868722d60dcc2ce46df852a165484c80e9265e27d47888ed103f639ba2f5c1650e0d16561ae85b30b2a1a1c15682ab02320a546c08acd0e4227da2cecd811b222b022cac5b305560d7408c82950b2a039c2ce84c504a615344be45958556046414a859d002216cc155835d027e0a543a7867d0cea13143428253054e15342ca932f1e023d0c78893a313ca110415d8b628b2b03a445e85950d6e50d477545b385560a542d9909901ce03a49978a488b6716cc1558119052a201c36f45b385560d7408c829510c61b7c44484c524da17ac2d98ff5265e3c4236fc863159a27dc4d58aa515a602042218cdf0ea50aae17a8119055619ce12a863a85570bdc17a82ad02ce0d74299829505562ad45588c2113d62adc555815d0ce50d7608c835d0c76095436f8165055245ac09d87078116253a36fc35d023218ec12a835d08a6004408c82950bb622143e745db9dae0ea44dd435d86ba176c4fa87068bb7176c08c82950dbe201c53846df86ba00442ed82ad02320aa414a874f0dbe1ed43cc815711ce2b3455289f713561b5c3a98a99010226763c0812f2601239e47383a91956187c91b48e79b46187c76a47b5855a27949d182551b021c8655289ab1582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e214ac29514c5251e4a38b0e810b14340d393611e023c14756932f010a2fa25d9cbb31561108675d8a6285d701d421082ea913b18ec0bd8ebb113931069d88798886f10dc5584c178c3e3582601d1e503992ffe6ec8e9d1f723f724c1c9831cea12ac73941fb8a3207ea32bc42b211e07d432b842697c72ecc06a8e4e94a7378c5298be31bc524be9358c7324d10b9e0458b9300e60d9410d40ab80b602aa0dbc05b036e02ae92290a901560b9c24a892e97f7043c4984bf38ada44925f4d32f17674e2c5e24aaf9766027a21bcaaf086e27aa5d9c3fb146210dc5d94bdb9e4e2f4e8c38e74977307fc706475382c21d4a578ca03163a0ae457846f38de6399c2588f24972f12bc1884847908e38522eccebf1d6237dc2ec8eb493670f341e08f40846f442c46c8236814b026405289b2972313145fd4b6588aa116422d8bda969f2d3c4d64b638d6e1bc20d2c1a51a252d3e43a89788cab3cf41e28f4e817308bc05c454f8a9e217a143c36906b210a20eac6c703a907ee0fd8286854f19541534a4b84223a1247ac0731c051c8637188f48cb319643904987930e292a24dc49b194d24d60088393126921de1c988768be71b4c2f94b4985d23302068c0d1201925c60ac915692131adc4844843828e2d3a211c6af084505fe0bf884290eb05fc43a45b5898216d23dbc7b712e1259e262896695d3341c7214a658db22fa245acb492745219e4338ae881b344fc32791fd01b1201e45a880690cb2994785470d90ca38fa03cc143029601e21bcc37925490766030925b0e1a07625afcda91b560f346d34017a75a363c00b49559fd63dc24a3c5252146465a491c7f112461bc2403c807128d1d36907819f0d6e25522a0c6a70a8115be2b7874c9633039c45a89468247048c7ba4b159f123e0430c8f8491ef39bc47b8e768d6b125c35a8cce90473b4c4118f3495f300dc02e49d58e8a1a544ea4aefa0323882560c19715812bb60cb892c95cf24b40d742459da23c447998ef3048a3cea572c4730dd91fae1f183e10fd52b862578d7295b739c465a8f22885f258421748f7877e23da566cbad09e22eba11ac23525092b161e6918695873a3c0d54235a21208d2059d32d016602dc1984235846a4fc42458d7892c7258c90348bf917e01549ec46618cea19f433049b5936a0072560c23112592af60ae846e917316ac70748b7917222dc220844517fd2a8672491a11d612596723896495273c2c78c8e2d07963c42543cbaf155613c45d648cd9e3e3ca41e18f22825304a44664327805e133c1e9832694f349d47944a6fa3ca37749424a65878a3c3a530c3df0769297e6c98f1a920b39dc6c98f28846b44249f88905275e08d21ddc3bb1e3d296e3f886f094371c2c509ce711b263c8a4face711e96070c6e048a18fe208d2050c0a1114236b414282b9014127965c08bcd057e28da4eacd5f034e4e3401d83848fcb15b43f243798d520de24cdc9bf13aa0afc4cd407980f223ca444c4bb0ba60622347c8fd0d1d1556444855513c915c65d88a2f087a2ea2152c2a50ae127967438e8c914332f45c248899d3a3a4c74448279d0649d47c9456f9bae373c1e18dd2854b15bc41383cd0549209e2b78db11f6517ae07483ef0d4e17aa3e7cb89148a0afc5f945719dc215c47da83bd1fa11afe1ac804e8bd71abc35b88bc8aab0f341e08e968a831abc35b86bb11790a961e18fa6839f091c5fe86af0549063e4138540827f22843e7813f031e15541fa84090bd647ac0e7879a8bd7063c161813f0bd622242aa840907ea1f3c1c981cf0d7d0b0e16190ee93b3361462048a18ab617aa3e7c13f272517ae0c788a1027f04fc2ad87ce827f063c281813f0c6213dc3e784fd0bd60e6c4ec49a5872627bc4d28abd158646ac54949d988120fd48f589948f9f063c28181190c5610241fa83930022166c8f5839b06061e6e3cd8a628aab073408c442f8ca610ba279c9d913c9090e1218a8685fb102c3a742978b4a223c81b4233974609f45a5418fa3d6063c11982fd071e073c2ab813f26c2390c205418f85fa073c11982fd0db6155c87290f5031d08ce17e81cf23d60a5c2ad90e5071e412c9b0823314562ee214bc38f05fa0e4c00889f50aaa152c4d682fd09e61f3c17e81cf23d613cc1c9858727260a5c6fb8e151c422f4c6ef49f5839e04641fa91eb0726439482586bf26c208ca4ecca13050209ec50d49ab942a09f451c4297840e0a5c04089e484c7058413146ab90e2475474c435d86ba298a279c36d05fa0e4c00886ab09e61b6c4d544f385fa073c8f5836b00f64e4c872835b20960e3c2798a4713ca4e8c36484431af6402c4f382bf020e44fc55044f385fa073c1c7939306d6161c27949ab92861692355c2fd072635a40488067039e1aac08c46bf95362adc55889a31eba298a279cc2109e51aae35f889a8b6703a435543ab9e0e3be4731836f1c210bf62cf83ab039204fc1fa91eb0b2a16cc17e82d513e90bf61d581c90b3e16542d991c3027e166c4ec89ab05fa176a4d5c59f0756072409f85950b660fd44d549f58736267a4ecd3ed224e2d6c110821909b2127c94e43ab875647ac1c7839b03923f644ec49df95f22c6c13e8ae693b30e6c0e4936114c61e6c12390be93af23f434643ab8b3e398c7838db71d5a12dc1d54229800a055411489cf8162) (ReplayFast.packedGroup 6 0x216c00e80bd21f62454445892d029e40348d680f109a6176c24082ad0e1a0e44184405785b60334067805b009605940428d03015603a43d98057024e227431d8d81015a12045fd8751244a4a6445b8451036e3f647a1412782ca03a43d9805b04aa094c09d901517f620dc0a840ad80b6212c1c9889d0c76360400e848117f601cc52d8d5f1d762b245388aa515a22a5c0938a8080af012c0b280ab05b603343d980851a06016c067884b072624b44198d5f1d7620fc164825505aa18ec6c0805715a62a944fb8a97088a4a1c62740ab85b64b94042c2db019a016c0258165010a03a402a87b301a6481c8a486a70bfe48b480e8485041e2182042c14d05b60334067805b0096212c0b28393010a0d94802839106c60d5424784930992428431d8c1901561e640568e3523ea3d12055c48b035a3aec7ec92371e021ff49128206810b053416d80cd019e012c0b2808501ce18443cc882f00e6043c1d992991fc202ac12a82011a9102ae31d8d8116122ebc3128e50810b0b6c06780cd029a016c07884d3010a095409d8bfb015605460a88420810b0b6c06684d3020203c40a6805b0096212c44e863b003a2fec03980ab1a323aec0428751244a31da042c393072202120a6c2db019a016c025884b02ca090c07480550f66034c0a6920722923aec2ff83b710660b8a121c2db019a033c025884b106603c4269883f05aa093c19a824307624cac173801c866b016c308922f04e201cc35b860514b6454a121c04b10960b6c06780cd09a620fc12a8335048520fe09d8c99042d0cd602d884b1a720cd2121c04b0c760b6c06684d301e220cc02d8393248a090c75d88930e1b0b6c067804b1096007424080730766189410d4335866a0072312c36905490cd60ef8d1885b7012c047811902ca03fc16d92d717d10bee55683f91569023e04782db80963f4a0a8c9bb11560802069cc5528024522054c4df0669029e85e862480af2a1c54e8a7b13de2afc6d78bf2809703ec02b804b02ca023c69b80d3014e02a40a888d1003905460b2804b011e054402b845308121c341fa839305f6220c09d82db1d760b2416a883e91070594025808f12550bee9d48d0d11bd015e0258165011e0e2c1c8840b01d2015c1728c7304ee05ec065882f126234343b0801c80af012c386808f07160e441c983f51106015c06688ad106614349b082fa915b2ac455a8aa913d62acc5558893150a115445681350ad630742f887d10fba2a443c19239239e2adc98b8a9a91071c340b280d31106029c0548a6c91071c341c993a690ef158c1ba9291290120fe4f3931e902f2d3413d8b78891301cc46a852d09111d2e03193fc8e6727ac51c84f1146d0c265d58bad145e0c245d4470d8e1a02a4053805b12351c36975804a8aab1464a3c44a985ca12a2121c50d04862aac5668f0489534d84665404b81f6012a242c481076d0bee5f18f0485c7016c240811310c1032e9c29014815b0d948028e51137612344af408b923e0742025c04b05f6114c20483f501160b8c441879a811712a417d8407071624741b6836b0196012c31883930aaa03cc16d86330c56102444d808b090a114c0568e9121c2093c18d89d8815b02b44ec455585f60e4c25482db0c6618ac318804b123a0d9c203907b01e60e4c05d836d071650dc045818b09ba1c4c652848514664e447f88830895348f402582fb08a61024633404b89524b5c0d8891d06ce0bec2298409080e01ec0b28393017607440e486310c5618cc27d850103161c4c0798877107e18fc1b5838b097a0074015819715f62c2c025870d0e65022e045838b19760072254c2fb03a2140427d86330c5618c496b81b1123a0d9c06581650726072483d818b0e2603cc44d863f003a21dc1c5802b090a29ca17dc39305f6143491e84a9244a2474065875105c2226c0808c7689530e4c17d850d247a0bec1fa839104e5121668a855485f7074448e80cb21f606c403d83f502ca0e4c05d81c9031613743898c9d0a0a12a426084850ea20bd4912922d05f6102c1568a4b049e1b0c3d99015020206bc1b5802b14e61ccc501874b102e17345ff481796364104502474b963e2c748678a068e672c445008d7b162d12160e883930392137428284c1095232740c587132882247496b90fb03620fd40b280f30c7e0dac00e802b032e066c2428a730e660c6c40b4733836224740e890fb0392062c389816501e618fc065839309ba14142548c9d25ae00740159441032e1214539819b0722226c08083f5055a2c143a5873315e929ce9c88051146524760b2839301a6029c054891d05b6007248eca7308a6247420483f5247a09ca539c393123a14340b280d30152029c91e8a6d91260072495c92b01a5280e5018441087e281a2b7d19504ad155646a82a10c29012e2b7804b0aa929ae5bc8b4d04fa2eba534cbcf170a09f45ac481796022b8c57a8b0913fe205c58544bd897a41c2501cb1d088a280a4f1cb8126d22f123feca7314ce29b44f18a690ffa29aa63bca63156e2ac44f58c210d920b043ab4c739c8640342054afba1424b0c474442b8cb610aa57bcb1126d22bda4efc9df146927f665b8c9a93bf4da4511474b8e96277c9b48afb219e27f2215d1e90855319e1fa827298930a743594b8f971e28a2308c057003a05ec02d82591d7618444984be98116)) (q (ReplayFast.packedGroup 6 0xa8c00e434d8376156436d895d0b490a760dd84f90b3e0e4c00886db08c60d320bfc29d006a05fa47fc1bb009603f42c84347868e0e12106c20d204d178e0dd84bf0c5a189c27d86c10bc623fa4c2c49d0212470a42ec13b0db2014c42e8bf112d11f960dd8a4a8e67012c4e142d99c6a1ccc040835d13ae0b6216fc2df0fc91c4e02c87b88a33065c45044b1896e12c47a84279813209e2172d005091e4942170c355070906ee66581bb19e643ec28c41bb89d606ec66385190e26062c17282e11366094c12781cb130e38dc10383b1044106ee28c91950e26096c0dd84eb03160b9467e8e370c36072c545477180b2007228cc771130904965ad8124831f14640c74acd89ba37ca564c4a10c792afe1ef92a69353186c0e292cc890b12144d44aa786ea0e249824aa582b64a4a4ebc4f1139108b62b6822c869b0fa427f867713ad07ee25b81fa803300641a6484d8b3e2132538c5e514e1246e09d891a80af12dc02b4143828a050a441c9b311052a7641e8b1881a7101406940d98ac603621f4c59f07d12a5e025870087af26cc1eb4a738dba29ca547c23119b10d460588350817300ec05c45f382c217ca03bc17d00ed0d4e33a8352869b004c1a640d9889a0362491cd39124522fe2cf88be920726cc48149d78276275a542c1130cb64d4a540c44f273929ee13b8c2a94e7193c9a44a7185aa237a476c6e30c7a38ec4764a6788863134437906b0fa614cc0e98725277a086a0f4ca6703d129b603d947d16c1299e8b78b6094bb474c281884e8d470b7436285f10d45292e03781f2944f4edc0e84a07940e1b3c3688b7e940f2f1c36b8b82940b40446048530824b0dfc684405780c6304c092851704160b8c21e805689eb13d484d83a49407071430f909e85b706fc16d4a018a8e0462479c8d700b90f561ea8ba6916f072c230934a90eb405443a8e4290c73a4409f46b9829609d446c4239a21608e445b81ae8d1f140c31984fb0d1e24c2093c01d000a23cc5ce86b881a3218c09380d081d703ac1384955940225547c44a0194023df41e28f6e94033fac1e18f6a877728041dd8f2093ef3abc6dc802d13ed28061e083c71e75134677b8f0f1e223c2c7578f15077a134430f8ae093ef36e478b8f0b13df12d402849e98dc218e24d9c77106ce26124a6d0fb027d19860ce89ac8a9313142a48660926312fc9d681470a0924ae4e891d5137d2486025801108ce253a48fce510299051e319862b1241050e0a1814703dd24764b083b692371ee4848418d827617940c648df90ba22121a0d46f12750bfe80b87370f26145c0318341228a103417f4061896e07f401280610e760622469c1b105ce263a468c171012123362ad8118916f13e40e848ad81de08d2455c50d218604fa25dc0250382174c2419144830f12ec01081bf030d227602593aa9127071c443c03700b9220e07c804b12991c46a2c8d24831f12d40c74089a4f249eca34406180c2400c38887f7210a022415c92b890f701d407a486f8c8a0ae48a74861a262420242ec13b0db213ec28089d68cff1a9c44346778cfe19dc2de8c0090b7256c9c7484b819e164241fc68b107e1934325896890930e1c982478b8f160c5a32ac8cd1366195241fc86b0d1520e613b923485c7009493782e2906f00940108d9e90672bfc57a89b10e3a2c1a2e9c4bb0ba6061a35cc3f107da1a9c357842d0d71131e1b484c5097e18ec26388331b222eba419c4c5097e3602417ce7b0c3e187475042a5a1420a922cbc1d10231152636d84c10cea15242cb885d18011ff68ff93e68e331fc443d470d8bfa479a35dc8d30c9619344b480528d5b14cc38e41ab835604fa0edc51903b519a67b792751cf118d672b8c4e8c4b4d7c3e3421384262c3a308ce79196a3dba2ecc2110bb516d677c8e631e063c241e68cb48a3b130438c44d59e5232d473b44a98d52314a249d001018512161c989a28903004c02ec04b00b910866ee83ef16c64a1219ac3c11b990c2602c874e85cf140c1c78bb485c700947f442db804240ea16cc9cb010228e2155c2130556160c16592ec85570e2458742438c6216d2107c2dd05b22d120f1cddf1b3e070c71041b793d22a3c55341938276147431a808310dd05965138b8e828302bc00e41278cd221247aa40d19e9a199c7a740cd89220aac1e740c195d62bf205dc4d1032502b628c8ecc811f1aa4358868c80b709c46f3916880af12dc8a18c1280970e4c02b82e50e26023c02582db00b6033c05e898719961dc49548a5d04b6331a025c05705c2012c16d805b0d5a12a2047c04b00ae339c35d8393015a023c02d80bb09824d7490387710722294205dc05b0726135428640ad8096015c673808f00b61ab406083911fb1021612a822080af012c1c9884b05b6016c06680570a1a02f46ea885b003a02b416d805b00ae012c06683930a1a02f442d8127284e021406789150176053c39780d10de102ee48a805b1072212c1c9885b003a02f409390a100be375487d80bb201a51ac2698bfb00ea01cc2ed8beb0cbe477c2ec8957097e394470088f71f5605040a8ce391c2905366458a66824f03a42429474810b0b6c066804b10960e4c02d805710b600746ea80bd0a1a0214056c4c10c4e18b497083cf0bca305426940ab8592078c10b408585b6016c1c980570a1a20b4066804b1096) (ReplayFast.packedGroup 6 0x123c9288c7d022e356a198c1851a7e00141ba40098cca12cc66b83550011045e105900e801343ec634845b0416403c6ba80fb1852002408b42eb830a33e2002c3df06fe0cc45b282eb08ea00121c0c3551ae1045e1058116868732fc1a18d42865f167442f83b707c2106c0be41858762111c67f898b06b206141ff836d18a20da46a794090f4e1e8c3cf87410df2407c1978d4707864402197c381065e34fc22d845924fa0c8c190903d1aa600bc2668ca30b3e14240e38c22870312fc6a98c79004a1f6c688432fa4a20f7c4288497093a123c252832f07660e0435a86b308e6102a223c18519fe12e4a0a836d18950ffe0c283b113160db467f84c706d2335c25c87cb1352316462e83ff18be167c2238dcd187d0ffe22c84550c320ffc3df8b968f970f2c6c3418587620d644c5836d19fe315c6a1818506d235c20c2c853079a1e1c0c881851ab6249c61480fb133d06163e58c81079a214c3c387af220235ac3c887410cbe009c42884c71ade17546ba859f09b6142458781b1030a330a428d25107be125c4288d8e8bab116422a85d4888f1e1c3c687930f9a0d0c2238c470cbe2c3a3e5c45708aa214c1e687ca935350243ce8c96933f116422a84b9004e0c5c3c3878d0f261f04a048d171ade18741ff45d58baa30c24c5ccff03f231a41b4836519de4e8466b495392a6302c0e28c9292a707040df8c369263100c7b9444788ae1154223492788b61164a02487b80e221ea491c79d281519de9f691c30276508c2608de10ced0f9e2028ff5240e05a437183e7283d099633283c904c924860af93b88dcf1b9c2d24917817a17dc4f4491182d21d923dbc2d51f9a073c3db8bfc90fb202c00e43e9a6ae0b541b583e910f9241e1658a64917722ec35948e985924572473c53d22211526343813b0a91238625b92be91af072408c447788ee4012251d0b7094516264ff815b02b226ba264c5d1004230e223bc55d089e1b74264868b0ca20c6c15684c307220b541c3816908ee03ec91e81d10b1106ee0dd8ac8824f06ec09348d58376248211cc1bb047122f60dd89308a9306ec2a4468f83761a3a405c1bb101521ee0dd887a80df06ec0374677837619da425c1bb109502a60dd80a8914f06ec62440cd83760332045c1bb0115226e0dd8b908a9f06ec2a747eb83761faa2f5c1bb0bd516ce0dd85b2872b06ec1ca48658376239a114c1bb045101de0dd807690bf06ec474485d83762fba294c1bb0a5114ae0dd852a8fdb06ec45347b3837622f20f7c1bb03dd1d860dd88e08e1f06ec44d40f5837603d2360c1bb122d0f9e0dd83e68d6706ec42f467983761d82002c1bb0009137e0dd84de8c5306ec314463f83761b022dfc1bb0cf1151e0dd85468b7b06ec35945bb837618fa2cec1bb0b7d16460dd85bc89a706ec2dd44a183761642248c1bb0f65119e0dd84d288c706ec2504439837612421e7c1bb08cd00d60dd8034854f06ec2314243837610e20bec1bb079d05560dd8154808b06ec118870e801b2a5c108817d00d623e4006801d04860a9c0ee859d0fe20bd48ca8673247a1fb461e81690166253c02283f5033e267a2cec2f501f600e401b88d7232a19cc35b8ebb07e2279c95384d0854f090c0be806b001a00749118253152e084417a807b253a50b415380370ce63aec2ce4673a386508a153c253285a2d6c47c82f500f60a9c0d49013284648f42ce42a780f60e6c2ce424382fa01ac006801d2446094c54b805903a20724a118197253a0a9c3a781bb0485135e13e8a14801b003426b81d100b2249a26bc1bb02fa14a42ef8968801b06ec035817d001a18c4294862d0982189c0848065060e135c4b684891242275c09e8672801b01ac54b800d10ba07e41b5941f18424654509485d9d7648f401b8df1034d003654b821103ba217475d800d2479217617a89e706d6507c6108f128fdb308410881f903ba279c1b5882682ff06ec0bf479b88860574626906326b516261ae89eb15522a444d18159013604144f880c4855f0abc583442f82964d1a157c081146d06d64db80811415051e0dd81b48183114c0dd85fd01821b848708fcd025a4034025801104a618dc31c858921d6244427e895321f6220c44d890708c614ac36088d50ca647ca060c0c101f63f34025900d0182051c26e814f055e00dc0738011122a03dc4d98a5a855f06ec02580110bce01942948922828f43840a382530c75051e07d80c181822a2c2fe8bfd025a04641fa81470946232477b8f151b7207143cd414783762a2c87080c10232101c1da900d23ca0fd402585fd17fa04b426e86311ca6337431980f9110639540a38ac31316232478c886515ed051e6fd83968183438412985fd036240345458bfd1f9a0964305885d018218ec20391e511923bdc78c8f151e1a0a0c256876b0fda26a407d8db881832a2c7e6885d036217f45fe90fb028e03041578f111cca3c645a98f0a818327fc0608a92828f06ec545900d009600447e689690a0221740ce85fd153e04b48708407028e18cc44190a11caa14ac585842f08a20342545c24f21c11a561a2869481832bcc060457d8ca233c2272c57d1ba1069627281a49497393c54d4a0183762802208c6af0821275e0dd80f708cd26ce0dd806f0039261e576896c92bb34b40ca86b712d905262218148869b1564872834c8547))) (q (q (ReplayFast.packedGroup 6 0x1164493832906460c84005800108f20c543c38793067a30a44498ca8888f152433a8242801324e426093d90012129a1d9d40b0f3a4aea1c0c18707020ecc611892708371e5c3d08319824a0db41ad83191aa90ece1c08187024a00141b6835b1aaa350ca05879f203e0ca493e8ca3184e354a1d6c06700d203d21c0c3ad095e0e0493e43ad875a1e5c0c887a10f0e4aec0988c9528164aec640835b02490eb622d845708b2249c19483230642002c000802b08f20c543c38793067a0ecc1d680051926309c63143b3883604921d6d40f00b90e06092819100061e1c95d835b19010d464438eba86630dac092432ba4fa0e046a942f9824a001412983671a090ad61298d0a82630db4092412b898a19f42a684df094d04960028255093a0014225812506620c3c09583ad06e904ae0028125093a11cc2db90a102560e2c00884c50f5a04c40a28111070a0cb400e4131800a11cc252849d024a0da489f812b071600442db84c50f5a095422390a108aa259c216832b0d4a0e141a8813d079e0be41d9412b894a1274223812506620c3c22d845517aa2f84098913f06ea2dc42998a4102561a6c6ab413188aa111c22d8bd5093a00142e2869f026204ac34d8a41056a45cc156844a88eb115422d8bd5000a16dc2e2869f026204ac34d901d148211d45b844a5800a11cc2db90a1093a111c0928331061e116c22a864f089a0dd426282550cfa153409d87b30f5a2e7a239c125088e12742398331061e001425292d3084e0dd435286b128d2226a1d9cb950765129624e812522e20eb61d682b5893a11342188447189600142e2869f08b604c4095869b08aa0ad408f87230e561db4414866f17c22dd41c5829313c2074c0408b1d06d2086a15ac49d089a0da42238455172a0ad45ba82c109490ad6223849d08aa11345ca8369056a12966e58af088e745c400285c50d3e04c4095869b08b211545f28b730976129423944bba2e2115422c8b73000a171434f813102561a6c9698bf9094b11d4526449d888e507224bc7b101b5111e002845b08ae11640b48387088e49345ec840501d245247fa86031a1203fa225c2532859111e002838702d2111c2db90a1080a03a41f3844b16b603fc684908a888f04941c3844922e24b4c213849d0d5e10147fa43e78bf60f9a1d9c331189634d46878c75183e50240df8227844e1e9a092c3b3070e0ecc1ac8357088e001412a8497111a50b424e84a5283e049461e44a586b20ecc0028255092e2234223942d093a0d5c62a449d800a171434f845b026204ac34d845917a228fc5ee847516dd125e22d8457109228f410f8b0c88eb0ae48b9444784a600121ffc4c10b46090c231850a875b116c22a8a2d070e28d21c0c45b08b20ca449383231946308c01581c700b90cc666b8187a32a00120c2d27d124e30da06dc5b101b60eb2004c521048500161988005001206140c38c6119fe0d8c1aa8c5d0f92315a198c0050012061c67f8c3f066230141b18c5d079203ec62c43318012061c00290fb18be0614630835518ae502ca0987a6830f0d9c002c009030a33fc223800518a2355463c83310e6e061c68843318f260d6c18cd40b1a85001619884470632061467f83cd078a1f2c6cb8d7f191a0e0439b81910f26249ca058d63000a35c21c0c1871a450cc618c8475088e008c1ff849719fe12e40c2835b062e1e443a081870702365c1988d70870333fc0c283811a55125e0c28cff191a0e0464a4475863200240c28cff18a2355424b8d4e888f0c64004818519fe111c6288d551a9e11d424bc7c906b6350a23ac44718460c646a78cff079203ec6a54447863233fc22383cd0f9603ec619444788ea0c640c284971b2e32340148331088d125e24b849d191203ec605449d830a33fc0148381187603ec6c64497830a33fc24b8c3b192a00a42ea8d9b112632cc7af8d2a892f33fc25c940d0f9a504223accff0632002462e83cd07fe00a461f444786b635c21c0c4b90701106e1ad8c2887ff33fc25c8009030a318462e83818f1650321a1c06d00d60d0a198d31328150c66004836b1895002600482eb88b611545d583871731045e22d845517a900261758cff08b6002418c83310f96045c6a7433186320bac67f833106c60e041ab8d428703116c63c92cf25aa1e9a198c4b307960d5ca0c43198662335c1c083ff19fe0bac25980270632111c238841b08ea116c22b845506ae0e2c2268d6b13b6293c040900e88eb11c422a8bc888e7115c22c845517f211345fb432988b61164194444787020ffc238841b00960044238845708aa0134387841d1779106e22d845708aa50cc5f043ff801233ba1f0c61b09750e06198800919fe0bac259807b030a0e046a78027063235fc6a78375000a358c07d8c330e5a249a1d9c45708aa501c1a28bbc8703116c22a8471173e33fc175800906620d5c1c5838908e211541c08a35160a14f404089dc870311c433384b307020b3c69894151a690e060fc866719ae0e0493a8c808703116c098812b08aa018c96787a70e2a46ec08f87250ef6313c5bf433180120bac1b1845b022f323480b87370f264b3c1c0400999fe0bac259845b0cca0f341e183310012351c1aa8c85022e35aa198c3c9079a1994259845b1a960d5464481171add00261758cff0cca10c4259807b00120cc422d8355200a) (ReplayFast.packedGroup 6 0x144035900519ed01ae195923680a301ac0288013071242520f3c0f713650146035803b00a20cec01c81c880d703a40f7803b09fe140c2cf839300220fc41f689090a8217fc802823900d6079c0f68375076e113463791eb05ae26ea11cc393002200ec028801d00b207220f7c35b00760144281859f04721ff46d981ef007613fc27c90af06fe0eba11cc03b09fe0e4c00882390a5e258a11cc5030b3e39440f7c21b18dd032e7aa81ff1db102e678f91871cd900ee87d80fb007604fa03bc3f3070610ba01dc59b00a201dc218838927e200ec07c91eb01e60fd428184ff0b3e0e4c00884eb0b4611c4197840b06ae225c41c8909017201bc3878101019607e44dd82bd03dd032e4fe8221055a281c4ef8757132501de1c493f1007601448f590fb0a0613fc2cf84f90b46166c1c7837507ea0e4c008840b0b6601dc253821b1ca20d2c06589fc8077140c27f805101f20e3c20582390726220c07985bb0b3e13e400885a30b360dac1ad838927e216cc253803b0e1e1fac21188351bd224fa01dc03b15cd022e52d808a8473066c07790150b76252a028d0fb0472140c27f81c70b3e13e40d8839300221d3c15491eb00a2086c72883ab196e066c1a74051a3d643ec11c85030b3e014491b8825137634041738d4114d609541e589d280a301440e391eb0a060aa43a790fb0472167c0d883ab161206c44b7879902d231bc9b84051838e47ac87d82390a06167c27c81b103f20884198833514d6095456084bd035e4414015890500a2434c73343358b3e08e411081f921f606c46a082e726e10cc60d883aa865b05a43cc4239865a071c198813d066a0cec0358239067b30ac1c4827686770e4c0984335866204e427f859f09f20e4c00880130336010c051919b10320dac1ad87e1121249341088b4704ad0cc60e3905e865b43ec469432b83f21c046d143298972447a15ec19700390a762cf829d0cfe0af4636904b0b810a762cf818d112204ec26085e104a642fc14e86af2392136430480e90cee401409f805901ee0074405806f127d0a7636d8393093e05f414e864f200a04fc07b8171022a2352191cdbb196a3692190c02111c10c6626084630a110be604c892085bf39c479e8f4d1da63c4c0fd8ef48003000416f42eb80021a8a15ac0012149089e000902e835b000491c418780021bfa0c2c0010fe5049e00087e2824b03ec0e841178db220fa06dc679035901b642d857a80d312643558a43170a26f462682630fa604bc8eb403d9792271c51a8b7f160a1b2c005ca99025e3472002c003179228d42228baa800736f46068bb08003000c6748331000201a400284c109b618c4282812700020e4c008806909b60014260812508b6115c22a835b071e0e2441a8bde80030004092800b007a00040058d67022e4a5c63e400b81b601b408b804708b60cc40c2800b1b2a34a46c189530782061c6ba837f28ca073455c4187800a233c15a400b830a0cc406d806d022e011c092845b0386061c1138d7100160db46cb422799c60f043ac418786fe51940e68aa8830b0cc406d806d08b6115c22c8c85191a0f045cc8925174e2ea4196837f1831036e08b80470006116406d8c89192631c41ef862f038a061206dc003022e011c06d88990c5e230a0c2c1cd1559036e1cf806d800a01b40c380db157e351a06dc1871aa6045c63c85d10e6e1ebc06d82f8824f116c22c83df17360e1c20541178006045c68f80fb1835045e08b8003000200140938c2f184a302c4a983311866204439f878f066a2afc6164127822e049c00180fb191207041138003024a0d6c6b7940b0641049e0018d8b01f630da08bc06d01f600148ca8c2281a723ac11a406d800604941b38d4a80d3000466d400380060494034806d01ee061c1a18c79184634443d38021037e1d04092836d27063552036c04b01ee05a4008801d000a465408b8043000a01b409f85b721420cb41cb40698006012c008812507ea01a447c8117000a240c0fc8331030e31e4036835b06320db42db90a101a6350c3c98d55024e00743fa84b70dea0cb423a406d830a0012034c125000a019c03680690922094c95382eb06e20d0c6a384971a090bae22d845708b211542148bd9070e2fda0c2cd4704a6341424b8318822f0004092803d86ce34fa001c3f5024a001400185b7214200f40b480d301d216ea069c00502d216dc850804b0022007482f88d50072034a01ec005249a00f412981850272059c12a942d024a1154198835b06da448c5ca8d351a7a0ecc63a403d824a012c008800100ce013400e8117007a0f1c1b58d62830b049400285b72142012c008924d07ea00040c2806912c2107404881f920be00e463e8d63078e46820c2c0050b6e1244850400b92463492001c00b005204940c282eb078e000a175c45908aa4bd46e6418588b211541de840108ae11643de87c10f5e1e3495683a68263004400e400b990a0ef4175400386d635fa000c0010016000c0c240cf8e9e10b2005c12508b61164067801100060c8c01583d70039000e0058381024a04c41b5835b00050c861b68d8c801700040c38d53083649f2000c18700020c643cf901f06550006092835b06d604c41c08001000706443c38003001635ba001c7970f42116c22b800308f60cea005cd771ae212d41e38310800304941ad845b08ae)) (q (ReplayFast.packedGroup 6 0x27ba084c95121dd0186008817113ad00d600a804b006a1b8c1cb862d0c661b9436c86a90d4a1a9c36180bd02e243ec008804701ee0f3c00e845b0656040401b8357068a0a94385811500c2161423687d30fae1c947ff810913363914063823d01322cc2084d1d507422892030c9d1148a2e243e78486806b005405e804b006a179c9ae882d21420c1c80692e10022375403285e50632189c07d817121f603dc12983cf003a09540a290ef0212068c0a18061068d050e4c086be82131224150865d083e507c20d406184aa28f41dd82df06ae091408480611c3504261de8f2703f63c2a030cf3f1d9e39b40308f0e806b012c07d8015017a37540b890fb00220ccc44589150c8212fc2bd90a10e5e03dc1e78109006a0a9447b81511f56405c39b9029089204541429085029a095c4538142829b0a640a1cec91db20f2c76841098212095c229814504760d1c968895e8213051412788a721de08ec1a34055828a0f3a01ac01501f602f487d845b0c820d5c1524015809600ec0b8805d01ee00d40a1838f006e403401980fb275603c402a859f21f61b840088109130a0054297852706961cc41218115058605341658451072a0d1a0a6c68d147a087c22882a50299050e025803b071e017401b803301f64eac078805501ee00d42cf90fb09fa00441ba859b11e6005442183b30bee255c37b90a108ce403447a851108a610c42c3810101ee011c12b82ad02860b240fc9357063e0be447b845d1f550c7e59889a5154224ac04c831f1419116e02e80fb084a2c4c11c442580960e5a087c10f106e043c6d2801f1bbd07b60f68c5b1b4e007c6f2410f81f61094087863b11160e2c008812108ea08e400e805d016203dc07889b308ce13ec280838520ae14c44b0821b0d66255ca138b931f763fd2212c3551bdd0d1e10d891e85f3054401288f6821f0e2c00881210bca465417c8243021e00cc11c846706ae1094a0f8472821f0e2c00882f9232a179c2f2825508ea007402e80f701e226cc17a84fb043a043c22d42f98716004409082f9068e00dc23d887d070911ee1a3803708f30e2c00889ce868f0e2c008804d0716004409085e70bbe0be4338834685f346542f282550716004423a803906fe4eac1c181b108ce03dc07889b305ea1c4c4b082f9043e232492684e709a111d61c580fb002201340908359070a4eac008804d08ce03ec090836500b225841ac838528fe477c1b4838708e71c2c235c46b1c620094744446b8052236a231c6d9010605f222dcd7d1e150b8600882e1072d08f640181dd04790efe365942b1ec107ee1df83bd1e52399c764825303f63bc222ccf111dee187c78a4457898208da11cc03904710d261cb834907090b8602682e0865703a419583f088ab13049e644478c36413a1cac3b70ca9075e2f083590cfa0e1c1b286750d0a15742a680110f5a129c0a387b3070a111c338814518860e542058bb51e860eec0eb444b8b22051a21cc6d30b1611aa217c585093228a2214c03700ba071c8ca863b06c63c041b3882501e203dc214821b18de47d41c393f118a910a60bd89b286430c849ec442389ba08da20ec8ad23c9106e34a839688231254246823687d7151c231823686434f2c2864045a50a011411a424d897e074211bc50b007614120fac517064103fe2d180fe83bf077c00e40ff807615e447981e1007608dc154874909ba4df407f81692216074c2cf87070af204648b091eb238607d41268221055a1044218841b1cba0fac39393610d021e1466843eb8c8e0edc1f58bb4883700ec08c81f91fb24dc2208c03b0232167c0fa81e1046e47ac154910b0e921c1c26e937d01fe05a412681f9154e191c3939361000a19a2126c03b0232084412b42378982465445541f5807615e421c81f5046e04641549161049908de397859483eb15e401d88f300761c9c08c41e1882213dc0f085fd13d221743f8910a83c3104427e84f7007615e41c98011046e217444588c103c223cc0fa44118dc243d42a5839300222132200c40721410ffe15f882085c712dc10582e2831f00a40c743f38096004424584950cc10f7e8e2897c876700ec1ff43af859622020fac6e109fa13dc5008237082214b40fa41ed804e008c0148d9c821f23240879233094e07b48db43a79c86067443a43819eaa186c7a8434f833603aa1a1c90d20210cee4ad8546866315742a688ba865f1b748bc432b8096004482f803902e2007215bc493228d06ae15b81ab06550ade0d5836d11c906ae19783670076166c0d582b70e92051409e884b027d0ade1b684f70076221c50086af056e030446c41ab87260cbc01d84f706ce028c81c81aa865f0db424d832f06620cd642e825504310cc6197835b0dc20cc431c84fd06da0e4c00885f712d617f437b81e50bb10cc6197859b011a0d9c198859b0a8e00ec81c801511fd0cc61c980110a8e19b401d836d027e0cc419a85c1061a3a4219ac19f1be10cc609f83930022151c336862b007646e4566824f04310cbe1b688e506570e4c008836d09361b8452a85a485f3281403242e78c6e21ac2fe8bc2856f1b841c980110af243d437883030c2907d615b81f4857b154c345423980660e120f7cb3505f2271a0f3c0f103cd00ee1c7803a80a30234676403b80a20b9c01d859f072601ac87d8cf680a300ec27f859f0726) (ReplayFast.packedGroup 6 0xbae5bb8b83170a2ca45b086c50c8a34842b98c110eb60bac2f78b45128a2dea1c2c8b1030251140128e3285330e249f8838501f60a6203cc17d07ca01e21c2c3b1027d0b86454891b1fc10b0e8f284e7083a08d41ef83ee85330b0c55182988587227446642998b3e072a145c03b21850a160e680f909bd07ee53a8a7f14fa25ec59841cd850a0d8ca0f804b00220e5c1b2836706aa137c0e6877316b907361b190fb01f6507c203919510d64014247906d09461c2c4fa90c509160fd438783850ade479443282ad05920a640e682c303f60a2a142c363283e094c80290fb07620a14247948910d6128c200870b06aa109a142d0fb200a5224203848f0802094c435918b09160ec41278363283e012c1aa839705c2109c1bb876110ca4ec414286931045137e87d91950c7507a60f48a2283bb0dac89f414183ba0b2428c814089a7156c9ac44d196c22dac13e8b42899b2ed42058f008987186c55a44bda6be163a182c8730d750c063858f428217145c267830109561f7c01783010f261bbc182810b27f9108e26184228977130c11b44b983a22ad213ac27512fa3a2c8e49222844f183c30b861b044d0f8e1f185c302a912a60028a12894319448d687708377012c008801300b20aa44da4123803a01bc450411580ae048a075c0fb01d6128407580f701f6012c008863b11161b640dd8dd519ba05ec22689070229128602e80370a1a116a075c2f700ba00dc07b80fb04a6179407587650a1a3aec7ec8a4882f71b640bd445b8c76116a08ac4a102e20452246cef71aca3842210c667159d02162cf8084847b1b5404c823c879f0f3c01d8631098203ec9e643cfa32a03ec31884c111550ea608a870e87232f1c5c18b6b21ba28e21c5c56d0d9a164a166c1bf073d0a46183839a850f0b54047c4bf0cfe023c126848f091a088410c946f253a176c9078d12849b12fc166822106d60c6a10ac639042317f481641e1a06a0622036c59f0b360e4c00886db007606ac42d806d0676078401a82430d1640b41b1813e831f478c1cb417b922a18e44458463216d05be280948882d7102434c87f1125104f60b0887882431a5c34e859282230dac10a82cf04220444090858721f607e4127805b03564d847628e631df2063c78341218096004444e805d0a1a00cca0f839701f604841bd411180960044450808d006e0072058c4c5200902a632b8111050d01e601c80a880d31934325896910d500f64548005007a3b7403487891445015603c836d00aa15442b0816f01623aec2159181009626040b540b180f201542a8856102de05ec1838957181218f4371804b072e1afc0a2813d01620f3c154416f8ede12a475d4079809e14cc02a856300f210941c88a2b075101e602a8563009e0e1c1c5807882d70aa435f40799536268c5588ab727f227aa02ac35906da0464215804b130230240088171072e08e400e404f85ee05ac1c4816720aa1a9c02a824d084205aca3984c7254a1594291823907162c3c88482911b1e013c64e92df06d205bc45784b908ba49e41b68079076e0fba25cc0b11a264d2a02ac42102de51cc08c804b23d6059c008817120aa1a9c354832b096a015435f44b5a4f21d3c3b044a99abe1d148f28ae91bb911763d686be884351cc8f593ac82d7012c0b78420809f013c26285010c75013e82b813d02d60044372824d02de1174291851f0a9618fca3f804e849b093422990ab0dd2289a22ec45d082612a222ec6e508b912a63728332894b03f40378770882700ec24e849f09f6104c5ad449f993a177c004449d80960042209c03b0a92158c343813b0bc50dee1ad8384858b0b545404289858a43ba131c44304c5080e1bd85af08261bf2000c04b13860e1c5358b7902be011c36a849d018e3ffc3bf913b0e3e201438b87a920ce127c59887c7045a420492184ab0316412c2f680010cc60a2410191291731127e5bc80470b0e127c5558a8705021bac5eb449f92ba29aa24eca6b0132026c598838717ae0a044ae8aaa869b00ec4a1834c847b08f464142798daa026411e8278892f1b540af808118ca0aec4ce8a9889271e04152871f23ed124623b844f14ae21da125c2c9049512265c182bf1471121e86b906321bd0e76222839c88f7259436f4475859e31ba239c61304162ee20aac91d02a90b1e26d8c9c857b1b642f282c6838b011c06141bd838a06f413442518aee1ac436d84a904a20af222ec9570c790cb63a782a90659105e6278d89082d0e661cc9468847715b43ad8801210208ec9b6445b9d7638f2225c011009a0e5a215c0350a1907ee3f381fb03fe082c7034421a3d60e5a184c4d3061206ba1bfc37f06e9107e01180291b49032e0658e76883719f422540518aa201420ddc5f903750fb60408159218d0f6625f868e877710841f643b3822610aa1d0c465155d016e073805a8697157c2a74347809623421a2c6c1230222f431587ec863f308456d430ba6de3842131c263189a04bc28787d285830b0496e42f98ab223ba160c6050f6d0576160815d088614f4473869d229d0b7e5778e1c848b511c9eb84eb048a1f42152c09902be1b549dd86250ef213ac122d0670616073211ec56d0e2e1c7c8338805045a164c0c583d88477074c43441fd888a121a0fdce4103fa3ba20d1c8eb0ec505461278a18829b00ec0e84143805e)))) (q (q (q (ReplayFast.packedGroup 6 0xc40038e43033a181c07e8076820726f4721818b16ee29ec69083f50eba1f648a340fd871a353203bc07701df05340184077800e161c49a803100ee03bc1d6891281df0cf40034077867a390c2c38935033a066c80a802301fa01dc1f18389107101de1fa80ef0c0e051403b8137076e1dc4252887b0436394443688a9188900c609e8007006244b40ae9015047e050431a81030da2281c9ed8bce820704f40038031225a05740a081050562405411f839302064eec3bc876d051a074c0948185187a0fd40974185a87e0aa4885412f82ba0504158812f05024c7a094c0070062221c72140318062011c1c78a07072604f40818bb502522f1c6588389174504a61c78bb50062011c5038393027a040c1408ab119620e245544031871e04f400382fd176a00c414081290f6a2652018cbc7025e00c43828bce82bb2a441408b6a828327ac1408a38827b0e3c54d8b83000e281c5bf838904ee2ddc09e83f518564c8a09ec393137a026c0b0802308de32c43e887d70372419c7ff8d21018a2ca403d887115ea23a40f49357170904ce7f18a62825f0e445d74129a65e4c7a090c2ad014222a408dd1d10336044e02580110545040e4d182811395001e00389ab0226025c0258841000e057c00893610242046c5038845001647542368cb705621f5c1a684d126ee04a420e810304f201ec11d411b8236113c04b41218226025c003804b0242210208dc113012e001c02588411356046c090c2ad05aa0b2c8ea8cb709a22114005835f26520e34119411b800e025c4d581130096210408d838708ee08cc1c7809b26522a6465b8a57104e0ac4268411b800e4d8404b89ab0226012c4208a07108a002c8ea8cb7056208f42684113800e26ac04b8007009621049b0811b0132026c081809526ee08cc0898497196d046e08d824d1089046e04b800700962104535838f08764ca454c8cb705aa158c446811a812f025c534411b96a209f45e04097809621040038097020602644d58c4f0f021c7c15f815f26c2031c023814d054a4dda081c9191671025e003810326ee012c4208fed012e211408d8489147204741c38ba2823b1b2c0af82f10f021ddc38f856b28aa1c74844837d224a01fc29c909e8237001c0819377012e2114025884100224d8413e811b142a01ec1f782bf189e32dc3bc81410eda13448cc838703a62d2c356821a812f025c0034103800e4d84011803b0af21b9c4228097806209f41ff8a14806312244108a38800f012c420936100622ca40038a69012e2e04011803b0af21b9c4228a231702098ca4a8af509a62d8204bd361009621040188b29000e29a414c8a23012e2dfc5c180110206050465b83ef03aa0e1c5bb4103809621040188b29000e29a414c8a23012e2dfc5c186c5168a17c410784d101420414322838716ee15ac04d82b5030a09743ba8aba812f161c232815d15ea299c0c78b60800f00c45949361000e2e0404ac0230076519a003c25f196e012c0188b29048a2e0c5a285f110823fb410786cd027a040c8ff818b070e21146688a23053217c4485890f228e0adc3ea87d30fae1da43928fff018a04bc0998095012e001c135870304822d8408e9141142d040e2c38a230532242c487804b072e2ddc0b487650ad6026c1fa8405018a441c5bd871b0e2e1c7c29b853b01c61eec3d48127100a061c1ed81210206080a12fc0311652012c0089361069a0b54089839702d21d9454083cf0249091603d887123f22bd209ec5870096113c4228397009621049b080311652044c65b8431144643f43e987d70e4a3ffc1f641138b06261a018d36100622e04025884101322e0c0088a2302260d3465b83ef048a281c422813d049b1104535424580620e3c5c0411380622e04089838f16fd044e5c18a690d8a288c02588410132110c089807b0279044e534936100622e0401d80230446044c0e5822126960e240c582c9091612541754113809621041318cb6806315b45c186cd168a17c4485890f009621041078299144600c45b0824515ea0b241268a6904be2df408988450be6313212fc643020e097a089ca850226196c224838703a610b45bb833926f50916511804b10820a645c183ef048a29a40ea8c7f16ee0e1c5bf42458096210404c856d17061b340188b61144619441658245108a334482642458dba113c3488533220d00c6511804b108200c48be8cb68063083c0258841168a2e0c2f886cd0ada0a64511810504be19145c282d50ac629ac0258841013215b45c186cd168a17c410793610532288c082825f0c922df4446884508820ff401880470489097e04c8185056a1d7c12f881c849b4d8411ec41d009600441a681d1144e1304126411b809621049b0801104fa046c2008cb7142a0afc1588a6916860d349bb841d047a04a4590441d8096004425044018576285208dc27d0da2012c420815f05e245943c0812f0e56046c50a43ef90e2020426b43e593f22ed214cc15902be288a011c3690532155c2a580230726004442685a122f247ac2ad84c70b3222a401e800526c23c4c5a78605180d0a661b6859f03620d9414c85870aae0e3c002846b07dd008e07d836500450f7e33a846080470f7c2cf81b10532161c2ab838f06d200147a58f231b82008c1f243ef9e960f9679788591e450f7e2cf923d0726156c1b6835d108d) (ReplayFast.packedGroup 6 0x20b45d893f1201a2d6413d8dbd0f1102560af82e9007a00c417987810fb2025206fc3fd1761025651d8bcf071e2f2409a8bb080fb17342f783f9258900f601e865f01c201f404a82e900ee037a01ec38f01c2048401d8023271e01f404a82e900ee161c49a8393007a0dac36d8296824301f404a82e900ee06c401185871e0e20944ac8e6281c301f404a82e900ee008c1f480e1024201ec11082c9071e2f240028b488243008c1f4807d179e02541748077072627340af812f252503861c780e1012a1b2c01181f900fa0ba403b81b10726048403d813102664d640f7813706ce352209bc7890cd610fc1b38bda8267025436580e1024201ec098802307d20ba4050802303f200ec0d885871e2e3c5473284ab0e7104c603e809505d201dc1c982ad05da2664097c7810e3e07140a6412180460fa404a8221055a28d400291d481c30254365807d05d201dc1c98149071e271c1c48b9f025e20aa04ac09523d6288c1c989bd05322e1401180e115ea0e3c1c48b7f16ee299c536921481c302548f5807d00ee07e406fc393071e00f2067cf270cce3ca204ac2f700460fa457a838f012a2ca41c989bd013201f45c18b7f02c2334409b9146818b008c872407d8b0e006c011893514b9006e06780c5283e2eb400d8bcd070e112403e401b819e006c06240cf818a114c062813d170103165d68bcb146e037c5c080c5178a0ff486d80bf21b243745838131000d031651b80df1702056c5e58bad018a001c0738093166e04cc03d8491179a27942e68445189e0efc3bd8bbf101a2f9c06740c5946e037c5c0815b17961b445d680c5089e11245e689e5177e17343a140c581be28dc5e58bad018a2f344f285cd088a3e2412a8f64818b2f2c51b80df17022a943c0871f009627240b4815b0eca0e1c1fa840517422edc04d881b018a171416282ae81bf28dc06f92b100962724157815921060ab41748bcb175a0bdc8cf8bcd02422da42e6839c81bf2eb45e58a37178a0ff417b8bcd0b9a1d1c2e38b68819f03f45b4407f86b2033a03ecbbf146e10f432181071742197c4998937009604b44e48b5502b2026c107897100fa020403f84531702105c1df82ef2326173c07080df044a4082107c2ad21de2792101c35913a907f601183870d7d079e75e8ebf0cca3ae20efc6d91146045c03493f30b3a10620b2c165170d075612c9284839f2ac454d8c21145647520dcc01103cd06d603b8a8c833b06740f8419b836a066c0dc802311c9066e12a94510372066c0fc83930022008c52c80e6836b06d40cd41b98336057400a81b5a3d601da0aec39303f205720cdc1f903360e4c380802321a9067e07d8f00833b0a9c16b419b804620920c3c3930022008c52c418581f603dc1954171879a150a0aec3d7012105462e68958828326848ea89a680930f4c024413d809600441748a37027a0aec15889e5160e2da42b1857c827b2f1417489e323aa0fd42188443179a17940bd41338096272404c82e92652001c54c8ca1160e0ac4098c9e505822da2090c1210d8a1d445c141218ea22e1207ec6450771039e00380e701f904060af809909260bc207ec093000e03f40d8810102d203dc07c81d103921044211819b024207c48968bb5131d04860908fe11432093c4c790151769040607e809300ee012c0038903020207440e484eb08220c840cd87e51ca2048456c8b0715ea16247f086248203012c48181b1107a1dc402c806f024204c47f08101038e43ec0a890be82632ce45848a3916d60f444e54121907a091c0e787b911c5040607d80591b020954170845881fb024c03b804b0a1a03f491e8af91d7503f655a89a315360d7476f8a770da23282049c077000e03f4286804b01ce04840988169187a024c09989030166287455a89a315360d744f586d12296388470b84c91bbd024e07e800702421fc4098832d0e1e0404073804b01262ad44d18a9b15561b4409e82d51502113c2b182530bd209d209ec9eb153628ac0fe8ab6812703f40908131000e1fc4196870f01ce05a47e680770a1a088c0499393033e0684238801d12c227d437d85bb12e60dd423b8571027a05041408445179d04f65118445170904c607e8007024201dc2868131027a160c11180932212483c0ef413d823228746334131809601dc1cb412181fa012c00381710242067c098412181fa001c82586b711e503f64ae80068187030c003819508ca01dc077c04b23fe0e5a061c00716522ce40619369018f0ff459840c39652048450582bb05622b641608b2480ef001c018807701fa031c077802302ba04f45948587126a0e4c44a93690fae05347ff8047018604840da834d15b1057601d91f121e904f69928b3881df031c1c78031000e1c6459a40c781fa0e3c503807707260264063813d02be2a6407780471fee3ffc3eb8a39146228d41fd8894827b281c5c18b7b16fe0fec0b0846f026f1f5c7ff88710189031e07e838f140e001c03b80310076008c0638b8316f62dfc1fd816108de43943e8904b20ce062c690812987122dda063c0fd071e01dc018815f0132281c09493bb0f021c7c063812f808e0532094c14d008e1eac7ff87d702522ed444a41298b0e24d4582834d0d7903f61c78077006200ec2c3893500460e4c00389bd138e0f749b482ad01fa26c4872834081fb4da415d899880ef)) (q (ReplayFast.packedGroup 6 0x1fe0118129055202dc31d901118120a8c1b4807f00aa49340e5946923c902de09480610826222c2758023050a158c299836900fe36445d58bad0e163c0c88780b68277441419141298276008c094850d0ac6053c75d804f039d053e0118203084904a62b0814f03960b1c0dd802328c204a40118162829f04ec0118563009e1bb40a78129009608a43589259116d08a60118563009e1bb409d814f03fb0134151414f8aa24fc48f2804309ce098c0a7859d041d058e23c82e6829f160c988413b8aa2158454e85610aa2093411f813b029e094c6c0923d1569053e01b84811295052e0e583a723c904ee25f8c9d058e104499084dd19ea052c01182a28253008c21240b7845212fc011813100c2104c27d8915025217f43868a9f201a45a40a782a912960b1405b8a6e825308a4094813080c312fc011876f017a109403082e68253114c25f84eb027a008c09484dd060e0bac48a858504d6261c942882d004614cc00d8149000a1ccc09d856d07ee10e2094c45309d604f4011853303fa068400d814902c615b42b1858d02b60afc09441fd92da05162c081fc80c3051403082a88453008c3058c9d0a1a013c1f98228816f15448e2404b8b0602dc025430da8de252a181d2330cb2069a17ed0fb0822008c09f902d229a1cd494f42f98046126c42e821a85e708bc49441fd893a1392025c04b03f9077e24e81de8373012c0dc414180960502178c49d07c9048e24e812285df127440342ed893a1dc2175c49d093d063e025818e85cf012c24e845c82f712740bd4069893a01a20aac49d02a90b86025844a85b3127423142d7893a21f2030c04b00c10b160258348857712741a142b7893a0cca0ebc04b03ad0ad60258336855f127419d42a7893a0cc2035c04b00d50a8e02586be853b012c2c44009893a0022095c49d0255045e24e8116853712742f1429780960b62146c04b09090a2e24e83d884f312747044277809620ca041c49d0105029602580a484eb1274457426b893a0d2a131c49d0bd5097e24e854084bb012c1ae42518096240a126c49d1359091602588548147012c0514243893a2372120c49d109d08fe24e8978847b1274451423b893a1aca119c04b1ad108a60258840844b12741814065893a0192108c04b0931013624e804c841f12744b941ff893a194a0f7c49d12ad07a624e894e83c3127444741c5893a24ea00ec49d003902460258090834f127425341a58096265a0d0c04b1379056e02589cc829b012c4d84149809626da09ec04b138d04ee02589c4826f012c4df41338096269a098c04b139504be02589b88253012c4cc412183fe078418941039df2399c0df8dba81c339dc0df8dc6813b40b4173409b81ce262204acab713d611145554085a84e47940e5403b87ea04ec042942709b60fd4025813b01e24eac07b803b038e390c04a947528c2176c3898228812b012c9d59427038e390c01c80f71a4e04ec00e804d125e095a042cd27007203c404280f7009a16dc0aa408589b6509ca3a8456810300f400d405384222b3201fc61308e60272008c36b0046004481b938f007a0044011831b206e00fc186860d06ce00c4431403f85aa0d1a008c2f70bd240141c98011111e1794029803d0046020416a808d193e472432788fd012a0e241c7809b027e4fc40d281a7007e02149f780e08137227444384e8812b17a42f283cf05160a72040c023010222ac47740538db6008c02990f4810b493444b408187262342029c3cf01fd00c61c7803d0102014c06091eb006101b602589a313d62ac41318a6280a70204029803d009647ac5bf8a23085e00c42fe90e1012a02143e884070f862de45bd83b500da2e14a4a8c6b16c20ecc5be406d80da15d417c4081a3d6014c0258b7f144610bc0408fff0fae0254503809a812b014c2fe80c1010a0fd488c8b788103012c029842f14462dfc4de802300220e245bb89fb01022bd404a86e10bfa4034042818b07ea2de422084690fa2419c6908b290af206841d1857b1e0613f4036829a812b0e240298a23009626f45bf8b7713f6020457a842f012a281c5c1812102061c9c594412180a6288c04d87d120ce1f5440a8b83007a2a6c011932316f617bc699945309d63484594946721ca2e145fe81e88137334455e4095809626f4844812880a700f4174812f0c1600c4368809500a6012c82581210316057c94987810ef21c7c833838f156228d40988389173e026c6908a99166a0684459860b09763512098d08907122e7a097c09500a645a411f812f071e28d41c780c10046516c5b38635179201b46fa408583561b84042412f871e2f1a090c38f138d025601e82e90bfa00c4303838f0999014e02980d507ea1e2404a812f0262181c090413187ea04bc21886db004645a47e6825102fa193c19e83a0825f01b472d4053812a0ba401e803100da014a04ac09508ca0ba401e8031025d0256174804b0dae0254098843523aa516c05041318262012c36b809507fe00f4232801105d204dc2fe90e10266091c1fa80a126d104de17481cf04f62852099c6e10c7a27a427e84f70b36194c121413188ca04be0028788810b18f404289e8812b02544e64121871e00f417480e18062133204ac03d156e0e241c78bc9012a0ba40708bbb024209ec5ac945b176202844bd4121977603541fb8bb081c3) (ReplayFast.packedGroup 6 0xd6c0ee40f582d205ac0e68501099503360fc80cd013f12fc04f804f046d03361b6863b004e07e426380b301ce3e62019cd3b002d003e0078db700ba028c0fc8887002e3aec6f6400f9b6e003c1c780cc801f36dc00780350856166c2d183891a4e03d40028825002e398c01991a081eb10441e784c105e23c02019c0171b6e3c241e5819e801f00146db8017061e224c81c889d006603d4212850d017a0d6c1b5837b105a1aa435890a10632255400740f59b6e001400b858702ba06ac0088e630ce60dac0148f09278e3c1c0b88f02819b10ac1b5840e802f005c77c4097836243ec1a840179b6e03ec6db80cd012e43ec0e590fb232a18ec780836306ce0d5407a8ab5105e0b7c08a801681eb43ec04b8eba819b0ec478340b183f249d2053c4b509b6138c31e409d89f617e431e4079a5de3f9c35080a680d3004c0b481e880c30b54025403f807e0fd402582d105aa0ab4622403f80960b54165800500c221fc01f80691ca2338407792ec80d3012c16a8882807f01842f280690db205f42fc8547000a045c1b1938104764fcc182887f00f202741b0803e80f301e4601403f819a01842f280690a8e001408b836327020c1443f81b10c1602740ef8dff007e294c3f483c5195a081204ec04b05aa0b2c0e592831bf61092030c04b05aa0b2c16883f5000a179436c82bd018202c42128061013a03d46ea81f11106394207ac6d9000a1794323804b055a128c75d8431156603d40a0904d03f502c600286d9016204ca066c005019a043409581338022012c16a82cb05a2061c315819d1ca104ae06686d9016315e415780b0821b012c16a8b00819b012c16882d507ea001415685e50db2191c06640f582662b1c54a810d14fd03365d68bab15ee4da4512813702ca44d2025c04b0bca1b6446f8069270d012e02585e510d6431416c8884809704ac2f286d90c5637840be86510096170406680c08097179407a813d0636378436c812b0c5605f4328830726ba113c077836b009610ac8dc8a3d043a05e209ecde1025618ac00285bf283d04ae2f286d9027a03d46ea812b101d04f62f28192825712fc15b41298be611b2087c2c9060503f615c80fc811f130404740f580460632076c0230d81036601190b8819b130414340b980261d3205bc023042502ce0118b0e8163008c87a40ab80461692054c023271d027e01193ac812f0d9421440898382111a03fc917238501ce0118aa680db0ef41ea4061816637ea02ac0e30379013e4c0800480971dcc16240278ea2001200bcb15182e3f6c30e8fd48013377c7398e670fde39a2002c05500c20ec40118d8f275a001400488bd06d236445f68525084a442402784eb004614cc5d68bab166239142c2856d097a2e3497d4005802e001402a802300c24eb4212804b098a2c3c884802728fe49e4060934b0309012e025802780aa01840e8923d004d012e00b863b00aa01840118005275a022200bc0550046001400b8061275a0e0c98c4017800a01540308023009601b402786ed0396008c6a884c7002e02aa036c0fb03a2012e002805500c2008c212804b01de44240598583002e080c3039015098e18bc1b480a9019a2b940b38c408097015403080051abe3aec013c06d156d00161d8836d00461094025837700aa01841b48359000a3d2c70f8f351e5e3c8c03184af004e0c543c381910f260c94740833f1b823b4c2888b0f03e6460c263807301e9001600280618046109403f806126420b1c0fe406180c2072c04b83690aba01540118425013e02c401b80b706f211e415140b780c2008c212809f009615342ae867b0d0622dc121835906da0aac17740b183a2018204fc061039607442a6855d23ca097c02180fb03720b0a04bc55d00aa008c3438147083616e4212858303ae251c069407f80c21b6403f81cb0aba153415383df04f101fe030805500460a6c03482d9084a160c1b4817b05160ab42b383f509d614cc00d807f20ae09b40ab8139188640cc09e8b35177a2d9c0868b0480ff01fc2c680838422161451a407f95ea2ca40d0904d16fd018602a8023084a15741b480610db2020c03f8e2b02f60d148c080fb060e0fac87786510c9e3f8477b8f1301da10da03fc5dd0cea04ac0eb40618046143402a80611e0a0bdc0734061804601541b68359003601841b484250a662ecc27882970262387c133809f1672036488440618046143402a8ab506da0974708830b1c42187c705827280ab158ca39805500fe25dc01180610a1a3aec05883f5012e2a3203fc0b100fe053a058c0b1004615442b0823f0492083c27084e703fa1092058d04b1f9a181410740ab8396052c9424061804601fc2b0855103de109402a80fb0ac625fc1ac836d06ca02c405b8129042e0184032857f0c5228644f382a101560a7c47d89d50ce20e0c3874061825202dc011807f084a0db4087805501f61584058836506d2182c0fc90c504ae0b841518a610caa02e426a85a900c104a603f805501f61584058897f07ea0ab498f40b7804601fc21291810ede07f2058c023052248f203fc1b10ac607e41b483650951018683d84d5249e175c8788e6680ab04a40fc856300fe015403090fb0362104c02c888b06d20d646c882750e162b6a02ac1290c7602c40948c09202201fc0118563084a07e41b4835900aa08e40d882751435))) (q (q (ReplayFast.packedGroup 6 0x4414a401b8022006a0a5c0110641051e008828481df0044077414180222eb209fc011031d04f60088ab2826f0044215413380222c1a095c011279904860088318823f004414b4117802209da08ac0110a3904360089460821700445254109802238d205ec0110179041e0088dd481d700443b940db80220b4a068c011285d031600888088177004459540b180222cfa055c011164d02a60088a0e812f0044591408994be39a2024c3670112360431d80490762025c55a805901e203dc00e806f1ca2086c584408981f60126024808906ce0ec401640898c76021e6c08085a47a12e2024ce73009239bc31d8e631cee186c1d8801506c639c41e4866517ea0c6c85b82f7049e45a453540499ce6398c73b861b095a02147368e63200a0b9407d848f1cd2369402490a0810b004473983631ce239dc1e18125050a2a1a03bcdc70cca370202bc047038612e2029c0110a1900f600880ea80770044212403990262d7c188403388fe4542016c039006600e400a803b005a29e487d872906aa0d8c79c80571e9d00b68ca8015079e48f4016836f1b7500b600a83cf247a00e441b836f002a304c39d87f70e7e1c2439b8793096e00b478e851700ae1d2c2a28f23081a197c67d402d879e3c9477c900725423c6ca328eb104a600b405d825b1de100ee01c8837002a12dc6cf8e25079e078c7f4873f0f1e46544098e1480730054105803903c600ec4e99195108d00ee0088039002a082c0f189bb106e17141858125156614f42e9824f117100e61e790fb0062274a019c015106e00c487d835506c600cc33292811c323cdc1f08efc806712cc41b81890e761fdc39b879302e637044fa8f4b1e6a387c171808702ea145c3a592cf00c608340ac9145020e047c39187a90f86042c1be4031802a12cc0188dbb004200cc791866500723c7409092811d92082468082b51e1500e600a803100663c8c3328dbb0042334c1ad8e151a02405c8a2873b0906145428987f7111223c41138ef8806700c400a836b1c2a00cc1ab8f1c806300c40588882806300549398030806711c417f4031802a367c1cf9275037e48fa00ac0151b8a03ec012c0151b8a3d1c0188f2721f600947988039113a03c407b81cb010a4fc400e9005009a01bc2478155077500967a380311e4e43ec7a880331eaa39d401d83711c4600940448f0680773d1c0188f2721f63d440198f550c323d341e4863b175d00ce7a38033006339d400a8dc500623d5401e83bd078e3cfc7a6803b24920e7a01dd24d254e0954260803b089a20b4936403d80223c1c0188f551cea00546e2803d09822f4c0d9816d1d7900f673a8f5124923312018cf0700623af41e58f5f1ce900c61e58e75002a371401b9187004706c402e401580463d4473a8021002a00c49cd8ebc802b3c1c011804713da0e048ca80148063011c01181d11e0e39d401089ed1ea22ad40188f31099e02243aa8f5500674654793403180663d1c023802303a200c44f680430e8a357c9f89109046224b40848a63103e4794201931e8067011c01181d11e0e39d4258802113da3d441fa84f50c3e280c2cb8ebd156a3cc40218d5f181224b2018c023008e27b41b3801480473c1c87d8f27059a39d200ace75073e3c9a008c0310022412c0088033006204fc00a80c50c0a12ea008c03300620e6c03b80ab00a601dc05480d1006600c409f83632566005401e839b071e0044011948d0442086c16482ad03a604344f981b718421e1203bc033129a00c60198015002200f4011807703f226ec72881190156104426e803112be03e406d40ab8022034401189d3104a00cc00a803d247a130c655407780620454a46801500ee00f43a28115291a00cc00a838f022e031491e80ab0369045e00a8116822b47ac01e8033002a0454531923d022f108c6a24115802a01da07fc96d25a100ce8f5801500ee066c023803281a300541c78011007a008c068841108ae0f3c26d84dd09b203fc08a8481033647ac825920725a21f141038f00822b0054068845709ba465409f410d89e622d4523906b15050346008802301a2031400a803d16b6095412989bb0442298c91e8ebb22d242a2068c1e1120102ae1fa9207265d014e01e8a62802b1b8400a8053015501ce01f944a80a7090400ac59b002a43ec0684015802200544a690fb007a13dc31582af044a13f42a381ff021a229435c805300220e3c885845100e5043627b84fd0a8e07fc31582af0dc20044011852b06ea0e3c22840d18022005409f8011002a1b8401e811901fe085417c8011807a00448f581ab008e01dc00740cf81a20dc405c8d4924ea033a05cce751cca199c73b4011835600f400888830231004605c8011007a0434127811521f604fc566902d0d5e181c300838f06d60d6c8368bb508160c0208ac10d04aa093c0fc80b923d6004403d803d0b0e031491e828d22d22ad46c083f506ce0dac1c78389022a30843a98a88821b07e405c8011007a008c10c800d022e092c095838f06d60d9c0868395247a0c7a095c03d05f9045e011821928de07e48f58011007a161c0fb8511022e279c7328f17244e36e208bc03d05fa48f205cc0110fe2442c0068579181e47ac0118a97003a0ad49ac80b904ae16f42d1838f002200f491e8fd91329045601e80230b0e308455a86111f123e1c0a88e78821b) (ReplayFast.packedGroup 6 0xb47318079009239dc01c861b000a10240424079806648f40e8802d1ce2369403b91951cce30d45558787078206447368abf254e0c9c73440399b4a005487b89831cce00e400580e90f0e01c41ad8191011600eca2e8e6880ef03ec01680331e9600fc739923d00ee46546c98f2480ef01247a98ac51e4900b6238800500760ddc07d801506d60d5c1b1802d1cd6369473387111bbd00ce87d83cf006603ec238800500760dac1ab801506ee00b483d81ed1cd6399c6ef851b259d00ce01980cb000900ce87d801501920f3c01f803b06ee03ec03b80e100f200b40f68e691b4a39c47338e77005e0ca40198cc880ef43ec00a83cf00ed038607d835b21f600541e7803f01d203b47848dc701c207d479c40eda1f60f3c00a80fb06b600c4074c03f1ce2399c73b8e6b079a107c64740cb897e03ec204812a819303ec00a83cf21f601c40058077a78e01dc87b81bf007e24143328a12818b01c40054079800a022a001cb7901d2068403c80cb01da000c00d843307ee43f43e887c30016288c5bd83990829000e00d80e901da000c07481a102c203b40628a9b007e03cc3e990510e4a2de421f816115ea2df45118b29019225245b040f3a1fa313421f8a248197032c076c0ed007e2bd2076c06100f1032e07480cb153600fc0d08af502c2031400d846f20a22ca43e987250006288c076813f16c103b6221894881d3032c5bf40799706032c04181a102162dfc668801b00f2511c0498b28819703b4023801b16f203a40968b45283e01c400586c714460e1c2248b7716fa15ac0658c3d16f503a6038800b16f22e0c2e6810b00361b1c0d08a9b070e2ddc0748d2f063a1ffc071881516f64c9c2f7862081db288c00d80ed00e2002c36381a105322de4a0f812d070e11245a28b7716fa15ac88680cb063a20b45bd40ed81da014c1a88a9a81db042c0298dc2806b507c1b5803481d315ac1be905b0f49038e20280e907e231548a485ff08920eda048c86127ad022e1bf803a80cf220c54b809100ce08cc233811902ce1e6404586a9215503562d68ccc819b13b42b492fc81970b742fa929480eb037c00e4071889e01c406586dd08ee158c52b888d0d221934197821910920dd494e808d0fe20ea2038c32f0196033436e869108ee0e1c441831b06a60dd403a80710e1d03361b680cb2106012c01f89ff01ce1232065c0cb0ac6032c3a8803f0a660ab41c381168197095423b86dd0d16192c5399389007e0e54580400180020502050c03f026501ae8ca8098807f00fc03580a106da0802050c03f00d60bd40fc8a9702ae2702035c1f913762a5c76b403f83f200fc44182b5012208cc03384670b2e235c08c81b1014200549c8806b0182051c11a8a33028620c2035c1f9007e0ad444182330122019c23385970142435403588d702a2108c0658a330c3a0f2c5d740a1809e03b201fc1f9014203ec01f8005081203b491e8158807f028407c80f303f200fc72880d500a61044066897681ab028407d802d1bbe00fc00a81f92482049408f40cd92be038c38740b39e421874794403f81420354204803e814302cc08d80cd002a028408dc11b024e04a468080b3013104a608d8127002a02cc4e984b3246e197c1e58d7d062e1e343fc847d0236049c00a80b313a648dc30e923e824f0014344832e823702cc4dd8005019a0da419740b383f209544dd8201000a131448880b281c708bc3f240dda59e3c7206ac0150143002c29e801a813343ec024401188120f9c07481548017006c0ad8003179228ec04c8b850daa035406e812d0812507c5ac843104f6002c55b8b0b00220bb407180a102022cec077c145130d038e15d91ac8023000c5e4816901ba102406a8099170a04b45ac827b156e037c34c86e3013a006c36a815b1476507c218800b16160aa400e820f06d60d5c008933d1676028408040df802601640f440dd81322e1406a801b0daa056c5e7800705022adc073809316760404156811b0141035604c8b8502b6006c0018bc901aa4bcc1c38ba481ab13ac04c8b8500062f2451d815b003603545e7812d0e420e1c5ac8bbb174a038c7bd40d589d6006c2788ab701aa011c0e840d581322e140ad801b0daa28ec00b914b1bd9026600187511791000e001815b02c2006c83b87d71ffe1f4c39280990da628ec1f68b0b01aa0a248778b6d055a25d206acb0b00361b4c0ad816108ca250449e8b8523aa0ab4050813f02522cea04ccbcf01aa037c04c40d581aa058c00340d596b22f3c0ad801b02c2035427880df00f103565e78465156e049c59d80d5170a00ec0779109032e059c0ae816501ba01bc00e415d87ea09840dc905e81ab2f3c06f80d4824f2f3c06f801b0ada17c416e86d302b605844a0893d228e01e48268e590faa1f4427684ef102a049c31185150b4e409204cc15b00362f3c8a387dd0f061f44833816102ba412403c8b8509d613c455b8795167602648b3822c82bb056c5e791470fba1e0c0ae944f170a058ea398b0b0006058c51d415d82b6006c5e791470fae20043e89067156e05ac04c822d02ba0e2a0b5cb3b0f2a030a0b2c5f102b6451c3ea876908ca09a40c580ee82c7056c00d9135055a0bd442b415d89d6459a0acc3b1000a1d444c68157809e039a0aac931249a51d207ac35706aa284a008c01101e905460088454829f)) (q (ReplayFast.packedGroup 6 0x2cc14140298002072401081b1001e034c011d2a10111006600791e5202a00040228150801f094c04c800e802f43ec009400f802e0064007824f000200b43f8811904a6014c03f89151ab245842ed401784a6093c00780010392065c00b80af0039005e01f8019049e005c016800f000207240ca926905ea2c047f0847a802f093c016800f000207240cb830d130e051400b4019805a094c31d8018802700040e8400f849e0bd4007802d04a6004c02980198002021a009c04f001e00b4129863b020e093c02580010552046400f8015061a51bc10c80e500d207dc4c8803b0e6a06a405a839b14a200bc4fb84211e91003e129800103a2072426e81b1007e093c01682f5001e0c240d78169000a004c05183ab01ce2bd46a4804b10cd004e127802d000207440e484dd001e0c240b48005035e004c11082190032023c045800a801f0bd4016800103a213ac0e4803f003e1cd4196800f000a020ca3780a1018215b46378f1126ca288200cc8f5021e37f200bc0010295003601f92750019003e13781c4801b040c000c06b007e03ec000845305ea1d4423a80568003000401180330002003400b84eb007e0a7407880f704a203ec011805900ea071c16b812300de003c00f4017800a01c404f400f807e04cc2b6805f13fe00541ba84b7030602b421887370e7640a43fb85450cbe1e9400c88050ff60e1c3959067014a25240ed822a801b00fc07880f70002094401183850e761fdc007803301e203dc12880fb00b201d416b806f0019003e01f800101f60014038804f01b23604584400d8de600fc00a8375015a151432f80190052026a000c0f701e2003c0008039090200f402e8053020e02f401b900d002e088410c800d04ae05fc2ed401781f6095448a811101fd000600780fb28e607e407b80f100ea071c1eb806f04360014209804f058e12fc45f8001021a036c85080070a0d003e07d947303f2008c00b889d00a22ad400780050002038c3b39370801f008c00b80fb28e6014455a803d008e018c1108219001e003474f406380ba00dc07d825508b5014601e863b04aa28ac50c401781f651cc07b80f10046011c02c807505ae0f5c028806f0436013c2b082ef073e005a00cc0eb0032114202bc03f00464dc202ac40901de23b200bc007002d00060118047196a000400b40298dc61024265941f0c7a0d5c50281ee804700a401b8022805306c401481371d7500e60278372805300a40d88047001d00a60d88351036243ec443827f0052014c027888700ba00fc0d9836b06b600d401d82390d521ac409081e7002a4a047594033807e298a017c00326d204f415682450432074c048401f803e1d4401c401f966a007c04a80bf006600bc16480a8805f2cd400f8095005e02fa019cb35006602c48778039803e2ca2019cb35003e00cc05f802f165900ce87780cb1669007e019801f167201ec59a4033807201c400f8b4114220afc01940399662015402b80c50b9a0ba40a48299255600e499f405781020ba41fc814905322ccc41d8c3d0f02011c03c4055803e0ba40038b31018a00e602a81a50072313a02ac03f00aa29dc02b85c9189e2c944ff8247069e044a02bca0b00731dec406803f00aa29dc07e8b25048e0d3c0898ad8806701c400f808100aa04bc5088b41023a0e1c59e401f803e182c01f8032803f2cd4204805700aa29dc00f86e3013a1a640b781a7041e0b2408781e5043e04e41b58f8c803f020400f800b00e22cd2017c071000a015453b82d514e201ec04b401f82922c9415986450d9600fc0af85c90f021de43bf871f0eee1db440080770ad61c74a2a9129007242241be81ad118e232c29a8063003e00bc26780ab03b2458c14780d7052502ae29c86450c6a035490c40a9801602542c28b25029202a48d48a0881534fe4505409780962ce203dc0cb012e01ec05f80a90141025e06580cd012e02a405f82d501c102a60638149019e231204bc0bb0142031c0548465000a4e24218848701560b0404b827d005a3c0203dc0cd01961b3c23280050b8a2cc41fe80c3015202ec09a87d5102a05dc04b82c10156032403d935681872cc41fe81490196015453b80c327ae1f743c1883b165103860668465000a0c6c1b58465000a4d5c06640cf80aa29dc06580c2819b02c400540cba8e60bdc058803f15bd0326158810520822cc2058c0b1029102fe01f8ad6810301540408a768163282c05893f9165102c601f94730162059c2218133113e43f406687d10fa61db440680bf248e2b5205fc4430d92191415c879b20d621bc565866f0b962e2a058c0b118fe2b7202ac1b100aa0256a398056811700fc0674057807e2b6202ac1490036015c0018a77166a01c459d808b008e282c62782bf0efa1da404a8387187a04b49e48b33164244942fa8054812b000c53b801b00a62ce427882811e09022e02b8b3500e22cec001815f1416313c3c080798e3e422403bc387165d015e00d8003007e29dc59880570067282c0a493f915b200cc59c405785020ff446280bf034900e62b587a480670184005403181a6010c27381a305e606ba016c0fb006648f40e8802d007e00c48ca8a13155600e4038809480732ac422089ea806300fc01c8033009200b491e85b503a201dc6c98a63120a36ec30d803100ae00142a885610dc608f201cc0770066) (q (ReplayFast.packedGroup 5 0xdac9c4400180120054005801d0036000200ec003004e327425f8019000e137406d401b802a000c08a4015805a008c004801d000600bc00580190c3e51cc244400984aa002400a8017005a008c15681b10006093c1678021003216ac30e801b01a2012c00f401b802e006430e8013009200bc01484cf0796054a00ac255002e005401680230006093c01081c90032096c078861d04e22d5a004c00909ce4794021824f059240540698a8f15cd0026001824f059e00640208006800700242298003003600642f2800b04aa094c00e90e1145609ec65c401b805a18ec87d8061001600244bf8003002e00640118029079628bc5558733102e4fe40968baa8013002427d801b08260cd200dc02d0046006c030800b0d8e002487d802912fe005c48a83cb16f21ccc725810100890026004802d02de4012004c02d0362182c0e58c0900620024023803b009a0dea018c02d0c76177c0e5816f04a600c201ec4090079012e00d8131054a2e0a023c1690812037c02a4001800202e2004c0010011007e049801e808b261c00f403d844623b201cc22300b500de3f8801e806707ac00f402f800239ca015c199003d00a60008e668047000473740218002398200ec0011cc900660008e62802f000473b401580023922009c0011cd1003e378801e801b39b4000c00f001a00e4000923d005a0034002800f000230f401f83b1009e2aac17d8cf6801b0004009923d21f60032009c00f000200b408c8015096e01ac009808d007e00046c989891b760b6c015801c802701ac0078001005a046400a84b7007e088441b8fe90e7e1cf4384876b04aa0eac6c980b3050636ec1d2825900461d14758400f802600040e881c909ba006400b800f0052008412b8db900ce115c03285e50a5214fc4644029800207440e484dd001e008412b821910ba115a010c00103a243ec01682550041004e009802d082643ec010c03f002e06c4000813a8033005c00990fb0002316c0d8803f03021cfc3c78001257636ea00bc0170026104c0078257000a01c425f80b721f600840d8803f0052060200bc015002e00840d893830e7e1c24000803f03a200640078257005e088c01f8017006e0ad40194037804206c49c1873f0e12005c016803d0e7a1fe439b87930002072401f81b1073e003c9f88cf71de23ca41bb826501ea00da01ec03f004206c4011402f8002074401f802d002e00840d893830e7e1c2400c8001039206c41cf802127061cf43b5873f0e1200fc01181d5005d00de06e8e14803300040e4802103620064011403383620e7c01093830e6e40a425b89891d92155416d40298e7e1c24014402f9312) (ReplayFast.packedGroup 4 0x61d440004003800600b40114003800200fc17a845308e90006000800300a600140008003005a00d40134001802e001c001803f005e00c4001802700e2013c71d86e32022009422f8ebb0001000e002800f005a006400190fb0052008c0b4869900221b8c05390a1002601b40064005807e00b40118021007e00e40028009002a006c005844123aa0ebc00f400f805a00ec01f8017005a0bb400c802f0046187c00e816901be072c31d803d181200dc015800f0066019200bc019000600b401f944b0072002e01f8015002e00249fc800a800300040a7403b8002165a01cc00113fd00c60008108804f000408c4021800231ba00fc001143d00760008b088037000458040178002053200ac00115e900260008b04800f00fc00380710812101400a4007801201cc003401580020a740738af51612002c5808b03115201f2004c001007e0fd40738c9a800f000401f8409080e2762001c0e70003000c0008053005e000c0008053000e00b401180190c3e0212003c0090002000ca398019003e001c12980388013000c0008053002e00bc01680230c322ad475d923d110e00060008071005a00248ca9317000607e41298d4519ee2ed480a800680130004038800526ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30493 : (runProg 6 (evenMask 217) (s30493,get4 s30493 0) p30493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h82 h88 h90 h92 h100 h102 h104
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1084,(R (R Z5081 u78 78) u106 106),Z1084,Z1084⟩,⟨(R (R Z2264 u12 12) u36 36),Z5922,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3057 127),Z6936,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z261,(R Z4174 u78 78),Z261,Z261⟩,⟨Z1412,Z5220,Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R Z6203 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3217,(R Z7243 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2688,(R (R Z6400 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3328,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z885 u26 26),Z4710,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z2009 104),(R (R Z5714 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2850 127),Z6660,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,(R Z7678 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5134 u78 78),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2339,Z5990,Z2339,Z2339⟩,⟨Z3092,(R (R Z6956 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z317 15),Z4262,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1493,Z5263,Z1493,Z1493⟩,⟨(R u113 Z2536 113),(R Z6248 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),(R Z7291 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,Z4550,Z695,Z695⟩,⟨(R Z1786 u36 36),(R (R Z5433 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6476 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3399,(R (R Z7526 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z961,Z4773,Z961,Z961⟩,⟨Z2090,(R (R Z5765 u36 36) u100 100),Z2090,Z2090⟩,⟨(R u104 Z2899 104),(R Z6719 u92 92),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3665,Z7731,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1247,(R Z5168 u78 78),Z1247,Z1247⟩,⟨Z2361,(R Z6036 u82 82),Z2361,Z2361⟩,⟨Z3124,Z7032,Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),Z4310,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1520,(R Z5296 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6312,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),(R Z7339 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4587 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z5508,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2776 u38 38),Z6536,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3496,(R (R Z7556 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z985,Z4855,Z985,Z985⟩,⟨Z2141,(R (R Z5781 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3729,Z7796,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4122 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,Z5197,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6095,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3185,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z529 15),Z4448,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5341,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3295 127),Z7440,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4662 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1959 102),(R (R Z5653 u36 36) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2798 102),Z6584,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3553,Z7622,Z3553,Z3553⟩⟩,⟨⟨Z1053,Z4900,Z1053,Z1053⟩,⟨Z2218,Z5834,Z2218,Z2218⟩,⟨(R u90 Z2998 90),(R (R Z6905 u82 82) u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1094,(R Z5091 u78 78),Z1094,Z1094⟩,⟨(R u76 Z2287 76),(R Z5962 u82 82),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3068,Z6943,Z3068,Z3068⟩⟩,⟨⟨(R Z272 u38 38),(R Z4186 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1456,Z5243,Z1456,Z1456⟩,⟨(R u49 Z2524 49),(R Z6215 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3223,(R Z7253 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z630 15),Z4510,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5380 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u100 100),Z6436,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3357,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z889 u26 26),Z4720,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5734 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2860,Z6676,Z2860,Z2860⟩,⟨Z3633,(R Z7684 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1150 u24 24),(R Z5144 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2343,Z5999,Z2343,Z2343⟩,⟨Z3100,(R Z6979 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4274 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1497,(R (R Z5269 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2541,Z6263,Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R Z7295 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4568 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R (R Z5454 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R Z6483 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3455,(R (R Z7530 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z965,Z4781,Z965,Z965⟩,⟨Z2107,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z6760 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3680,Z7755,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z153,Z4006,Z153,Z153⟩,⟨(R u90 Z1265 90),(R (R Z5176 u78 78) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u102 Z2376 102),(R (R Z6046 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3140 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4330 u36 36) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1531 90),Z5305,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2575 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3267 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4628,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),Z5604,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2781,Z6548,Z2781,Z2781⟩,⟨Z3506,(R (R Z7560 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z4865 u36 36) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2148,(R (R Z5785 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2971,(R Z6825 u92 92),Z2971,Z2971⟩,⟨Z3742,Z7817,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4140 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,Z5202,Z1366,Z1366⟩,⟨(R Z2476 u40 40),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3196,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4458,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,Z5350,Z1606,Z1606⟩,⟨Z2645,(R (R Z6383 u24 24) u88 88),Z2645,Z2645⟩,⟨(R u127 Z3299 127),Z7484,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4672 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5669 u36 36) u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2811 63),Z6600,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3575,(R Z7642 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z1063,(R Z5062 u78 78),Z1063,Z1063⟩,⟨Z2235,(R Z5844 u106 106),Z2235,Z2235⟩,⟨(R u90 Z3009 90),(R Z6909 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R Z5100 u78 78),Z1110,Z1110⟩,⟨Z2301,Z5970,Z2301,Z2301⟩,⟨Z3079,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),Z4210,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1470,(R (R Z5248 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R Z6222 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3227,(R Z7264 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4516 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5399 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2700,(R Z6455 u92 92),Z2700,Z2700⟩,⟨Z3375,(R (R Z7517 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z940,Z4728,Z940,Z940⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5747,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6685,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3641,Z7692,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,(R (R (R Z5151 u36 36) u78 78) u100 100),Z1168,Z1168⟩,⟨Z2348,Z6012,Z2348,Z2348⟩,⟨Z3111,Z6997,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z341 79),(R Z4288 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1503,(R (R Z5273 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z6280,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4576 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2750,Z6495,Z2750,Z2750⟩,⟨Z3462,(R (R Z7537 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z970,(R (R Z4789 u36 36) u100 100),Z970,Z970⟩,⟨(R Z2130 u106 106),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),Z6776,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3701,Z7761,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4022 u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u90 Z1321 90),(R Z5186 u78 78),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6063,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3154 127),(R Z7192 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4356,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1539 90),Z5310,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2598 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3271 63),(R (R Z7406 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4638,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,(R (R Z5612 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u102 Z2789 102),Z6556,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3525,(R (R Z7564 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4885 u106 106),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R Z2162 u10 10),(R Z5817 u106 106),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2986,Z6844,Z2986,Z2986⟩,⟨Z3758,Z7839,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4150 u36 36) u78 78) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1388 u92 92),Z5206,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u104 Z2491 104),(R (R Z6187 u82 82) u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3201,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z4476 u36 36) u100 100),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1630 u24 24),Z5359,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,(R (R Z6388 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3318,(R (R Z7491 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z811,Z4690,Z811,Z811⟩,⟨(R u102 Z1968 102),Z5683,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2823 63),Z6615,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3594,(R Z7651 u92 92),Z3594,Z3594⟩⟩,⟨⟨Z1071,(R Z5068 u78 78),Z1071,Z1071⟩,⟨Z2240,(R Z5848 u106 106),Z2240,Z2240⟩,⟨(R u63 Z3025 63),(R Z6914 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5124 u78 78),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2326,(R Z5982 u92 92),Z2326,Z2326⟩,⟨Z3085,(R (R Z6951 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z308 15),Z4238,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1481,Z5257,Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R Z6232 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),(R Z7286 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,Z4534,Z691,Z691⟩,⟨(R Z1737 u38 38),Z5408,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6464 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3393,(R (R Z7521 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z950,(R (R (R Z4758 u36 36) u78 78) u100 100),Z950,Z950⟩,⟨Z2083,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2083,Z2083⟩,⟨(R u104 Z2888 104),Z6697,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3649,Z7722,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5155 u36 36) u78 78) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2354,Z6022,Z2354,Z2354⟩,⟨(R Z3120 u92 92),Z7022,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z349,Z4300,Z349,Z349⟩,⟨Z1510,(R Z5285 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3258 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4580 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R Z5471 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2764,Z6512,Z2764,Z2764⟩,⟨Z3489,(R (R Z7545 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z978,Z4811,Z978,Z978⟩,⟨(R Z2135 u73 73),(R (R Z5777 u36 36) u100 100),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2947 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3718,Z7768,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4034,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1341,(R Z5192 u78 78),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6083,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),(R Z7198 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4430 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5317 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3291 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4652 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5616 u36 36) u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2794,Z6568,Z2794,Z2794⟩,⟨Z3538,Z7582,Z3538,Z3538⟩⟩,⟨⟨Z1046,Z4892,Z1046,Z1046⟩,⟨Z2209,Z5823,Z2209,Z2209⟩,⟨(R Z2990 u26 26),Z6880,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3762,Z7848,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4162 u78 78) u106 106),Z244,Z244⟩,⟨Z1393,Z5214,Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R Z6195 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3211,(R (R Z7234 u82 82) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4490,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R Z1656 u88 88),Z5369,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2680,(R (R Z6395 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3324,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4698,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6624,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,(R Z7666 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z1076,(R Z5072 u78 78),Z1076,Z1076⟩,⟨Z2245,Z5859,Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R Z6920 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1085,(R Z5084 u78 78),Z1085,Z1085⟩,⟨Z2274,Z5954,Z2274,Z2274⟩,⟨(R u127 Z3061 127),Z6937,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z264,(R Z4176 u78 78),Z264,Z264⟩,⟨(R (R Z1418 u12 12) u26 26),Z5235,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6204 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3218,(R Z7244 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z620 15),Z4502,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5376 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2691,Z6408,Z2691,Z2691⟩,⟨Z3351,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z886 u26 26),Z4712,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u104 Z2010 104),(R (R Z5715 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2852 127),Z6663,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,(R Z7681 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R (R (R Z5138 u36 36) u78 78) u100 100),Z1129,Z1129⟩,⟨Z2340,Z5991,Z2340,Z2340⟩,⟨Z3094,(R (R Z6957 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z318 15),Z4266,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1494,Z5264,Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6255,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R Z7292 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4560 u36 36) u100 100),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1787 u36 36),Z5440,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6479 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3451,(R (R Z7527 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z962,(R (R Z4774 u36 36) u100 100),Z962,Z962⟩,⟨Z2096,(R (R Z5766 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u104 Z2902 104),Z6721,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3666,Z7736,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),(R (R Z5173 u78 78) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,Z6040,Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z7034,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4320,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1527 90),(R Z5297 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2570 113),Z6319,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3264,(R (R Z7398 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4588 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R (R Z5588 u36 36) u100 100),Z1897,Z1897⟩,⟨(R Z2777 u38 38),Z6539,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3498,(R (R Z7557 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z986,(R (R (R Z4861 u36 36) u100 100) u106 106),Z986,Z986⟩,⟨Z2142,(R (R Z5782 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3733,Z7804,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4126 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R (R Z5198 u36 36) u100 100),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6171 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3186,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z531 15),Z4450,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5342 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3296 127),Z7442,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4664 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5656 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2799 102),Z6587,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3557,(R Z7638 u92 92),Z3557,Z3557⟩⟩,⟨⟨Z1057,(R Z5057 u78 78),Z1057,Z1057⟩,⟨Z2219,(R Z5838 u106 106),Z2219,Z2219⟩,⟨Z3002,(R Z6906 u82 82),Z3002,Z3002⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3843,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R (R (R Z5092 u36 36) u78 78) u100 100),Z1095,Z1095⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5963 u82 82),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3071,Z6944,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z277 102),(R Z4188 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1465,Z5245,Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R Z6216 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3224,(R Z7255 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4513 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5381 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2697 u100 100),Z6439,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3359,(R (R Z7512 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z917,Z4722,Z917,Z917⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5736 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2880 u40 40),Z6679,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3635,(R Z7685 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R Z1153 u24 24),(R Z5146 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2344,Z6000,Z2344,Z2344⟩,⟨Z3105,(R Z6980 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4276 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1499,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6264,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),Z7305,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4570 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,Z5461,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6487 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,(R (R Z7533 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z966,Z4782,Z966,Z966⟩,⟨Z2108,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z6763 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,Z7757,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4010 u36 36) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u90 Z1268 90),(R (R Z5177 u78 78) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2377,(R (R Z6047 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3151 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4331 u36 36) u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1533 90),Z5307,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2593 u82 82),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3268 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4632,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),(R (R Z5609 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2782 102),Z6551,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3517,(R (R Z7561 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z4866 u36 36) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2150,(R (R Z5786 u36 36) u100 100),Z2150,Z2150⟩,⟨Z2976,(R Z6826 u92 92),Z2976,Z2976⟩,⟨Z3745,Z7833,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4142 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1367,Z5203,Z1367,Z1367⟩,⟨Z2477,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2477,Z2477⟩,⟨Z3197,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z555 79),Z4466,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1627 u24 24),Z5352,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,(R (R Z6384 u24 24) u88 88),Z2647,Z2647⟩,⟨(R u127 Z3300 127),Z7486,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4674,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5670 u36 36) u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2814 63),Z6607,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3585,(R Z7646 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z1065,(R (R (R Z5063 u36 36) u78 78) u100 100),Z1065,Z1065⟩,⟨Z2236,(R Z5845 u106 106),Z2236,Z2236⟩,⟨(R Z3012 u106 106),(R Z6911 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,(R Z5116 u78 78),Z1111,Z1111⟩,⟨Z2312,(R (R Z5974 u24 24) u88 88),Z2312,Z2312⟩,⟨Z3080,(R (R Z6948 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z300,(R (R Z4214 u36 36) u100 100),Z300,Z300⟩,⟨Z1471,(R Z5251 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z6223 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3228,(R Z7279 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z660 79),Z4522,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5400 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R Z6456 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3378,(R (R Z7518 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z941,Z4730,Z941,Z941⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5748,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6688,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3642,Z7693,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,(R (R (R Z5152 u36 36) u78 78) u100 100),Z1174,Z1174⟩,⟨Z2349,Z6015,Z2349,Z2349⟩,⟨Z3114,Z6998,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z343 79),Z4290,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1504,(R (R Z5274 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6287,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4577 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),(R (R Z5467 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,Z6496,Z2753,Z2753⟩,⟨Z3465,(R (R Z7541 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z972,Z4791,Z972,Z972⟩,⟨(R (R Z2131 u73 73) u106 106),(R (R Z5774 u36 36) u100 100),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,Z7762,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4024 u106 106),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R Z5188 u78 78),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨Z2401,Z6064,Z2401,Z2401⟩,⟨(R u127 Z3162 127),(R Z7193 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4422,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1541,Z5312,Z1541,Z1541⟩,⟨(R u49 Z2608 49),(R (R Z6361 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3272 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4640,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,(R (R Z5613 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2790,Z6559,Z2790,Z2790⟩,⟨Z3527,(R (R Z7565 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z1023,(R Z4887 u106 106),Z1023,Z1023⟩,⟨Z2189,(R Z5818 u106 106),Z2189,Z2189⟩,⟨(R Z2987 u26 26),Z6847,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3759,Z7842,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4152 u36 36) u78 78) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1389 u92 92),Z5207,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u104 Z2497 104),(R (R Z6188 u82 82) u92 92),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3203,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4484,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R Z1631 u24 24),Z5362,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2670 u36 36),(R (R Z6390 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3319,(R (R Z7496 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4692,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1969 102),Z5694,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3595,(R Z7658 u92 92),Z3595,Z3595⟩⟩,⟨⟨Z1072,(R Z5069 u78 78),Z1072,Z1072⟩,⟨Z2241,(R Z5849 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3031 63),(R Z6916 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5125 u78 78),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2327,(R Z5983 u92 92),Z2327,Z2327⟩,⟨Z3086,(R (R Z6953 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),Z4240,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1482,(R (R Z5258 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6235,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3235 63),(R Z7288 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4538,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z5413,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u49 Z2719 49),(R Z6472 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3394,(R (R Z7522 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨Z951,(R (R Z4761 u78 78) u106 106),Z951,Z951⟩,⟨Z2084,(R (R Z5762 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u104 Z2891 104),Z6703,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3651,Z7724,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3946 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5156 u36 36) u78 78) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2355,Z6023,Z2355,Z2355⟩,⟨(R Z3121 u92 92),Z7023,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z353,Z4302,Z353,Z353⟩,⟨Z1514,Z5288,Z1514,Z1514⟩,⟨(R u49 Z2550 49),Z6299,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3259 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4584 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),(R (R Z5472 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2766,Z6520,Z2766,Z2766⟩,⟨Z3491,(R (R Z7552 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z979,(R (R Z4828 u36 36) u100 100),Z979,Z979⟩,⟨Z2137,(R (R Z5778 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u113 Z2952 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3719,Z7782,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4036,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1343,Z5193,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6084,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),(R Z7199 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4432 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5320 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3292 127),(R Z7411 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4654 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5636 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2795 102),Z6571,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3540,Z7584,Z3540,Z3540⟩⟩,⟨⟨Z1048,Z4894,Z1048,Z1048⟩,⟨Z2212,Z5824,Z2212,Z2212⟩,⟨(R Z2991 u26 26),Z6881,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3763,Z7850,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z247,(R Z4166 u78 78),Z247,Z247⟩,⟨Z1399,(R Z5215 u106 106),Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R Z6196 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3212,(R (R Z7235 u82 82) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4492,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5371,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2682,(R (R Z6396 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3325,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4702,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R (R Z5711 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,(R Z7673 u92 92),Z3615,Z3615⟩⟩,⟨⟨Z1081,(R Z5075 u78 78),Z1081,Z1081⟩,⟨Z2248,Z5865,Z2248,Z2248⟩,⟨(R u127 Z3050 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1086,(R Z5086 u78 78),Z1086,Z1086⟩,⟨(R u76 Z2275 76),Z5955,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3062 127),Z6941,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4178 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1447,(R (R Z5237 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2520 49),(R Z6211 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3220,(R Z7246 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),Z4504,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5378 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),Z6411,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3352,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z887,Z4716,Z887,Z887⟩,⟨Z2029,(R (R Z5716 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2855,Z6672,Z2855,Z2855⟩,⟨Z3620,(R Z7682 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,(R (R Z5141 u78 78) u106 106),Z1141,Z1141⟩,⟨Z2341,Z5995,Z2341,Z2341⟩,⟨Z3096,(R (R Z6958 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z320 15),Z4268,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1495,Z5266,Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6256,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z697 u10 10),(R (R (R Z4562 u36 36) u100 100) u106 106),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1788 u36 36),(R (R Z5444 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6480 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,(R (R Z7528 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z963,(R Z4777 u106 106),Z963,Z963⟩,⟨Z2099,(R (R Z5767 u36 36) u100 100),Z2099,Z2099⟩,⟨(R Z2907 u88 88),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3668,Z7744,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z139,Z3998,Z139,Z139⟩,⟨(R Z1260 u26 26),(R (R Z5174 u78 78) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2367,Z6042,Z2367,Z2367⟩,⟨(R u63 Z3128 63),Z7036,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4324,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1528,Z5301,Z1528,Z1528⟩,⟨(R u113 Z2572 113),Z6344,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4624 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),(R (R Z5598 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2778 u38 38),Z6540,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3501,(R (R Z7558 u24 24) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z990,(R (R Z4862 u36 36) u100 100),Z990,Z990⟩,⟨Z2144,(R (R Z5783 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2965,(R (R Z6804 u24 24) u88 88),Z2965,Z2965⟩,⟨Z3735,Z7811,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4128 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1361,Z5200,Z1361,Z1361⟩,⟨Z2454,(R Z6172 u82 82),Z2454,Z2454⟩,⟨Z3194,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4452,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5345 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3297 127),Z7451,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4668 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5659,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2801,Z6588,Z2801,Z2801⟩,⟨Z3560,(R Z7639 u92 92),Z3560,Z3560⟩⟩,⟨⟨Z1058,(R Z5060 u78 78),Z1058,Z1058⟩,⟨Z2223,(R Z5839 u106 106),Z2223,Z2223⟩,⟨(R u90 Z3004 90),(R Z6907 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1096,(R (R Z5095 u78 78) u106 106),Z1096,Z1096⟩,⟨Z2295,(R Z5964 u82 82),Z2295,Z2295⟩,⟨Z3073,Z6945,Z3073,Z3073⟩⟩,⟨⟨(R u102 Z283 102),Z4202,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1468,Z5246,Z1468,Z1468⟩,⟨(R u113 Z2526 113),(R Z6219 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3225,(R Z7256 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4514 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5392,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2698 u100 100),Z6444,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3372,(R (R Z7513 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z922,Z4724,Z922,Z922⟩,⟨(R u104 Z2064 104),(R Z5737 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2881 u24 24),Z6683,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3637,Z7688,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5149 u36 36) u78 78) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2345,Z6007,Z2345,Z2345⟩,⟨Z3108,Z6987,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z335 79),Z4282,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1500,(R (R Z5271 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6272,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4572 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,Z5463,Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z6488 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,(R (R Z7534 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z967,Z4783,Z967,Z967⟩,⟨Z2109,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2109,Z2109⟩,⟨(R u49 Z2927 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3688,Z7758,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4012 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1287 u73 73),(R Z5179 u78 78),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R u102 Z2382 102),(R (R Z6048 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3152 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4332 u36 36) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1535,Z5308,Z1535,Z1535⟩,⟨Z2594,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2594,Z2594⟩,⟨(R u63 Z3269 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4634,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2787 102),Z6552,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3521,(R (R Z7562 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R (R Z4867 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2153,(R (R Z5787 u36 36) u100 100),Z2153,Z2153⟩,⟨Z2977,(R Z6827 u92 92),Z2977,Z2977⟩,⟨Z3746,Z7835,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4144 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨(R Z2478 u40 40),(R Z6184 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3198,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z556 79),Z4470,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1628 u24 24),(R (R Z5353 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2652,(R (R Z6386 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3316,Z7488,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z793 79),Z4680,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5671 u36 36) u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R Z7647 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z1069,(R Z5065 u78 78),Z1069,Z1069⟩,⟨Z2237,(R Z5846 u106 106),Z2237,Z2237⟩,⟨Z3018,(R Z6912 u82 82),Z3018,Z3018⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,(R (R (R Z5117 u36 36) u78 78) u100 100),Z1122,Z1122⟩,⟨Z2318,(R (R Z5976 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3082,(R (R Z6949 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4216 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1478,Z5254,Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z6227 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3229,(R Z7281 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4526 u106 106),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5401 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2705 49),(R Z6460 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3380,(R (R Z7519 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z948,(R Z4751 u78 78),Z948,Z948⟩,⟨(R u104 Z2076 104),Z5749,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6691,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3644,Z7696,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5153 u36 36) u78 78) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2351,Z6016,Z2351,Z2351⟩,⟨Z3118,Z6999,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z344 79),Z4294,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1508,(R (R Z5275 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6292,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4578 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1815 u100 100),(R (R Z5469 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,Z6503,Z2755,Z2755⟩,⟨Z3467,(R (R Z7542 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z973,(R Z4792 u106 106),Z973,Z973⟩,⟨(R (R Z2133 u73 73) u106 106),(R (R Z5775 u36 36) u100 100),(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3708,Z7765,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4026,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u90 (R u74 Z1333 74) 90),(R Z5189 u78 78),(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6068,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),(R Z7196 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4424,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1544 90),Z5315,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2610 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3273 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4648,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5614 u36 36) u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2791 102),Z6563,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3531,(R (R Z7566 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z1025,(R Z4888 u106 106),Z1025,Z1025⟩,⟨Z2191,(R Z5819 u106 106),Z2191,Z2191⟩,⟨(R Z2988 u26 26),Z6870,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3760,Z7843,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4158 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1390 u92 92),Z5211,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u104 Z2498 104),(R Z6191 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3208,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z600 76),(R Z4486 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5363 u36 36) u100 100),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2671 u36 36),(R (R Z6392 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3320,(R (R Z7497 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4694,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1975 102),Z5704,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2834 127),Z6619,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3596,(R Z7662 u92 92),Z3596,Z3596⟩⟩,⟨⟨Z1074,(R Z5070 u78 78),Z1074,Z1074⟩,⟨Z2242,(R Z5852 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3037 63),Z6917,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3866,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R Z1126 u88 88),(R Z5126 u78 78),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2328,(R Z5984 u92 92),Z2328,Z2328⟩,⟨Z3087,(R (R Z6954 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z314 15),Z4246,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1490,(R Z5261 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R Z7289 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z693 u10 10),Z4542,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨Z2724,(R Z6474 u92 92),Z2724,Z2724⟩,⟨Z3395,(R (R Z7523 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z952,Z4768,Z952,Z952⟩,⟨Z2086,(R (R Z5763 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2896,(R Z6714 u82 82),Z2896,Z2896⟩,⟨Z3661,Z7726,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R (R Z5165 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2358,Z6024,Z2358,Z2358⟩,⟨(R Z3122 u92 92),Z7026,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z354,Z4306,Z354,Z354⟩,⟨Z1515,(R Z5294 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2551 49),(R Z6303 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3260 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4585 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),Z5486,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,Z6527,Z2768,Z2768⟩,⟨Z3493,(R (R Z7553 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z980,(R (R Z4849 u36 36) u100 100),Z980,Z980⟩,⟨Z2138,(R (R Z5779 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3725,Z7790,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4038,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1344,Z5195,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6087,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3175,(R Z7200 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5325,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3293 127),(R Z7432 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4658 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1956 102),Z5647,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2796 102),Z6572,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3542,Z7591,Z3542,Z3542⟩⟩,⟨⟨Z1051,Z4898,Z1051,Z1051⟩,⟨Z2215,Z5827,Z2215,Z2215⟩,⟨Z2992,(R Z6901 u82 82),Z2992,Z2992⟩,⟨Z3764,Z7851,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z249,(R Z4170 u78 78),Z249,Z249⟩,⟨Z1401,Z5216,Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z6199 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,(R (R Z7236 u82 82) u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u76 Z609 76),Z4494,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1659,Z5372,Z1659,Z1659⟩,⟨Z2684,(R (R Z6398 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3326,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4706,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),(R (R Z5712 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),Z6656,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,(R Z7674 u92 92),Z3616,Z3616⟩⟩,⟨⟨Z1082,(R Z5077 u78 78),Z1082,Z1082⟩,⟨Z2254,Z5869,Z2254,Z2254⟩,⟨(R u127 Z3051 127),Z6933,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1093,(R Z5087 u78 78),Z1093,Z1093⟩,⟨(R u76 Z2278 76),Z5956,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3063 127),Z6942,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4180 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1452,(R Z5240 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2522 49),(R Z6212 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3221,(R Z7251 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5379 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2695,Z6420,Z2695,Z2695⟩,⟨Z3353,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R Z888 u26 26),Z4718,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5733 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2859,Z6675,Z2859,Z2859⟩,⟨Z3632,(R Z7683 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R Z5143 u78 78),Z1142,Z1142⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨Z3099,(R Z6972 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z328 79),Z4270,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1496,Z5267,Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6260,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),Z7294,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u36 36),Z5451,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6482 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3454,(R (R Z7529 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z964,Z4780,Z964,Z964⟩,⟨Z2104,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2104,Z2104⟩,⟨(R u49 Z2917 49),(R Z6754 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3670,Z7754,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,⟨(R u90 Z1262 90),(R (R Z5175 u78 78) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2369 u38 38),Z6043,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3138 63),(R Z7173 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4329 u36 36) u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1530,Z5303,Z1530,Z1530⟩,⟨(R u113 Z2573 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4626,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),(R Z5601 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2779 u38 38),Z6547,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3505,(R (R Z7559 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1006,(R (R Z4864 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2147,(R (R Z5784 u36 36) u100 100),Z2147,Z2147⟩,⟨Z2966,(R (R Z6805 u24 24) u88 88),Z2966,Z2966⟩,⟨Z3741,Z7814,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4138 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,(R Z5201 u106 106),Z1364,Z1364⟩,⟨(R Z2475 u40 40),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3195,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4456,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5348,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3298 127),Z7459,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4670 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5668 u36 36) u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2806,Z6591,Z2806,Z2806⟩,⟨Z3561,(R Z7640 u92 92),Z3561,Z3561⟩⟩,⟨⟨Z1059,(R Z5061 u78 78),Z1059,Z1059⟩,⟨Z2229,(R Z5843 u106 106),Z2229,Z2229⟩,⟨(R u90 Z3006 90),(R Z6908 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1100 u24 24),(R Z5099 u78 78),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2300,Z5968,Z2300,Z2300⟩,⟨Z3075,(R (R Z6946 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u102 Z289 102),Z4206,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1469,Z5247,Z1469,Z1469⟩,⟨(R u113 Z2527 113),(R Z6220 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3226,(R Z7263 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4515 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z5398 u106 106),Z1712,Z1712⟩,⟨(R Z2699 u100 100),(R Z6451 u92 92),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3373,(R (R Z7516 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z935,Z4726,Z935,Z935⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5743,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6684,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3639,Z7691,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),Z1167,Z1167⟩,⟨Z2347,Z6011,Z2347,Z2347⟩,⟨Z3109,Z6990,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z340 79),(R Z4286 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1502,(R (R Z5272 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u49 Z2544 49),Z6276,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4574 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),(R (R Z5465 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6492 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,(R (R Z7535 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z969,Z4788,Z969,Z969⟩,⟨Z2121,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2121,Z2121⟩,⟨(R u49 Z2929 49),(R Z6767 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3697,Z7759,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4018,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R Z5183 u78 78),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u102 Z2388 102),(R Z6056 u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3153 127),(R Z7191 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4344 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1537 90),Z5309,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2597 49),(R (R Z6359 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3270 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4636,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1907 102),(R (R Z5611 u36 36) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2788,Z6555,Z2788,Z2788⟩,⟨Z3524,(R (R Z7563 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z4883 u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2159 u10 10),(R (R Z5788 u36 36) u100 100),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2982,Z6842,Z2982,Z2982⟩,⟨Z3756,Z7836,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4146 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z5205,Z1382,Z1382⟩,⟨(R Z2479 u40 40),(R (R Z6186 u82 82) u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3200,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4474 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1629,(R Z5356 u106 106),Z1629,Z1629⟩,⟨Z2658,(R (R Z6387 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3317,(R (R Z7490 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z794 79),Z4682,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1967 102),Z5681,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2820 63),Z6611,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3591,(R Z7648 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z1070,(R (R Z5066 u78 78) u106 106),Z1070,Z1070⟩,⟨Z2238,(R Z5847 u106 106),Z2238,Z2238⟩,⟨(R u63 Z3024 63),(R Z6913 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5120 u78 78) u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2319,Z5980,Z2319,Z2319⟩,⟨Z3084,(R (R Z6950 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z305 15),(R Z4226 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1480,Z5256,Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R Z6228 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3232 63),(R Z7282 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,Z4530,Z686,Z686⟩,⟨(R Z1736 u36 36),(R Z5402 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2706 49),(R Z6463 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3392,(R (R Z7520 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z949,(R Z4753 u78 78),Z949,Z949⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5751,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2886,Z6695,Z2886,Z2886⟩,⟨Z3645,Z7718,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5154 u36 36) u78 78) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2352,Z6019,Z2352,Z2352⟩,⟨(R Z3119 u92 92),Z7007,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z346 79),Z4298,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1509,(R (R Z5276 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u49 Z2548 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4579 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R (R Z5470 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2757,Z6504,Z2757,Z2757⟩,⟨Z3488,(R (R Z7543 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z974,(R (R Z4803 u36 36) u100 100),Z974,Z974⟩,⟨(R (R Z2134 u73 73) u106 106),(R (R Z5776 u36 36) u100 100),(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨(R u113 Z2946 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3710,Z7766,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4030,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5190 u78 78),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6071,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),(R Z7197 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4426,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1550 u78 78),Z5316,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u113 Z2621 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3274 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R Z4650 u106 106),Z758,Z758⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5615 u36 36) u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2793 102),Z6564,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3536,Z7578,Z3536,Z3536⟩⟩,⟨⟨Z1038,Z4890,Z1038,Z1038⟩,⟨Z2197,(R Z5821 u106 106),Z2197,Z2197⟩,⟨(R Z2989 u26 26),Z6873,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3761,Z7845,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4160 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1392 u92 92),(R (R Z5212 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2503,(R Z6192 u82 82),Z2503,Z2503⟩,⟨Z3209,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4488 u106 106),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1655 u92 92),(R Z5366 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2678,(R (R Z6394 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3321,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4696,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R (R Z5709 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6623,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3613,(R Z7664 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z1075,(R Z5071 u78 78),Z1075,Z1075⟩,⟨Z2243,Z5853,Z2243,Z2243⟩,⟨(R u127 Z3045 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u82 82),(R (R (R Z5128 u36 36) u78 78) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2331,Z5987,Z2331,Z2331⟩,⟨Z3091,(R (R Z6955 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z315 15),Z4255,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1491,Z5262,Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),(R Z7290 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4546,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1783,Z5417,Z1783,Z1783⟩,⟨(R u113 Z2727 113),(R Z6475 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3397,(R (R Z7525 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z960,Z4771,Z960,Z960⟩,⟨Z2089,(R (R Z5764 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u104 Z2897 104),(R (R Z6717 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3663,Z7728,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R Z5166 u78 78),Z1235,Z1235⟩,⟨Z2360,(R Z6035 u82 82),Z2360,Z2360⟩,⟨(R Z3123 u92 92),Z7030,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z364,Z4308,Z364,Z364⟩,⟨Z1516,(R Z5295 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2568 113),Z6311,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3261 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4586 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z5506,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),Z6535,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3495,(R (R Z7555 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z984,(R Z4852 u106 106),Z984,Z984⟩,⟨Z2139,(R (R Z5780 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u113 Z2955 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3726,Z7793,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,⟨Z1349,Z5196,Z1349,Z1349⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6091,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R Z7201 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z524 15),(R Z4444 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5326,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3294 127),Z7439,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4660 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1957 102),Z5648,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2797,Z6580,Z2797,Z2797⟩,⟨Z3543,Z7596,Z3543,Z3543⟩⟩,⟨⟨Z1052,Z4899,Z1052,Z1052⟩,⟨Z2217,Z5828,Z2217,Z2217⟩,⟨(R u90 Z2995 90),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3765⟩⟩,⟨⟨⟨Z258,(R Z4172 u78 78),Z258,Z258⟩,⟨Z1403,Z5218,Z1403,Z1403⟩,⟨(R u49 Z2514 49),(R Z6200 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3215,(R (R Z7237 u82 82) u92 92),Z3215,Z3215⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4498,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5374 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2686,(R (R Z6399 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3327,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4708,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z5713 u36 36) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2849 127),Z6659,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,(R Z7677 u92 92),Z3617,Z3617⟩⟩,⟨⟨Z1083,(R (R (R Z5078 u36 36) u78 78) u100 100),Z1083,Z1083⟩,⟨(R Z2263 u36 36),Z5871,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3056 127),Z6935,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30493 ok30493)
