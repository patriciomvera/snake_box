import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s23577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150269686876188377104) (lf 57349) (lf 57349)) (node (lf 352291) (lf 1062924286098661384) (lf 352291) (lf 352291)) (node (lf 1744981) (lf 945849388021465130) (lf 1744981) (lf 1744981)) (lf 68727732084845)) (node (node (lf 13624500363) (lf 7084387477402337886232) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322962) (lf 990899676537126980) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1567320846287667228) (lf 8117414167024857743410) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3260681)) (node (node (lf 46731190542357) (lf 1116988373152940072) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581245) (lf 8707664918298619166728) (lf 1581245) (lf 1581245)) (node (lf 7449976939) (lf 1044942873474957380) (lf 7449976939) (lf 7449976939)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 116560715481146) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15637979273) (lf 7748398204264028389396) (lf 15637979273) (lf 15637979273)) (lf 7718199347) (lf 3244397))) (node (node (node (lf 4630585349) (lf 9150404794865009737744) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 882786897200971796) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045589) (lf 108863999754296) (lf 64327672045589) (lf 64327672045589)) (lf 1153060608667254972)) (node (node (lf 9731956871) (lf 138548666662936) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 1062964968028889170) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17181671632) (lf 8117414170323392626744) (lf 17181671632) (lf 17181671632)) (lf 3195157)) (node (node (lf 1237015) (lf 1116998268757737512) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601592) (lf 936823497069035528) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68727060930661) (lf 3227975)) (node (node (lf 121506572230805) (lf 7896134310629814681664) (lf 121506572230805) (lf 121506572230805)) (node (lf 129207314768011) (lf 7231952420594004721684) (lf 129207314768011) (lf 129207314768011)) (lf 8121147507) (lf 3309941))) (node (node (node (lf 13355901063) (lf 9150539902853831098384) (lf 13355901063) (lf 13355901063)) (node (lf 15772115115) (lf 12819333180) (lf 15772115115) (lf 15772115115)) (node (lf 65426780905495) (lf 12617416764) (lf 65426780905495) (lf 65426780905495)) (lf 1958079)) (node (node (lf 10035389081661512728588) (lf 1080949679992406044) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11511308769138242404376) (lf 7748299118475156291592) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 7315726437) (lf 7674728343549600366652) (lf 7315726437) (lf 7315726437)) (lf 3473695)) (node (node (lf 1677910037) (lf 9150422825756193669166) (lf 1677910037) (lf 1677910037)) (node (lf 1728707) (lf 91268860657676) (lf 1728707) (lf 1728707)) (lf 16175194319) (lf 3162451)) (node (node (lf 778273) (lf 136353669906516) (lf 778273) (lf 778273)) (node (lf 1071971074416656526) (lf 107763280150566) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 66528440393833) (lf 13087408144))) (node (node (node (lf 83572548509830) (lf 864774695634141208) (lf 83572548509830) (lf 83572548509830)) (node (lf 1071961176664260774) (lf 882810542673657912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961290) (lf 13556940874) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105585)) (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 103363220307976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781959) (lf 945859283626115132) (lf 16577781959) (lf 16577781959)) (lf 3506479)) (node (node (lf 828750302635262088) (lf 9298023804341949300790) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14430101703) (lf 7674692288364302270476) (lf 14430101703) (lf 14430101703)) (lf 13577380161132323242064) (lf 3178845)) (node (node (lf 2214830097) (lf 9298140911126400680014) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222141603906) (lf 107763548586026) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8389615723) (lf 14228676692)))) (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 882810539720867852) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933397) (lf 101167015591986) (lf 5704933397) (lf 5704933397)) (lf 68727329235005)) (node (node (lf 15944059559941) (lf 9150422813661565763608) (lf 15944059559941) (lf 15944059559941)) (node (lf 1548473) (lf 107764958265412) (lf 1548473) (lf 1548473)) (node (lf 139103053766869) (lf 8117450195821876772914) (lf 139103053766869) (lf 139103053766869)) (lf 3195149)) (node (node (lf 10182981046450943836164) (lf 954863182198259752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548445) (lf 7748479262460251439112) (lf 1548445) (lf 1548445)) (node (lf 7181262891) (lf 1044956067614490716) (lf 7181262891) (lf 7181262891)) (lf 3473729)) (node (node (lf 33537319477269) (lf 9298086856935755857978) (lf 33537319477269) (lf 33537319477269)) (node (lf 127556637982856) (lf 101165002326036) (lf 127556637982856) (lf 127556637982856)) (lf 16846315699) (lf 3285391))) (node (node (node (lf 1105927) (lf 9297996761853464100880) (lf 1105927) (lf 1105927)) (node (lf 1333122668064743462) (lf 945837291984273428) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 117112149942421) (lf 120958627840056) (lf 117112149942421) (lf 117112149942421)) (lf 1007727)) (node (node (lf 13892706443) (lf 9298086838244058185752) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 5460866824533992112136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 7748515317645549535288) (lf 876645) (lf 876645)) (lf 3326229)) (node (node (lf 5838921751) (lf 14362001448) (lf 5838921751) (lf 5838921751)) (node (lf 869299194305118368) (lf 990866692597579784) (lf 869299194305118368) (lf 869299194305118368)) (lf 1639378441399517284) (lf 3162443)) (node (node (lf 121506840682637) (lf 9298113881832055013440) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053962173196812426) (lf 7231970434992514236436) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7986667575) (lf 3539321))) (node (node (node (lf 13745036271623) (lf 9298275985030361579536) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400973) (lf 13557555274) (lf 1400973) (lf 1400973)) (node (lf 135254360342678) (lf 120959433146436) (lf 135254360342678) (lf 135254360342678)) (lf 8658067569)) (node (node (lf 114908697059469) (lf 7600842270470639566876) (lf 114908697059469) (lf 114908697059469)) (node (lf 106115288719513) (lf 91268592222216) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315693637) (lf 882808888842813500) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 3825410057) (lf 116559910174766) (lf 3825410057) (lf 3825410057)) (node (lf 1459221259480481796) (lf 107761535320076) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16040911055) (lf 3342675)) (node (node (lf 1319067) (lf 136353804124246) (lf 1319067) (lf 1319067)) (node (lf 62127843434513) (lf 127554489745446) (lf 62127843434513) (lf 62127843434513)) (lf 8121131065) (lf 963877532842246168))) (node (node (node (lf 2885787659) (lf 1080947480969150488) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 936849883938816056) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 129756331606096) (lf 138003542139091) (lf 138003542139091)) (lf 3187075)) (node (node (lf 5570453523) (lf 119857237147676) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 114358336749576) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 8707908141265799938108) (lf 1908841) (lf 1908841)) (lf 3309875)) (node (node (lf 6107144219) (lf 9150512902146787754038) (lf 6107144219) (lf 6107144219)) (node (lf 14430036103) (lf 8707709956493916209164) (lf 14430036103) (lf 14430036103)) (lf 141303419347177) (lf 3318163)) (node (node (lf 4362346513) (lf 666607518017028104) (lf 4362346513) (lf 4362346513)) (node (lf 133605092925651) (lf 129753781469226) (lf 133605092925651) (lf 133605092925651)) (lf 8255332411) (lf 16644595832)))) (node (node (node (node (lf 1204359) (lf 819734300642836496) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 990868890211549196) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241820741) (lf 114361155321906) (lf 6241820741) (lf 6241820741)) (lf 114852675792889672121417788)) (node (node (lf 9731940491) (lf 9150449835259330035736) (lf 9731940491) (lf 9731940491)) (node (lf 103366442500244) (lf 1044943972181205062) (lf 103366442500244) (lf 103366442500244)) (node (lf 16980353181) (lf 7748569357542543196210) (lf 16980353181) (lf 16980353181)) (lf 3326221)) (node (node (lf 117108257235091) (lf 864793387331960872) (lf 117108257235091) (lf 117108257235091)) (node (lf 516155) (lf 7748515291257270468616) (lf 516155) (lf 516155)) (lf 15906726059) (lf 3178821)) (node (node (lf 51131384569877) (lf 9298276008120105762874) (lf 51131384569877) (lf 51131384569877)) (node (lf 58829979639883) (lf 111060607123476) (lf 58829979639883) (lf 58829979639883)) (lf 68727597867093) (lf 3457393))) (node (node (node (lf 4765048839) (lf 9298023783451228373008) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 12819152934) (lf 32438747488267) (lf 32438747488267)) (node (lf 120960574963860) (lf 107764756545596) (lf 120960574963860) (lf 120960574963860)) (lf 2105591)) (node (node (lf 7600842263877932630150) (lf 9298239960631389061144) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023607) (lf 7231754255613330292744) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 936849885348102200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473689)) (node (node (lf 14429659287) (lf 16912449576) (lf 14429659287) (lf 14429659287)) (node (lf 1153027620231119008) (lf 6272559594774731063308) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16980517101) (lf 3293515)) (node (node (lf 6936696433977169445004) (lf 116562057658446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 100949364644900102929465358) (lf 8117450179329202356244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712130743) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 7084252369413516525592) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1941645) (lf 15839256684) (lf 1941645) (lf 1941645)) (node (lf 5839167513) (lf 111063962566726) (lf 5839167513) (lf 5839167513)) (lf 8657969217)) (node (node (lf 114909770817677) (lf 102265050841116) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711622809) (lf 7231889363602151653384) (lf 16711622809) (lf 16711622809)) (node (lf 7047274535) (lf 8560181066288524214332) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 88520954912905) (lf 138550143057966) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 3277145)) (node (node (lf 1269911) (lf 136355548954736) (lf 1269911) (lf 1269911)) (node (lf 16174948559) (lf 7305757421183091310630) (lf 16174948559) (lf 16174948559)) (lf 141303956185273) (lf 963877533110681628))) (node (node (node (lf 9597722763) (lf 7084333434206809341976) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 1062950674377728056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126020867820175514) (lf 129757136912476) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3285391)) (node (node (lf 14161191059) (lf 7896134290838605381660) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311901) (lf 9127755784) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044900) (lf 891820486144081988) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309881)) (node (node (lf 10537361547) (lf 9298276005921082507318) (lf 10537361547) (lf 10537361547)) (node (lf 14027382981) (lf 8707854071681992327180) (lf 14027382981) (lf 14027382981)) (lf 1085498367919587536) (lf 3260771)) (node (node (lf 1319069) (lf 860288693024784392) (lf 1319069) (lf 1319069)) (node (lf 133605361377491) (lf 7305757423382114566186) (lf 133605361377491) (lf 133605361377491)) (lf 16980599003) (lf 1117010368419266646)))) (node (node (node (node (lf 1597587) (lf 963849490866176016) (lf 1597587) (lf 1597587)) (node (lf 126456052433063) (lf 860280997248581652) (lf 126456052433063) (lf 126456052433063)) (node (lf 5704818709) (lf 129754318340146) (lf 5704818709) (lf 5704818709)) (lf 1153060609606910140)) (node (node (lf 3154255887) (lf 117657945423896) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 945870277333106768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 945853786067976242) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 117108525703317) (lf 12885426216) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564859) (lf 8707754990291166740488) (lf 1564859) (lf 1564859)) (lf 15772246187) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 119859653066816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328513094792527882) (lf 127553281785876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13724918087124272316500) (lf 3178869))) (node (node (node (lf 13355786375) (lf 119856431841296) (lf 13355786375) (lf 13355786375)) (node (lf 12550791339) (lf 882798991828877354) (lf 12550791339) (lf 12550791339)) (node (lf 5839151175) (lf 115461338054716) (lf 5839151175) (lf 5839151175)) (lf 2056431)) (node (node (lf 44531361898505) (lf 864776894657396764) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953443865) (lf 630578722407284744) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990891) (lf 990893080876646456) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 14429642887) (lf 1117009263874179112) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 7305577262904345001996) (lf 680003) (lf 680003)) (lf 7584210991) (lf 3457359)) (node (node (lf 8117414155484147122316) (lf 138552290541646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912858300559) (lf 1062930883705405460) (lf 114912858300559) (lf 114912858300559)) (lf 16577781943) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 8855139800492854706200) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594819598) (lf 882803389875388466) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 189121772027928) (lf 129755660517446) (lf 189121772027928) (lf 189121772027928)) (lf 17249050817)) (node (node (lf 936836693155233932) (lf 105563585773596) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33539064487979) (lf 8707628889501600137224) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257863) (lf 8560226102284798001212) (lf 15638257863) (lf 15638257863)) (lf 3326251)) (node (node (lf 720660063086346376) (lf 9150422830154240180278) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12027664488512300269574) (lf 8117369110137863028748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 70926084186217) (lf 3440987)) (node (node (lf 1564823) (lf 9298113889528636407886) (lf 1564823) (lf 1564823)) (node (lf 1728595) (lf 945847188998209574) (lf 1728595) (lf 1728595)) (lf 1153058410315186360) (lf 13087719478))) (node (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 891820484734795844) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 15838642284) (lf 68725718605853) (lf 68725718605853)) (lf 3350935)) (node (node (lf 14161240211) (lf 9150666010240467468316) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 7674647250169005228040) (lf 12685107357) (lf 12685107357)) (node (lf 16712016103) (lf 945863681672626244) (lf 16712016103) (lf 16712016103)) (lf 3178813)) (node (node (lf 14698111123) (lf 8855301948771138011194) (lf 14698111123) (lf 14698111123)) (node (lf 14027382921) (lf 7231889370199221420052) (lf 14027382921) (lf 14027382921)) (lf 1990771) (lf 3211625)) (node (node (lf 12953329809) (lf 909801897895477256) (lf 12953329809) (lf 12953329809)) (node (lf 8043744303020015894674) (lf 8707746001783609655338) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846250203) (lf 6862873421732043227152))))) (node (node (node (node (node (lf 90117) (lf 9297843639466133225488) (lf 90117) (lf 90117)) (node (lf 417827) (lf 666609717040283660) (lf 417827) (lf 417827)) (node (lf 6241820755) (lf 8707854088174666743850) (lf 6241820755) (lf 6241820755)) (lf 70926889558125)) (node (node (lf 7453250302387237781643) (lf 102264782405656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515699) (lf 1044942872669577284) (lf 1515699) (lf 1515699)) (node (lf 14832853205) (lf 8560136024794692288562) (lf 14832853205) (lf 14832853205)) (lf 3293449)) (node (node (lf 10182728842672787832836) (lf 864791188308672552) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559197) (lf 801715508247674888) (lf 12953559197) (lf 12953559197)) (node (lf 8255283307) (lf 1044949470544724048) (lf 8255283307) (lf 8255283307)) (lf 3375425)) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (node (lf 15638077577) (lf 8117333085738890510356) (lf 15638077577) (lf 15638077577)) (lf 16577880275) (lf 3260781))) (node (node (node (lf 1409392645) (lf 7084387473004291375120) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 891794096455729172) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135043605) (lf 111063023042616) (lf 64327135043605) (lf 64327135043605)) (lf 1056891)) (node (node (lf 11745239183) (lf 7822347312344609701912) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 1044956066809110620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14765654176) (lf 8560136028093227171896) (lf 14765654176) (lf 14765654176)) (lf 3227925)) (node (node (lf 1677910035) (lf 1135012667535654952) (lf 1677910035) (lf 1677910035)) (node (lf 96718788228421268288241696) (lf 8707809033486695284744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13429788193594314408036) (lf 3260743)) (node (node (lf 121506572230797) (lf 9150512907644345892928) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173398212802) (lf 7748461254658811691028) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 8121147479) (lf 3252619))) (node (node (node (lf 13356032135) (lf 8043744265628499492880) (lf 13356032135) (lf 13356032135)) (node (lf 15771984011) (lf 13154902084) (lf 15771984011) (lf 15771984011)) (node (lf 135804116164807) (lf 111063828348996) (lf 135804116164807) (lf 135804116164807)) (lf 1153058960071049406)) (node (node (lf 10035389081661512728584) (lf 1116978477548240924) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11511308769138242289688) (lf 8117233999950018412552) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7852597349) (lf 7748515319844572790844) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 31337759285257) (lf 105564793733166) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 93467883945996) (lf 1613893) (lf 1613893)) (lf 16175194287) (lf 3195219)) (node (node (lf 221199) (lf 138552693194836) (lf 221199) (lf 221199)) (node (lf 1071971074416623758) (lf 108862791794726) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8121147509) (lf 10200834072))) (node (node (node (lf 1138699) (lf 10200875032) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 882806688410271800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 115462680232016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248952513)) (node (node (lf 1812111379) (lf 113260167282716) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 107761266884616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781927) (lf 8560280145480326545468) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 7748479264659274694668) (lf 15503843527) (lf 15503843527)) (lf 13577380161132323209296) (lf 3244381)) (node (node (lf 4362346525) (lf 9298276019115222040654) (lf 4362346525) (lf 4362346525)) (node (lf 102158438002440724053245970) (lf 114360618450986) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615707) (lf 14362894422)))) (node (node (node (node (lf 155659) (lf 7895909104260166680592) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 882782499154460684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135158341) (lf 103366038880306) (lf 64327135158341) (lf 64327135158341)) (lf 68726792364093)) (node (node (lf 1206973497100812292) (lf 105563317338136) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12685090965) (lf 909835982755938374) (lf 12685090965) (lf 12685090965)) (node (lf 121510733455517) (lf 8560172053591711318066) (lf 121510733455517) (lf 121510733455517)) (lf 3244301)) (node (node (lf 10182981046451145187332) (lf 1080963973643681832) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2072765) (lf 8117414143935113560072) (lf 2072765) (lf 2072765)) (node (lf 16040960235) (lf 1062977063193772136) (lf 16040960235) (lf 16040960235)) (lf 3506497)) (node (node (lf 33537319477261) (lf 9150539925943575281722) (lf 33537319477261) (lf 33537319477261)) (node (lf 127557309087880) (lf 103364025614356) (lf 127557309087880) (lf 127557309087880)) (lf 16309182643) (lf 3375473))) (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (node (lf 10920940896786378440712) (lf 990873288258060308) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121510330671253) (lf 127555697705016) (lf 121510330671253) (lf 121510330671253)) (lf 974959)) (node (node (lf 11745222791) (lf 9150539907251877609496) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 76974940848136) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 882806689819557944) (lf 942181) (lf 942181)) (lf 3375385)) (node (node (lf 10268893331) (lf 14630469672) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231151800) (lf 8707908112678497615880) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1639378441600868452) (lf 3195211)) (node (node (lf 121506572181645) (lf 9150666030031676768320) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 846758101591228436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130803) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 702645107438092312) (lf 13745036271621) (lf 13745036271621)) (node (lf 1941675) (lf 13959422032) (lf 1941675) (lf 1941675)) (node (lf 135254360244374) (lf 127556503011396) (lf 135254360244374) (lf 135254360244374)) (lf 8658067521)) (node (node (lf 114908697059465) (lf 7084369465202851627036) (lf 114908697059465) (lf 114908697059465)) (node (lf 136901614297241) (lf 6567788562548890320904) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564549) (lf 7674737350748855124028) (lf 7852564549) (lf 7852564549)) (lf 3375401)) (node (node (lf 84626873552489231146975240) (lf 117659421818926) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11953940565910645915652) (lf 114358605185036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040911023) (lf 3178841)) (node (node (lf 1319063) (lf 138552827412566) (lf 1319063) (lf 1319063)) (node (lf 184725470322704) (lf 11141021734) (lf 184725470322704) (lf 184725470322704)) (lf 8121032761) (lf 10469269532))) (node (node (node (lf 5033271307) (lf 1116976278524985368) (lf 5033271307) (lf 5033271307)) (node (lf 63225878437907) (lf 945860937456959544) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 13959594064) (lf 138003542139083) (lf 138003542139083)) (lf 3195139)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 115457848393736) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 1044938475428446268) (lf 66528037642343) (lf 66528037642343)) (lf 3326259)) (node (node (lf 3959644179) (lf 9150539923744552026166) (lf 3959644179) (lf 3959644179)) (node (lf 127008023109831) (lf 8707745985290935238668) (lf 127008023109831) (lf 127008023109831)) (lf 132507057856721) (lf 3514795)) (node (node (lf 10805813401) (lf 9127321608) (lf 10805813401) (lf 10805813401)) (node (lf 118211795902611) (lf 11409457194) (lf 118211795902611) (lf 118211795902611)) (lf 8255135803) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 864770297587630096) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 1044912086343999500) (lf 127005338427527) (lf 127005338427527)) (node (lf 7852499029) (lf 115460666966066) (lf 7852499029) (lf 7852499029)) (lf 139105067180253)) (node (node (lf 10537246859) (lf 9298023787849274884120) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 1062958370959122502) (lf 1499191) (lf 1499191)) (node (lf 139103053717661) (lf 8117504239017405317170) (lf 139103053717661) (lf 139103053717661)) (lf 3375377)) (node (node (lf 10537312403) (lf 12482723880) (lf 10537312403) (lf 10537312403)) (node (lf 516151) (lf 8117450172732132589576) (lf 516151) (lf 516151)) (lf 16040943819) (lf 3195205)) (node (node (lf 51131384569869) (lf 113262583201856) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081278475) (lf 114359142055956) (lf 50033081278475) (lf 50033081278475)) (lf 112434676557187077582389332) (lf 3482023))) (node (node (node (lf 9597689991) (lf 113259361976336) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380318601250) (lf 882796792805621798) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 117112082825364) (lf 108864268189756) (lf 117112082825364) (lf 117112082825364)) (lf 2105583)) (node (node (lf 1187857) (lf 9298275989428408090648) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 7305541231908302716936) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 8707809059874974351416) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 12282159251) (lf 954876376337989672) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 81373255860236) (lf 565315) (lf 565315)) (lf 138554573168874) (lf 3342667)) (node (node (lf 8117288054694580748428) (lf 117661569302606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 100949364644900102929432590) (lf 8560172037099036901396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880279) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 85772107743256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989936780) (lf 1564788) (lf 129754989936780) (lf 129754989936780)) (node (lf 8120885273) (lf 114362497499206) (lf 8120885273) (lf 8120885273)) (lf 17249050873)) (node (node (lf 114909770817673) (lf 7822257242551085383708) (lf 114909770817673) (lf 114909770817673)) (node (lf 136902151184537) (lf 7305676339897124077576) (lf 136902151184537) (lf 136902151184537)) (node (lf 6912794663) (lf 891816088097570876) (lf 6912794663) (lf 6912794663)) (lf 3244331)) (node (node (lf 101715094446217) (lf 9150512897748741242926) (lf 101715094446217) (lf 101715094446217)) (node (lf 56630687948871) (lf 129751768203276) (lf 56630687948871) (lf 56630687948871)) (lf 62129856946281) (lf 3293529)) (node (node (lf 1269903) (lf 138554572243056) (lf 1269903) (lf 1269903)) (node (lf 14027448465) (lf 8560136018197622521894) (lf 14027448465) (lf 14027448465)) (lf 140754200477928) (lf 327715))) (node (node (node (lf 10403029131) (lf 95667712540696) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 105015709433912) (lf 12550856883) (lf 12550856883)) (node (lf 1126020317460381850) (lf 14764900444) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293443)) (node (node (lf 12013723795) (lf 9150512887853136592924) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656064114716) (lf 6936777487219280986120) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13282196222757368004648) (lf 8707773037675025088580) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326265)) (node (node (lf 12550643867) (lf 105565599039546) (lf 12550643867) (lf 12550643867)) (node (lf 15637995717) (lf 91269397528596) (lf 15637995717) (lf 15637995717)) (lf 1153054011731837136) (lf 3309923)) (node (node (lf 10805780625) (lf 828737104602660872) (lf 10805780625) (lf 10805780625)) (node (lf 120410953375891) (lf 7748479281151949111338) (lf 120410953375891) (lf 120410953375891)) (lf 16980598971) (lf 1135024766928781398)))) (node (node (node (node (lf 106662426919046) (lf 1116971880478474256) (lf 106662426919046) (lf 106662426919046)) (node (lf 126455515504774) (lf 12819005460) (lf 126455515504774) (lf 126455515504774)) (node (lf 7852433429) (lf 11946328114) (lf 7852433429) (lf 7852433429)) (lf 1153060609606779068)) (node (node (lf 5301739535) (lf 119856968712216) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 990906273606893648) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 8560280139982768406578) (lf 778319) (lf 778319)) (lf 3490065)) (node (node (lf 14295441557) (lf 927847081589604392) (lf 14295441557) (lf 14295441557)) (node (lf 1564855) (lf 891787500795248648) (lf 1564855) (lf 1564855)) (lf 9224444023324234301610) (lf 3342661)) (node (node (lf 85837127663780156267462668) (lf 131954281152576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12175328519691862294538) (lf 129752305074196) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13724936101522781798484) (lf 3195253))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 12819251250) (lf 11745452171) (lf 11745452171)) (node (lf 7986667603) (lf 120958896275516) (lf 7986667603) (lf 7986667603)) (lf 2056383)) (node (node (lf 44531361882121) (lf 10469310492) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023593) (lf 81372987424776) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925315) (lf 8707908139066776682552) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 14429905047) (lf 1135023662652096552) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 7453151215494289850380) (lf 1614019) (lf 1614019)) (lf 7449731119) (lf 3490127)) (node (node (lf 8117414157133615890572) (lf 117661971955796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113813078204559) (lf 97867675353126) (lf 113813078204559) (lf 113813078204559)) (lf 16577650871) (lf 3473791))) (node (node (node (lf 9731907719) (lf 9150287705672744402968) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 945853783786119218) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549304248285167640) (lf 13288505414) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 17249018097)) (node (node (lf 936836693155233928) (lf 7600923335263932383260) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550665754) (lf 765686711228645384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257831) (lf 8707800054874742849596) (lf 15638257831) (lf 15638257831)) (lf 3359023)) (node (node (lf 828750302635278484) (lf 105565330604086) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12027736546106338197510) (lf 8560090967907697573900) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129722695761) (lf 3473755)) (node (node (lf 1564815) (lf 8043744299713359953998) (lf 1564815) (lf 1564815)) (node (lf 50033618231379) (lf 97867943788586) (lf 50033618231379) (lf 50033618231379)) (lf 140754200363192) (lf 12885426211))) (node (node (node (lf 13624270987) (lf 7822239225953552613400) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 909834883244310596) (lf 16308986035) (lf 16308986035)) (node (lf 68725718556701) (lf 7231970451485188653106) (lf 68725718556701) (lf 68725718556701)) (lf 3178761)) (node (node (lf 14161436819) (lf 9298239962830412316700) (lf 14161436819) (lf 14161436819)) (node (lf 16980091067) (lf 7748434226463977652232) (lf 16980091067) (lf 16980091067)) (node (lf 16712081641) (lf 8560280149878373056580) (lf 16712081641) (lf 16712081641)) (lf 3244349)) (node (node (lf 12550627467) (lf 9150449853951027707962) (lf 12550627467) (lf 12550627467)) (node (lf 15637995657) (lf 7305676346494193844244) (lf 15637995657) (lf 15637995657)) (lf 7986913395) (lf 3260777)) (node (node (lf 1319057) (lf 945830694914506760) (lf 1319057) (lf 1319057)) (node (lf 8929188018558074372242) (lf 8707755008982864412714) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846250171) (lf 7084234350616960499728))))) (node (node (node (node (node (lf 155653) (lf 6862891436130552741904) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 12818939916) (lf 1368103) (lf 1368103)) (node (lf 5704933445) (lf 990885384295252010) (lf 5704933445) (lf 5704933445)) (lf 68727329366109)) (node (node (lf 1155085) (lf 7896044216647034552344) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 1062957277017636932) (lf 1548467) (lf 1548467)) (node (lf 16980353243) (lf 8707709977384637136946) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 10182981046451145187346) (lf 12214255656) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16980123837) (lf 8707691939896383438856) (lf 16980123837) (lf 16980123837)) (node (lf 7315742795) (lf 990907374527807570) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 15944730714125) (lf 136351925076026) (lf 15944730714125) (lf 15944730714125)) (node (lf 127557309087940) (lf 8560054943508725055508) (lf 127557309087940) (lf 127557309087940)) (lf 16577880243) (lf 3309933))) (node (node (node (lf 4630618117) (lf 102264245534736) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 909808494965243924) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330785989) (lf 114361557975096) (lf 121510330785989) (lf 121510330785989)) (lf 1056879)) (node (node (lf 13892722831) (lf 8043708241229526974488) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 1062977062656868447) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17181671584) (lf 8707709980683172020280) (lf 17181671584) (lf 17181671584)) (lf 3277077)) (node (node (lf 3691192343) (lf 13825065000) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601568) (lf 945830696323792904) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1639371844329750628) (lf 3293511)) (node (node (lf 88521223348365) (lf 9298086860234290741312) (lf 88521223348365) (lf 88521223348365)) (node (lf 981897982089117834) (lf 8707691946493453205524) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147447) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 9298122862643030704144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422538) (lf 13154115652) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 135254360342726) (lf 114362363281476) (lf 135254360342726) (lf 135254360342726)) (lf 2105473)) (node (node (lf 10035389081661512712200) (lf 1134992876326158364) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12416639129) (lf 8707529810309797806088) (lf 12416639129) (lf 12416639129)) (node (lf 7047258181) (lf 8117450201319434911804) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 1677893641) (lf 9150449847353957941294) (lf 1677893641) (lf 1677893641)) (node (lf 1459221260487139394) (lf 101164465455116) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040943823) (lf 3277139)) (node (node (lf 778267) (lf 119861129461846) (lf 778267) (lf 778267)) (node (lf 1071970524325265550) (lf 111061815083046) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131113) (lf 10201096216))) (node (node (node (lf 1006739467) (lf 927825091356852248) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 891817741928415288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 120960238452816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105537)) (node (node (lf 3422724115) (lf 116558702215196) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 108860778528776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15503777959) (lf 8707854098070271393852) (lf 15503777959) (lf 15503777959)) (lf 3195187)) (node (node (lf 1946378259) (lf 136351656640566) (lf 1946378259) (lf 1946378259)) (node (lf 13893165191) (lf 8117414146134136815628) (lf 13893165191) (lf 13893165191)) (lf 132507192107241) (lf 3277149)) (node (node (lf 2214797329) (lf 9298276037806919712880) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 120957688315946) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615675) (lf 14631329882)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150287701274697891856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 891789698409218060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734814781461) (lf 107764085456946) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658419804)) (node (node (lf 1206980094170578948) (lf 7600923333064909127704) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515669) (lf 945864779774967878) (lf 1515669) (lf 1515669)) (node (lf 16980353237) (lf 8707746006181656166450) (lf 16980353237) (lf 16980353237)) (lf 3260685)) (node (node (lf 86321931657363) (lf 1116992771199516712) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091037) (lf 8707709954294892953608) (lf 16980091037) (lf 16980091037)) (lf 16846266603) (lf 3522881)) (node (node (lf 33537050976269) (lf 9298113878533520130106) (lf 33537050976269) (lf 33537050976269)) (node (lf 127557309071496) (lf 107762072190996) (lf 127557309071496) (lf 127557309071496)) (lf 1126035163082014898) (lf 3408241))) (node (node (node (lf 4764803079) (lf 7896071233846752313360) (lf 4764803079) (lf 4764803079)) (node (lf 1333122668064743432) (lf 1044916484390510612) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 120960574963908) (lf 129754720993336) (lf 120960574963908) (lf 120960574963908)) (lf 115457138689183988937637950)) (node (node (lf 13892706439) (lf 9150548914451132366872) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558569) (lf 6567671468958578475016) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 8707755016679445807160) (lf 942183) (lf 942183)) (lf 3408153)) (node (node (lf 10268893319) (lf 16107044904) (lf 10268893319) (lf 10268893319)) (node (lf 9445602264933595545760) (lf 1044909888126124040) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16175177963) (lf 3244363)) (node (node (lf 121508719730837) (lf 9298239982621621616704) (lf 121508719730837) (lf 121508719730837)) (node (lf 1695823) (lf 7453367392674450538516) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 3219847))) (node (node (node (lf 22541129293829) (lf 6420169582758764707864) (lf 22541129293829) (lf 22541129293829)) (node (lf 1548429) (lf 14094426194) (lf 1548429) (lf 1548429)) (node (lf 1108003719927611542) (lf 129755526299716) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658034801)) (node (node (lf 88520417976457) (lf 100066027552796) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953526425) (lf 747672312719130632) (lf 12953526425) (lf 12953526425)) (node (lf 1892455) (lf 7748524327043827548220) (lf 1892455) (lf 1892455)) (lf 3424553)) (node (node (lf 84122774184073) (lf 131953073193006) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940565910645915652) (lf 115458116829196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040714415) (lf 3211609)) (node (node (lf 1319055) (lf 131956025983066) (lf 1319055) (lf 1319055)) (node (lf 1712335) (lf 8707691956389057855526) (lf 1712335) (lf 1712335)) (lf 113643749955258445950943288) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 1134990677302902808) (lf 2885902347) (lf 2885902347)) (node (lf 11289668611578869858322) (lf 945857083193573432) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1126020867820241098) (lf 127557442535506) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3219847)) (node (node (lf 10403094675) (lf 136349911810076) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 127552476479496) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 7453376426261984362564) (lf 66528037642341) (lf 66528037642341)) (lf 3359031)) (node (node (lf 6107389979) (lf 8855401025763917086774) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 8707754992490189996044) (lf 118211393151111) (lf 118211393151111)) (lf 9445818464107210014928) (lf 3162467)) (node (node (lf 10805813393) (lf 12818907144) (lf 10805813393) (lf 10805813393)) (node (lf 133605361361107) (lf 8560090984400371990570) (lf 133605361361107) (lf 133605361361107)) (lf 16980599027) (lf 963886881576763476)))) (node (node (node (node (lf 1204363) (lf 9664004112) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 1062926485121916940) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241820693) (lf 120958225186866) (lf 6241820693) (lf 6241820693)) (lf 141304224653533)) (node (node (lf 10537279629) (lf 113259898847256) (lf 10537279629) (lf 10537279629)) (node (lf 31339772796967) (lf 945866978798223434) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135028616763703452) (lf 8560235103986494619698) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3408145)) (node (node (lf 14295408787) (lf 1116994970222805032) (lf 14295408787) (lf 14295408787)) (node (lf 516143) (lf 8707745983091911983112) (lf 516143) (lf 516143)) (lf 16040943787) (lf 3227973)) (node (node (lf 85837127537679366701088780) (lf 116561118134336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328519692063694914) (lf 115458653700116) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 13724936103172250681444) (lf 3506545))) (node (node (node (lf 10134560903) (lf 116557896908816) (lf 10134560903) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 12819185706) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120960574849172) (lf 111063291478076) (lf 120960574849172) (lf 120960574849172)) (lf 2105535)) (node (node (lf 9346855575561) (lf 819740897712603164) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136297) (lf 8117197971152999383048) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 945857084602859576) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 14429642899) (lf 1117005965339246632) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 6567707499954620760076) (lf 581699) (lf 581699)) (lf 1957999) (lf 3359055)) (node (node (lf 8117414157133615939732) (lf 119860592590926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 100949364644899552838074382) (lf 882786898610257940) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577880247) (lf 3539325))) (node (node (node (lf 9740061028098951421958) (lf 7600761203478323494936) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1433647) (lf 950367) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 115462009143366) (lf 8120868889) (lf 8120868889)) (lf 17249050865)) (node (node (lf 720655664502898824) (lf 8855274910680699322396) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1116998273120780440) (lf 7748398197666958622728) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16040927463) (lf 7748569363040101335100) (lf 16040927463) (lf 16040927463)) (lf 3260715)) (node (node (lf 101715631349897) (lf 9150539919346505515054) (lf 101715631349897) (lf 101715631349897)) (node (lf 47834057990151) (lf 9396191244) (lf 47834057990151) (lf 47834057990151)) (lf 62129856946257) (lf 3359067)) (node (node (lf 1564827) (lf 138555109113976) (lf 1564827) (lf 1564827)) (node (lf 1974481) (lf 8707745999584586399782) (lf 1974481) (lf 1974481)) (lf 140754200477880) (lf 548904))) (node (node (node (lf 11476770955) (lf 7895990173451506008088) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 882808887433527356) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 129757942218856) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 14161207443) (lf 9150539909450900865052) (lf 14161207443) (lf 14161207443)) (node (lf 1423205656265465884) (lf 7231925392399170682888) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 136905372803303) (lf 8707800059272789360708) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 14698127515) (lf 7600923351756606799930) (lf 14698127515) (lf 14698127515)) (node (lf 13356277897) (lf 93468420816916) (lf 13356277897) (lf 13356277897)) (lf 1153054011731804368) (lf 3342691)) (node (node (lf 12953329817) (lf 882780300131205128) (lf 12953329817) (lf 12953329817)) (node (lf 133605092909203) (lf 8117414162626811232298) (lf 133605092909203) (lf 133605092909203)) (lf 16846315739) (lf 5756068777307456864272)))) (node (node (node (node (lf 872488965) (lf 95667175669776) (lf 872488965) (lf 872488965)) (node (lf 126456052375686) (lf 860288693830090772) (lf 126456052375686) (lf 126456052375686)) (node (lf 64327672045637) (lf 103366441533496) (lf 64327672045637) (lf 64327672045637)) (lf 9445872513899808129212)) (node (node (lf 5301985295) (lf 131951596797976) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 1062963868517261392) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248788689) (lf 8707854092572713254962) (lf 17248788689) (lf 17248788689)) (lf 3522833)) (node (node (lf 14295474325) (lf 954868679756480552) (lf 14295474325) (lf 14295474325)) (node (lf 1564847) (lf 7748542312855034740744) (lf 1564847) (lf 1564847)) (lf 1941613) (lf 3162439)) (node (node (lf 85837127663781805736230924) (lf 136352327729216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233317385788735498) (lf 9933062164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13724936103172250566740) (lf 3228021))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 12819300408) (lf 15772016811) (lf 15772016811)) (node (lf 5839151127) (lf 127555966140476) (lf 5839151127) (lf 5839151127)) (lf 2023663)) (node (node (lf 10035172900632860393480) (lf 927827290380107804) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023577) (lf 6936642379230459625480) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 1062950674914705464) (lf 1990851) (lf 1990851)) (lf 3408159)) (node (node (lf 1253401) (lf 1117024657037197352) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 8559955859918876213260) (lf 1630403) (lf 1630403)) (lf 16175194347) (lf 3539279)) (node (node (lf 270363) (lf 119860995244116) (lf 270363) (lf 270363)) (node (lf 1071971074416656582) (lf 101166210285606) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9150697582724241866934) (lf 3506559))) (node (node (node (lf 10268778631) (lf 9297861658262689251352) (lf 10268778631) (lf 10268778631)) (node (lf 131403384938639) (lf 945853784658690098) (lf 131403384938639) (lf 131403384938639)) (node (lf 189124053729304) (lf 115462277578826) (lf 189124053729304) (lf 189124053729304)) (lf 2105593)) (node (node (lf 936836693155217544) (lf 7822284264148849655836) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 94905178124558541550600218) (lf 97865662087176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 936852084371357756) (lf 16040911047) (lf 16040911047)) (lf 3440943)) (node (node (lf 828746454143238280) (lf 7822284278442500816950) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736550504384708614) (lf 7231970430594467725324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 70926084186193) (lf 3490139)) (node (node (lf 855771900466610318) (lf 9298122896727891165262) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 63228026216531) (lf 101166478721066) (lf 63228026216531) (lf 63228026216531)) (lf 2056315) (lf 13087801408))) (node (node (node (lf 11476885643) (lf 9150404799263056248856) (lf 11476885643) (lf 11476885643)) (node (lf 16308920467) (lf 936856481008582724) (lf 16308920467) (lf 16308920467)) (node (lf 1567320846287716436) (lf 7674692309255023198258) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 9298275991627431346204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 8117369107938839773192) (lf 12685107357) (lf 12685107357)) (node (lf 136355549880550) (lf 990899677946413124) (lf 136355549880550) (lf 136355549880550)) (lf 3277117)) (node (node (lf 14698111115) (lf 9298023806540972556346) (lf 14698111115) (lf 14698111115)) (node (lf 15638077637) (lf 7453250299084138692628) (lf 15638077637) (lf 15638077637)) (lf 7852679251) (lf 3178861)) (node (node (lf 1581217) (lf 990866691188293640) (lf 1581217) (lf 1581217)) (node (lf 8929206032956583854226) (lf 891806192492920874) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846119099) (lf 83572547584016))))) (node (node (node (node (node (lf 286725) (lf 7084252365015470014480) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 846753702135431180) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852433491) (lf 1044928579823796266) (lf 7852433491) (lf 7852433491)) (lf 68727329366077)) (node (node (lf 15944059559947) (lf 8855274908481676066840) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466517) (lf 1062957271447494724) (lf 1466517) (lf 1466517)) (node (lf 14832853149) (lf 7674728338052042227762) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 10182981044251920580612) (lf 927841584031383592) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980123837) (lf 7231970428395444469768) (lf 16980123837) (lf 16980123837)) (node (lf 7315742763) (lf 8707908158857985982556) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 33537051025429) (lf 138550948364346) (lf 33537051025429) (lf 33537051025429)) (node (lf 114362498449544) (lf 97866467393556) (lf 114362498449544) (lf 114362498449544)) (lf 16846315731) (lf 3342701))) (node (node (node (lf 4630683653) (lf 7896044212248988041232) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 936830092729516052) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510330785941) (lf 115461069619256) (lf 121510330785941) (lf 121510330785941)) (lf 1007735)) (node (node (lf 11745222795) (lf 9150512885654113337368) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 129755190820972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17181573280) (lf 846777892800528440) (lf 17181573280) (lf 17181573280)) (lf 3293461)) (node (node (lf 5838675991) (lf 14227767336) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568800) (lf 8707854069482969071624) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1639378441600868458) (lf 3342663)) (node (node (lf 121506840682645) (lf 9150539929242110165056) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053955576127045770) (lf 828743703081713684) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7986896983) (lf 3449251))) (node (node (node (lf 1122313) (lf 9150566924451595370512) (lf 1122313) (lf 1122313)) (node (lf 1548459) (lf 13289119814) (lf 1548459) (lf 1548459)) (node (lf 118211594469526) (lf 115461874925636) (lf 118211594469526) (lf 118211594469526)) (lf 8658067577)) (node (node (lf 79724190736521) (lf 95667980976156) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 666607519426314248) (lf 16711622839) (lf 16711622839)) (node (lf 7852630117) (lf 8560172059089269456956) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 3825410069) (lf 113261375242286) (lf 3825410069) (lf 3825410069)) (node (lf 1459212463387459588) (lf 103363488743436) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16040943791) (lf 3293523)) (node (node (lf 86441664369572614215221262) (lf 131955757547606) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1712209) (lf 114360350015526) (lf 1712209) (lf 1712209)) (lf 66528306077753) (lf 13087473688))) (node (node (node (lf 1812045835) (lf 954846689523728408) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 891813887665029176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439179) (lf 127557308317776) (lf 121510733439179) (lf 121510733439179)) (lf 3162371)) (node (node (lf 5570207763) (lf 117658213859356) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 111059801817096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266164902) (lf 990895279899902012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227955)) (node (node (lf 3959660571) (lf 138550679928886) (lf 3959660571) (lf 3959660571)) (node (lf 15503909063) (lf 8560136003903971360780) (lf 15503909063) (lf 15503909063)) (lf 132507192074449) (lf 3293533)) (node (node (lf 4362346521) (lf 630578720997998600) (lf 4362346521) (lf 4362346521)) (node (lf 120410953392339) (lf 127554758180906) (lf 120410953392339) (lf 120410953392339)) (lf 8255332443) (lf 16107724912)))) (node (node (node (node (lf 1138823) (lf 9297861653864642740240) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 945832893937762316) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135158293) (lf 111062620389426) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658288700)) (node (node (lf 1206980094371930116) (lf 8855301930079440338968) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1548437) (lf 990900776048754758) (lf 1548437) (lf 1548437)) (node (lf 14832803997) (lf 7748524321546269409330) (lf 14832803997) (lf 14832803997)) (lf 3293453)) (node (node (lf 10268876947) (lf 1135007169977434152) (lf 10268876947) (lf 10268876947)) (node (lf 532543) (lf 7453367386077380771848) (lf 532543) (lf 532543)) (lf 15906726091) (lf 3547567)) (node (node (lf 51129237020685) (lf 9298239979323086733370) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 108861583835156) (lf 1663051) (lf 1663051)) (lf 68727597867109) (lf 3441009))) (node (node (node (lf 4764852231) (lf 9150449830861283524624) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 1062930883168428052) (lf 1400875) (lf 1400875)) (node (lf 990909030104334484) (lf 12348981304) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105595)) (node (node (lf 13892968591) (lf 9150666008041444212760) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558553) (lf 6936606350433440595976) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 8560226100085774745656) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 12282175639) (lf 16643981352) (lf 12282175639) (lf 12282175639)) (node (lf 1153027620231151776) (lf 1062924286635638792) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16980484331) (lf 3260747)) (node (node (lf 121508719730829) (lf 9298276011418640646208) (lf 121508719730829) (lf 121508719730829)) (node (lf 44535523139655) (lf 7748515297854340235284) (lf 44535523139655) (lf 44535523139655)) (lf 16712130775) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 6862891440528599253016) (lf 22541666230281) (lf 22541666230281)) (node (lf 1941693) (lf 15570821224) (lf 1941693) (lf 1941693)) (node (lf 8120885333) (lf 13154287684) (lf 8120885333) (lf 8120885333)) (lf 8658034753)) (node (node (lf 114908697043081) (lf 9150404801462079504412) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711688377) (lf 93467615510536) (lf 16711688377) (lf 16711688377)) (node (lf 7047274567) (lf 8117459208518689669180) (lf 7047274567) (lf 7047274567)) (lf 3457321)) (node (node (lf 101715094462601) (lf 136351119769646) (lf 101715094462601) (lf 101715094462601)) (node (lf 14228693186) (lf 120955675049996) (lf 14228693186) (lf 14228693186)) (lf 8855513644349823500462) (lf 3227993)) (node (node (lf 1564833) (lf 136354072559706) (lf 1564833) (lf 1564833)) (node (lf 16174948559) (lf 7231970444888118886438) (lf 16174948559) (lf 16174948559)) (lf 136905775456441) (lf 13087506460))) (node (node (node (lf 5033517067) (lf 6862972505321892069400) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 1044940129259290680) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1126020867820241050) (lf 14093811794) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3260675)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 129751499767816) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 8707755023276515573828) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 10537361555) (lf 9150666024534118629430) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 8707809035685718540300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1153054011731837160) (lf 3195235)) (node (node (lf 12953329821) (lf 9127583752) (lf 12953329821) (lf 12953329821)) (node (lf 120410819158163) (lf 7231970447087142141994) (lf 120410819158163) (lf 120410819158163)) (lf 16980599019) (lf 981902379597906006)))) (node (node (node (node (lf 1597579) (lf 954842291477217296) (lf 1597579) (lf 1597579)) (node (lf 100067236438150) (lf 105012756643852) (lf 100067236438150) (lf 100067236438150)) (node (lf 7852433477) (lf 127555295051826) (lf 7852433477) (lf 7852433477)) (lf 1153060609606910172)) (node (node (lf 85771571798154) (lf 116558433779736) (lf 85771571798154) (lf 85771571798154)) (node (lf 65424767508531) (lf 1044946171204460618) (lf 65424767508531) (lf 65424767508531)) (node (lf 778331) (lf 8707809056576439468082) (lf 778331) (lf 778331)) (lf 3440913)) (node (node (lf 10537345173) (lf 1135009369000722472) (lf 10537345173) (lf 10537345173)) (node (lf 1581247) (lf 882780301540491272) (lf 1581247) (lf 1581247)) (lf 16846250187) (lf 3260741)) (node (node (lf 85837127663781805736280084) (lf 117660629778496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175256455500754599946) (lf 120956211920916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13724936103172250681428) (lf 3539313))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 860288695306485802) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 114361826410556) (lf 1761367) (lf 1761367)) (lf 2056439)) (node (node (lf 44531361898509) (lf 837755296490520604) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279136281) (lf 8707493781512778776584) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 8707854095871248138296) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 12282159239) (lf 1080980466318344232) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 7231790286609372577804) (lf 614467) (lf 614467)) (lf 7584211023) (lf 3408207)) (node (node (lf 8117414157133615939724) (lf 136353267253326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912858300615) (lf 8117513229723985657876) (lf 114912858300615) (lf 114912858300615)) (lf 16577781975) (lf 3359103))) (node (node (node (lf 9740061028098951421956) (lf 7822122132363240767512) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142328850567594852366) (lf 860288695843356722) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 189124053745748) (lf 127556637229126) (lf 189124053745748) (lf 189124053745748)) (lf 2105597)) (node (node (lf 936828446616682632) (lf 9150422815860589019164) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1531963) (lf 8117333079141820743688) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 8117504244514963456060) (lf 16577798375) (lf 16577798375)) (lf 3309867)) (node (node (lf 6789122479188201341064) (lf 102266795671606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12027736550504854511682) (lf 7748434228663000907788) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 62129856913489) (lf 3391835)) (node (node (lf 1237135) (lf 8043735292514105196622) (lf 1237135) (lf 1237135)) (node (lf 1712273) (lf 7674737338654227218470) (lf 1712273) (lf 1712273)) (lf 136905708339384) (lf 13087653934))) (node (node (node (lf 13624254603) (lf 7084369463003828371480) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 936852082962071612) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 15570206824) (lf 51133398294557) (lf 51133398294557)) (lf 3326211)) (node (node (lf 12013756563) (lf 9298113862040845713436) (lf 12013756563) (lf 12013756563)) (node (lf 1548475) (lf 7305712368694143107080) (lf 1548475) (lf 1548475)) (node (lf 16175145191) (lf 8117513256112264724548) (lf 16175145191) (lf 16175145191)) (lf 3506491)) (node (node (lf 12550627475) (lf 7822284280641524072506) (lf 12550627475) (lf 12550627475)) (node (lf 15638077639) (lf 6567806583544469602324) (lf 15638077639) (lf 15638077639)) (lf 1153054011597586640) (lf 3178857)) (node (node (lf 1319065) (lf 891787499385962504) (lf 1319065) (lf 1319065)) (node (lf 8929206034056162730178) (lf 8560136020396645777450) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846315707) (lf 684626310882066448)))) (node (node (node (node (lf 1409359877) (lf 7084369458605781860368) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 828743701672427540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132995510293) (lf 107764488110136) (lf 51132995510293) (lf 51132995510293)) (lf 1139548160517701820)) (node (node (lf 9731956875) (lf 136349643374616) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 1044950569250971730) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832771233) (lf 8707908135768241799218) (lf 14832771233) (lf 14832771233)) (lf 3178773)) (node (node (lf 954848893111279762) (lf 1080969471201902632) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1581121) (lf 909801899304763400) (lf 1581121) (lf 1581121)) (lf 68727060930667) (lf 3211591)) (node (node (lf 86322065875085) (lf 138551351017536) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 7231925398996240449556) (lf 129207314800843) (lf 129207314800843)) (lf 2023543) (lf 3277173))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 12616982588) (lf 12550758539) (lf 12550758539)) (node (lf 5839052823) (lf 129754989428796) (lf 5839052823) (lf 5839052823)) (lf 2023615)) (node (node (lf 10035389073414974177288) (lf 963856087935942684) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279021593) (lf 7231790284410349322248) (lf 66524279021593) (lf 66524279021593)) (node (lf 133056612319426) (lf 7305793462074738245692) (lf 133056612319426) (lf 133056612319426)) (lf 3440927)) (node (node (lf 13745439023113) (lf 102266258800686) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 666609718449569804) (lf 1663171) (lf 1663171)) (lf 16175194343) (lf 3244369)) (node (node (lf 270351) (lf 131955623329876) (lf 270351) (lf 270351)) (node (lf 936862535504150670) (lf 103365233573926) (lf 936862535504150670) (lf 936862535504150670)) (lf 2039929) (lf 3539327))) (node (node (node (lf 10268844169) (lf 819738698689347608) (lf 10268844169) (lf 10268844169)) (node (lf 855780147877691534) (lf 860290895269298232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 127556905664586) (lf 1794139) (lf 1794139)) (lf 17249018049)) (node (node (lf 1204243) (lf 8855301932278463594524) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 101164197019656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911015) (lf 8560235109484052758588) (lf 16040911015) (lf 16040911015)) (lf 3457327)) (node (node (lf 828750302635278472) (lf 9150449851752004452406) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 98531217821735768159698950) (lf 7305757406889440149516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13577380161132323242088) (lf 3539291)) (node (node (lf 2214830105) (lf 9150566958536455831630) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 103365502009386) (lf 50033618214931) (lf 50033618214931)) (lf 8389615731) (lf 13826023502))) (node (node (node (lf 13624369291) (lf 9297978751853001097240) (lf 13624369291) (lf 13624369291)) (node (lf 133602945163411) (lf 945863680263340100) (lf 133602945163411) (lf 133602945163411)) (node (lf 12839492372788973043740) (lf 7748479285549995622450) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3227913)) (node (node (lf 1220629) (lf 11677319208) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 8560090965708674318344) (lf 16980091067) (lf 16980091067)) (node (lf 1925227) (lf 8707908145663846449220) (lf 1925227) (lf 1925227)) (lf 3309885)) (node (node (lf 14698373275) (lf 113262180548666) (lf 14698373275) (lf 14698373275)) (node (lf 14027366537) (lf 7674611227969055965204) (lf 14027366537) (lf 14027366537)) (lf 7852679219) (lf 3195245)) (node (node (lf 319523) (lf 1044909887320743944) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 8707809052178392956970) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 8043465042451602014224))))))
set_option maxRecDepth 524288 in
private def p23577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ea6a6c3331a9935c60f88d709aeb0c446ba4d6b866a35aa69ec31d1a79349e18c8d2684c30c741304267863a099a1a7c33f069d38de19d834e87570cfc1d543a5867e0e921d1c33f07450a8e18d82a2854f0c6c15342a986360aa21fbc34107ed0b9e18c82e685c30c6417042df86320b7a1ffc34107fd0fe61a083f885430c6c15042a586360a921b7c33d06dd0e9e19f83a687530cfc1d443fd86820ff2195c31706550ca618b83289c1f0cf47074d518636354271ac5430ae938ce072826f1b4a04223d3c0db0076086a357c7a70d5d098e10b821d09be098a718cd19043a136c1c44e2f84be02ac05180608d7b1af40e34e2d804e0d2a715c1091c5336dc1a546cd8f4e1b32377c7a70ddd389e69d826e9c4b30b43038c2e9c47150c2b74e218b32387e1a58e1d8e321e8270dc0e510f91b2e6c486ca9c3307bc1974e178d4e1e8270ac03b1c1a086a709c1f702bd384601b804307110976321825d03b9383e02184e506dd383605580a700350d2e199834a9c1712342524b4f972e30ec0c68b4e9a2705ec6894b0b880e106c20b8bae87f70d041fd4ac38262381255ac1e305d6240e0b381968d731c3c35c43db82da17ac1ed846290ef17cc170453f8a7e14f425f4861863604bc15047a58f4e1e9242fc87712062184158885e92070af415b890290ef0afc15a82bb10ed2abe5578ab50322064c5544ab59586063455a4abd89b613f2557cabd155e063c585487d8666009c0838db706950fee2c583fa90d721f44354e0982e2024c0d84e078caa14c430c4e058b6e0d9c2254e039a3237a4700c5b7089537fe6278b9d081a31ba6fec1f702b50fee07d83fa908324e4455804f108137ee17588889bf30cfc28c84be9bef12dc009821c9beb07dc32b84a485c70c641714df3806e0182448c1f709491b6638086d890fb21f415c82af121921f649082b312bd21ae43e886b055a22426f8c0f107f937be00980609bdb047c6f5c01100c137a601b821c9bcf138c26f8642931708e4170426f840609ba47ac8f513160bac4d34de5868203c41fd4985933a23b417589849bc70d041fd4de18a5e12fa341c7690d0534ce26d82188db734cc36d4ddf81320962172c31905c9377618c85f305c9376e0f6809501b1099618e82649bb30c5c0f783289baf13142794dd584c2151e2a58547097d116e21c845a868f0ccc1a34dd3840201a411b4dd187aa198425343318cca0cc26e7c4c50695373669786869b972b7c05d8b449b932e240a28ade9b8f18dc31785d89b8b04c42244dc3804a0d326e0c1c903a205626dfc20100de08da1a6c4c906991c663b487189b7b07240e8815e8d4f1da43534dbb857e16626dcc333031e35346b78db78e361aa638086a89a33139468c432d862e19940fe832c9b6b19946d9c1fd065d36c629c83150132095a6d7c64b0645188604a80930c4200ec00d4dad866613241a44dab969209346184da9898e181c2944da78afe106c072810704de369606e869e9b4717bc329864282c319940b04da18b9e17443214d9f828a106c0834d9d80de08d2371c23b047a0ea206ec7ab0dc5035e06e81cd01ad05860fe84a682bb05740e581609b3703ec1ff4d9980420d240288d978cfa1c4a6cac0210691364e19e803d015e0dba6c8c29b1a31363e00d8d1f04fe0a926c6c0770749362e3818d898f721b6a35ac7b30d69361e098815e9b0b158c6c1cd330e6917be2f785ed097d360618b83309aff070c0604d7d82d2119269cc0af1a7135ee03b83a89af317d41f6846e9aef0c3430f4d758bd605b416d4d73863217ec29e86429ae3123c25241bb89f2174a0dcc1b9039206ea6afc4b11abe14a26b7c42301ca04226b6c2b90566256a6b5c4d300620d726b4c1f302bd19f63d6867c9acf150c2b945db87ae129a2ebc5db0c62175a6b2c6050a51358e00e80bb0115358633487109abf1df43d5876c9abb1814210859a9ab7141c29246a583d6056a338c7170ce21a940844d59869214a46abc7150f031e8c3c04d558c0e166a6a9c6710f3e166a6a8c5bb02760a92394c7290f561c426a7c151029a07726a6c4cb004e108c1a64d4b8ad215943214d49881e039c0844d478b7604ec2244d458f121a926a1c18f011d35062a085729a7b150c1324577867e34f2295c29d0a4f00fc10e44a98a5612a429345718ae218cc2bb4d3f8a0a14a269ec51901020e9a693c5fb05c1001e00380051a4d03ae07680eb03b934ee37187ab0f3134e62a683c09a6f0c741314d0f8a9a0f12310c19f034a024c0ee80eb1a1d187e30f862f0c41343e04b801b033e06946874d278afe09ba392c7690e491b4669386d09a6b18b42b187b71a671ee43c5471d8f561ca2334c6690e3934c638e87ab0eed34be3d586d08de71c7c39546798cf21bca3a2c6710e8934b6267835a8ef313cc336c66d0ef11c7e336871e9a5719d436b4d298e52349e3d5877c9a4b19242b14731968e093c5a9425f863a097a33ac6750e611b1e3d586c69a471b9c369c7a30da5348626884f28d331e4c34c4139826a04e400d4d1f826e04cc00d4d1d825a04ac00d432f862e0cba68dc09901853466021821c8f5f1bd43dc87ae864b0c3c1924d17839607440db4d158c6a06860d081a703b9344e31a862f047e0b92688cc3f0ab630f2687c03f03b92ede2028411176d34361998419068d) (q (ReplayFast.packedGroup 6 0x17943084ee3803638347714f378c62112a79ac633094d3cce25381cd07813b9e2748ee707113aae04e8eaa9e6304c40ac4f2f8c6218f42b74f2d83ea0ca2795c6530ba93ca632e85d49e4f027c050801a9e4b123c791c65d1c81395e72b83269e43059c2f282da9e3f0bfc6ee4f1d8b5204a414c4f1383f23c4a78dcd1f003609d41524f198272112a78bc2b7024a3c562d282989e270c041944f119e2232ec2e48d0a9e2317142e58cbc9c7f13bc71f4f0f82761132786c0f901ea0772785c3e708893c260b982f903613c1e0f8848f09453c1618c817303b93b1605685411d893c0e08c81589e03153405783c29dff38742c94e7b8bd639ea77ec1e91b6219446c48703064d35fe0f0869b0d6e35fa77dc0ab041e0992088c11100353ad675a80c09df30f9c2244ef780560832777c54d1ddd3bd633284a48def1bdc0cb4ef38276112a778c09b0132254a777c0af04c93bb60b981b49dd704a42d48d989dd305e40ee4ee7808e030a71ece3d01853b96317863308e2074c1e046f78d6e1bda771c23b1a6d3b860988d6e9dbf05a42314edd8cda1dba33ac3b30762133c33a839a9db71a9c36b4ed98e3e1a2276bc16b05b538860578e209dab022c769c6910e353b4611b802b0ce719cc36b4ecf8cda1c4a766c5fb04820b92754c3191d513b2e6d780609d93074c06d45db83f6195c2ed4ec783f6374221ec70102d2178c0e3843d08c5121e35a819882eb05d424381b69d8b0d941e14ec385920cb2760c04f01853afe19281991d7b1adc3854ebb871e34e275cc1cd094d3a0631c8e809ca7195c7294e9d82ce3a720b8c16f02e2006a75bc13108953a761778e9c9d6b1a6436047378eae1cda759c1eb023237040d84eb186a20eca757c6910f0d3ab62d986429d5714ec1d84ea98bee0b8c2c2c5850c850cbe331832e9d3f14ec12b46c382e63a7a33ac6750d853a9e012808c9d4b17ec172461d8be2121430e4ea385e2192c1924ea18132030274fc2391d0218e41724e9d8bca0b7274dc3251d33184474bc79f0e093a56086801a9d2712142524e919a3e0a9a747c5fd08e53a36048801a9d1707cc06a4e89825e0a92727c5371c9d3a1e04c8e85864a395c0604e838142036a73fc5391cfd3a0611c8d369cff396c3cb85608f6b1ae43da4e7d82da17ac16e4e7b82da119273cc1cd03ae056273bc12f054d39d61b184be9ce700dc10d4d7f9afe0662738c4db043539be0f884a69cdb14dc1d84e6b82d211e4734c5e308c9399e0bf85fd08e139961b083be9cc705a4730c101032d397e1b083c31cbb18f42254e5b83c6396632883249caf1a6c3854e55814634da729c4911c813946097815a9c9f026c1d84e4d8f22158a3cbc70d0f2d392e0fd84a49c931ad43564e47882e307a722c3d71c8707ec2534e4183e2129271fc5370ac538f639a86929c77150c69b4e218a9a34da6ffc53b04b12c2e5858dfe9bbf2b8c20b8af08d3b030c34e85629bab1d1438b4dcf8bc6118a6dcc1d702bd0cc618b833083df07bc6c04daf806600d40ee4da78ce61b0a6cfc4d909f936760fa8d809b33071c3b9469d8d3a1e5a6cac00f00c1363e2658e209afb15042b64d6f86c2112a6b2c09b0185357630784c70c21097618e825c9ab30c6c6c74d4386663562696c31d1ba9346e1018da69a1b0ccc6cc498b803e367a435c0231a85217e2638d5c8f7f131c6b243db892e0f6a3dec0211b9d1eee18a8dde8f730c744c547b790be21aa3d9c30f1b5d0d36199834c8f630ccc6ca47ad804e36e23d5c5091b391e8e33185728dc70cfc3714793892e35f23b5c3351a591da60138d6e837716b40dd426d840609b2193c30f064d095e18a8256846708041194237840208da11ac20104690e7619b839c8ebb07a468d4357866a0d5a1aec33506b90a661898298841b07fc106420b83fe082a12cc31504b10e6619b839884e3080c1384323861e0c8a190c30f06410d2619983488e1f009c686434586660d121f1c33907c50d6619a835886b70cd41ad435f866a0d7a1f0c33907c1119624b84648763126c1d84461892e118235fc70f0d7d1c36387870c8d3b1c3c34e41c78ed6071a35bc76b0d6d1cee3b5873a8e031dac3ae469b8ed61a6a006c70100191a4638086908d0b1c0434246eb8e021baa339c7690ce51d9e3b487668ea71da43a9468f8ed21a3a3a3c7690e8d1e463c987908e731e4c39c46df8f261b7a367c7930d9d1e7e3d987b08eaf1ecc3ab47718f721dc233bc7b90ced1d563dc87548e6b1ee439a46f58f721bd2376c7b90dd91e263c4879e8ecb1e243b247518f121d4237ec7890df91d8e3d187628e7f1e8c39f472d8f461cb237dc7a30df51a2e3d1868a8e9b1eb43a6476d8f561db2333c7ab0ccd1d063d587408c5b1eec31647758f7e18b23b9c7bd0c591dc63db862c89631dc4258476f8ede12c23b6c76d09611b163ba84b08d871dcc25841c78d86071a360c6c1038d1afe36281c68d771afc0e346778d76071a006c677001919ce339800c8cdf19bc006466b8cd60032333c667001938e62158e3685b70c4416d42dd86220b72231c49708c50ed624d83b48767126c1d94397866e0e5a1cdc33707350e5619b839487cb0ce41f24bb788322eda43bc31910ed0cc60fe83309be30d046f84d9189ca36426dfc5091b7d363619f8d8c9b37162c6cd4d7b867e) (ReplayFast.packedGroup 6 0x5400880b0a08707f46e84d9d82760aa2364c2cd1b39082e364820aa0830724237503f891a10d2335c67d0cd540f63778298a0770f4c7214cb98c16181c65c50398c021dc281bc4d306bd40d620b834ca06704ec153420b89a6082a79ac1cb094d1ece0f182f10f6506f63ab8704833b0f5c0fd8f348337066c0de819c9b27383c6c9825ea0630afc447490b90d2247c157890a85cf05fc173502f8086086a816c6330c7a1762815c379089540a62d281251b311c9601b803505511b2636487251ad5409e3778f1ca04b07dc2535023879a129a2f3c5e7073540860eb80d4a03f3c341ff501d8c6618f42e9501b82e60b8a80cc0270846405e2bf8d8ea02b037413850138afe039413850118212002c046500f81ca3f72806c16f01f93f5619c8fd49a93103c6a44d59897a35626a1c4c91a850da62d983689baf130c6eb4593898e164a805c02506913e262638f88811f007404746db8a721b6a73fc6511cfd3a1e0f48e86a013105c7fc4fed89aa3fb2716c4c51c593e5e0118f96a00f00941a55005899234fa7c6c4c11f191b0e17e86c29d4307a47504fad8a823eb22c4c5b30b113c861778f209d47078c751417583e205d2801c1f71b0d400632b8e0a9b870ccc6e147bd86661ef23d5c2010f553b161e78ec49fff07240e980d897af133c2688bd69ffb01a47fdc50704693fe6265834a9fef119c1d44369897a04e400d836908953bce2dd8ef29feb08e47d84ff380ea01c469b40d1802a03440d480969fe307c42514f0383d63c0a7f7c63d0c72163429f4fed8a1612fa01ec03d03b93fae16382189fd30cf427285ee8f931f2425f4fe783c607a40f387f49fcb151425f4fe381360f2429b83b29deb07f477a4fe18ca6174a6c0c65f1b013f7e168815a9fbb15fc1374fdb8e820f8a7ecc4391e953f5e1a884e90711389e072857f1c4e3dc27afc0e71ebd3d567aa8714910b080426088849fab03a42c086c48d731ae43ba45938c0a164a532c71b0d2229927e9c0e904e10d6e1d7835a9fa30d2c769ced3011919c633887129f9f3b4c1a44fcd887227227e5ce0f071119c633684f0868f19c41a3435b8062134c1ad4d498afa3efc6a44fc98e520d326a9cd530e2d3f1e265887c9f8b041c6a28717068d3f0e25c83fe8757020428c83aa9f83041c7dfce170b353a7e04e8e9e9f7b11643a687129f77194429b81e907923ee61938e4d9c9a1c227dbce970c1d3ed607883f89b370d046cd4fb38a1e0e8a7d8c5fd02fe0b927d7c2f105de2202003c4cb0f321e8406e8719000e0d2a74dc64b0bc63a6a6c0c1f505a636027d6c3cf07853eae32d85d89f5303942bf81071b4b36941384fa78b96088c2794f5d89863d72105c03104153e966a2868c9f471d0434f4fa18e8e1ba27cfc65b1f3b174c7cdc63d0ad93e662e284569f2f06346a44f958a1e0e9a7c9c4b304353e4628c83a8811f02ec0474f8f80d6022a7c6c5050ab614921ccc06b0a0a0e627c5c4cf005a0d6a7c3cf870dd13e267bc818d0f421a9c6a44f878d4e262a7c2c4cf09e53c3e2dd8f0e9f070dbc01c838c9ec308fc0bd82de9d7f3a8c33b8702954f078c75f4a8981d216041f24a85801609c23d4c70d0f511b1613886eb0d8929ae06e86f894c3193c1934a5f876e01dc23383a4943b23344ad82eb12ad285e333869e9413285c1438a091eb60a141418a53150a298450e8a6b14be009c2118e1f1ef12a165298285142e0a1c5048f5b1486286c5268a4101ce108c0138f791ec21e8250bca5104a22812504ca170996131c50482511509285e54484c9142e09445534f5f88123d7a7c0c015012d3dee283852905de36fa7bcc40f1aab15f46aa4dd78b8e1662518c5cb09e51bce37983988daf1b5c3478f50801b28c418d831d1a6600326cbcd97069500360068dd714613dde6a987229baf3d0c10f83888d0b089c010871b0e261a143368053056e375a7a4c4b30a653cfe25c85328db73cfc36d87ba9dbb0ab44b54e1b8f1216621fbc46707ed29ce2118e1a94df00b40294a6580d2022a52bc319063a28de28c8081048927c676e84f2910b141c3b6400d9462087c0ec83190c6a0c6c31f831d062e38dc7a18f7906fa112c7bd821704323dcc014800f002212cc25a84cd0bb2091414087b7146e295c5328a6f13e222145358f770b020032442c429143a29cc43ac0e51ee208c670b898a801b0cd4200835d0e4e1c8c3a2800d143a10a47a48a6a801b080418c831d003e03940a2800d110a08c443a4f7189863dc27bfc35d095a0f8a7bec7450e453dee0ec81cf023605627bcc21f06360c74699838a9eef299421c8a6a9ee718d418d863f062e3dca7bacd45020d3dce2e982d49ee315fc7ae421f86360c742728043043d3dbe27d85d29edb100471b4f6b801e025a7b4cebd032d3d9e1db857686af133c1ab4f6588ce35ea7b1c06f0a120e6a7b0c6a71ebf051c0834f5d8b8a106c2cc4f5b86320c6c7acc0fb0b160a027abc50f0a653d563c085229b7715fc0728f5504de1ba406e86a70f3236ec0834f5585660ad47a9c1071c2e16627a8c06901193d3e16c8dd38a0e374a7a6c4cf005a0d727a5c5811e9303a41f14f478c6a18fc2ea4f458afe16627a1c31b063a3d0601b82169e7f14e42b04f3d862217943b84e858ca207a47424f3b8e1a1dd22c4c3f5089916162c485849e73))) (q (ReplayFast.packedGroup 6 0x4408f5147954242ec5174f9989323e621cbc49b092e0e5a8a2c7170ea244ea8a1c4271be111f624b847c9bab102c1a58dd507c3125c24c857d07c1450603b801a88fb181423e513f8e821d2a89ec7510e450e5624d84970a0a0e5289dc14508b10d5e24d849906ad44e63a88458872f01ac1cb51378e3a1d8289ac4291c6d03c6078801a9def19842504dc58b5e37120b5c02d06b101b6697806d046e05ac3334d698b0209ba32cc6590655016602c8d68873714141cd468589a200ac38886850d8e3bda370c65d1121027604e86e0a2670c6c2d88642a2630814132512f8a5a12fa7c8c0811f2144b60fb84a2a25718cc1e1458781560872053c00f014e087469e45838b0e160c32151298b66190c2c3844ca24f029c69b512589b6087239fc1df03c21ff21e5c3cb0e7e1c527d0c57f01d23f747d083e2a247044c7064dff813a37fa29dc53b040e1eea890c1f70cae35446a384a5090a427a88fc5ad0b5612fa2b0c53707921582888c1e922210b2e2d882cb1e5144760f4809b0ca214dc1e4869ca237123425051198b5e174a88bc3611ade44560eb83c2a22707a402791119cae030a887c3d10a8219842ba510d89f217ba885c6530c2d442629b809b0d39015e2d7844a80ab015c0008054a20f1974882c3cd0941440e6398411189d13862708642a20330a46168605185d43fe32e84a4a1fb006c706803704c93aae0f483248dc314ec75586e104b1436672b80c0972f43646248c7308462e5a87dc4ef1f753a161e48e84a1f307340e98095213a3c9a87bc517074543d627b85eea1e718bc31b85d2a1e3344461b50ef8616187a876c6390c5e15ca370c73b0dc143ae0fb810b8cba129a082c10b000a0412873c4b30a1a368427e48b785da22da4d2c18f03262e2a4bac3011b69236e46d897505de2692488c8b912460bbc48848fb85da23ea7bcc4c71ef13e260118f88a1b708fc86d50bb835642ea658c1e5196141ae2d9906aa0ab16d482a504f8b66413a705c1f71c1540260109008a15b1974722501b8bee406a819c5bb206540be272902e8b1304d42c44ee78ab63b9a21ec49708791b1610186c492cb42b44b290e71339259615682bb12c9439e15a895a91570ae415d88aa97472e8c87590e7133943ae15d82bf111529966178c2b17ba307c5a284c3004a29941a450e98b92172c63b50e78572227a85ed0bd082e10645ce50e5a1ca22ea4c1c99b13060bac47550e592260bac48c50e38b8a387a870c14f03b911be0e8846ea1bf11f486ec7630e29436e0bd90a49c3f132c01384231c3e167280bc025202d436686c8b9d083a2e3286cc421083e313a861c57f218524261588908a1af078c85750d585060aa2869c3d701ad137e26f8218910f0bac44347978f2e42c2868c4251c6d42be85790b0a19f09cc43b50cd95be30ac1128bbca197218c48c82af120942b64978919056224124bcc1f312f205623cbc797215943268578e58a18f171480b50af8f2e42ba862c409082a3412861c41d1b1d2e9e265818d1a912e8e431892f057a24625d0cba1174e102c5d150c189be086a563c0211b1d10365638423081a32d2563ccab081e32a2560c57d0afe2bea55fd0c1157e2b042058ac6a1834304211840d1649430658b840f162142fe0048050a17b313c20d8b8ca177109c84950b98afa166a859c2eb216542de319863d0ba942d601384231b1d2f0e016802b1785427e2c5909e9c9b19447268e5aa167059c55350b18ca20c9a857c6510ac142b6328855ea0471e5c72c4e6181f610ca4d6c23902e60bf417249918bc605a423c846291fb18e4319861891af23f417682f111ad23f647e82eb132120c60fb90228c832014418451583a2075c0418d1c848b190428a8245135a01e40ee4823823a06e2403c47b1cc12016402880705de208a3d7c7af1d3942ae1ea84a0a107420c4cf480585da0bc440250a9891a186a658c1e703be201a657ccaf0b8a32c2853c50b0a65429617b82e4a14718e43198251049a1862850c3611de5427e07d83fca06f121430b4031806240da7e9c57f1fa5427618481130361426e17b82731ec1426611f8082a12f07ec05283d301b126b603e89aca12b0bb4468498985d62622849c0f1023d424631c86330912186a810c0a1008926b628a824483db07b404a80d492f3072c81048df935a237c17789789e33417478c506f839641ba847c25305c60912846c513074d422e320908980e601c40ee4d7584d235d2764c1c91d91421e1a0833b085941b600a811e9e73072c83647af8f5e3ce2842c169038d420e23c8998860b0c146da501b85f209ec80d50818682151a7c1cf83070941fe1678330a0fb1cec385507b859a0cc283cc3f10b1941de25a84b90a9d41d61818db4a0e7072c6e84a6b94d60bca838c2a5054604dc10d506f83ae036a836c1d701b141ae1f48448a0d3045c0ae4fd584063f52833c3610889419624184a4a0c7135427e46f788f63c8417781670ded3f962a48fe4a0c309ec171505f8236057282ec341067a111282dc13b0552351c82cc3410b1612fa72ec1cb1cb9415e1628e88a0ab09dc1525053858e1752828c5eb02da118a827c3e90889413625f83e91a8d412e0fb8dd0a093164430747b58bc605a430787b5032d411e08e84348f4f39cc3d3504587aa15c20cdc10103353926724814a8163) (q (ReplayFast.packedGroup 6 0x45c28e0c54d067a0cfc05783c4a37f07440e581b4a37b16bc82e51bb867a0d040988446a373072425250ab8cc242aa687c0af1a1d45560f58117036913d625a84f522a9452e27d914aa36f34647774fdf82623f7a30ac6150c26190a8dac6630d9146ce13982a8a13305ec84c45d98cba17628d8c1fb021546be285850d0c85416e1b385bb20b520663fb8453103146b62a384bf0a2234da4c7c309037123ee2d88f2a91bf142c2888e5491ab237c47d88d505e2263a47dc2eb11f546ae0d58ff0a34f3bbc84691a6a35307343198d36a34f15dc13051a58cba39ba8d1c10f02b546860fd80d8a33f07340ad4baba33e2ea420b8baaa33f106420d8cc88dc71b8c69c4cab8512094a654cca9080e32aa5dacbb508262ec25dcc419082e2ee28cec45f1511466e3038e1ea333119c2194a73899629ca89cc4b92271465e1258e54a09b0cf41b3904c9bb3009c1a44303860637628cacfb30105464e19e8367026a11241fa84bea323024c836518f86024182408c813056220428c6c255205d462e0c380e302114626318863d0ae92a1616c8a85046d461e8178d191c42354470751858cba16bc2ec518398d6105c6225181814609928b2c12f0a4d08362bf820c9c5338a40824d9d8b76367236bc6d71ba544e611e8d2c9f4f13447d350f7a2ca383a842c28f04a53e4e1d48f93074b3e4471083a49a5344e439143b980f60ee41d2446b88d643da1d8c21d1a6600ec69b40878136078c187849b21623eec3859085010d0e6e0c280bc810f1c243c8870b0e761a6c32881e90ac214dc04d84c10762030428280870a5234a41cd517f855e42ba368c5290da236fa8bec16705de0662803c41d200d43261e490c8a2f710d47fb84329ea715f40738f52837f2f7460482d91839031617b8ff4817f02fc0df80c48c1b073c0ec81588b1f163c290860ca2f307441714aa78c9605a423c8aa69d0b026c742517783d238f604d8e3d1fc545d62da8277055145ce180832aa0c3198c19546598bee4182183c3070cb12e862d885d8881b10345d051718fba006a3e3c7c7003545be277822aa2db192c32789d49ad303a46b4516b8a1e0ea2685c4c9098a132c6855031a2d214ca4d5c2bb206122be45782b9135527267c88252906745ac41989c908a2227a419c44f106545ae44b89bb08a627028b4c4b309f9459e1848252a2cb351c68c51639de640bc8195161863a19842a18642a2bf09d4150515d82e206c28aac53f0add446e103895aa22f008c0c6808ca0cf0bbc4b9504f858a39da7d2c2ad1dcb081c5de49a58a0e14a2363c9a5166606445a3420d89a20a5411184f30eee1b1c06e820d001209ba76fc20100d2199a76acfa5020d1ec676a87b09d2f10e47a643e581ce103c2be83e488ef11dc76f454b863a152c3214e8f8a7e15d26edd0f91bb539d62d7865f0bb139960f5815883f307e41944a9583f6128a192ce97064927162fa84bf073e11c2419c4551131112e0bf8e8f07f6112a2d9c17f089717f417143f19c6e0e120e2c361078507061e38a55089607044e284a7039a20cc0e28ee51cc9071641983c7138a129c0e781cd0396112c250848303821f840e285b30c7a3f941f884488b6717d432183c10b660e7c25f483388960f1c4e284a10906126c4d883c7138a129c0fb81cb089612842428e430382295424d91550b5e015c2e9837b06e6126c44a8833124a013c20b89f4938b0f1c22581c10c622a544e2849b1362271432b865d14aa126c8aa4a9589063be40e584a2938b07041e3836b8c6618c488b41c5896a0dac4e241c189322a540e0865d1391070622583c70942120c24c89bb078e129c0fb8e6f02c239d40e281c10932265c473889905e23a8c75e88069ceb0f1c22584a1090a12644e54a958896295424d8499078e2a5473a8591209e12842538485039a277477283c0a09f295473a85910932195c4e54ee59eda3a6273ac49b093226cc54a844b078e413c24190870942128c77281c9039a0e7c6bc8e750785413e24c89ba952b16fc2258a5509320f1c31984a1090a120c54a4f0b883628b274cc4170826101c540846714fd05f6168815c82f305f40bc801a93c30f9c8278f0b088e18dc2db81d1027212fc1d08472938b3f941de83c3073e075c70084be8897271424d8497089626d2191ce990645112e4f0844b20cd278622583c70c62129c0e5844706c2126c4f051159d7a0c8a225c44b138b125c24c89c48a93195c88d444b89360f1c52a854908960d844f0c4971369112e4f0844b09463744085842509fa0e12225c49b092e072c0e6844b0c7a457a4f0c49b092e27840e581cd03ee112c02b863d0786275c4ef84551149278608584a70c6218cc32b844b222a27822a4c549094e18cc24d849722ba38141b381d722bf0f0c4da515d896a12cc24d84970932276c1ff8363002a0ea41de45498936125c24c81cb039a38144ed83630a920f0a4f0c49b092e27844eb515b882e2a0a747c17f1d1d2a564e489cb0b2226ea4f0c49b092e27822fcd0bb152917d62fa85f9097d456605283c29bab132c6ea515789ae16cc25f5155937216444db49e193be16444f0515380ee025a8a8c28314c5453e2098a80a29b1974250513d86ae44f47cc513fa27e0f821cbc025072e1ca41a4439d8936125c0378509073944de1ca913708f9452e32d9118a293) (ReplayFast.packedGroup 6 0x6341a346a98d521cca15bcd4d0e220374072857f201e132c6a68fc70e2e0adc70d4fc5804e3f12890c4d906dd3df621c91131efa3d2a88fc4b31ce538a60138e28868f009c1a35113887235aa3d8c0bb0f61357e2838d5ea21b166c2578da89dbb0aec76e47578b4619343ab4faf805a3dfa427cfaf109e0bb442850fd801e01f403090e182aa438287cc11b02f925a68178ef292a7254c4d189351f4a25a27bfc439028a039c22c874b0cd21d047bf50f58afe131c30385070b361e6469780dd1509433e05480ad02210d4e7a6822706a543260a18f52a18b1e2420b859a8d0f1a1c7a850b98bc611e419047b388f21eca799c65d1e65427668e8158807b010401e508d89f212fa843c0ad003539461628e509b9f090425f47b382d2373c0de87b2800300040048106a0bb136c26c8045003540a62138de489c3120c25281cb1df10c3618681b889bb13742704013802646b227ac01309e9401e009913881e3004c0784fef802645024e2c013138917d600985f493c3004c4f04fed8026455a0bcc01302f13f96009915c9d1f004c7474fdb802643f20b8c01302e13ee600990f89f6f004c8864f858026447a7bbc01322453a460098e909edf004c87a4f27802644ba28ac0130a293c6e0098fe49e1f004c7f74eed80263fb2771c0131dc53afe0098f269d2b004c78d4e8d80263a52088c0130221151e00985469c93004c7464e158026385229fc0130a7d34b60098d2c9bc3004c6f04621802618826d1c0131b4517be00985ee9a3f004c68f4d1d8026347209cc0130271006e009801a897f004c25f4e0d9ffe020a3dfc4af0f7d382e072857f0d8937de31c85748fe70bc43f947cf88261f3a3e0c5390f811ca626487289bdf0f248bb4aa785e22a9a342c2210d09376e19f91209b77132c8034059825a01626d3c1e92161364e099915e944f16ac7f042fb85f6433a0e0c1c1144d292e0e08a4a94fb070453e4a9b83822a6a534c1c114d12a760e08a9c9533070454c4d5980263832403c1df100d34d62da8d589a6305bc84e4cf99c42364a67bc4191c5133c602780bc8c3b195c30e4cb59b160962654c709064d3266330902494ef19846b84441838229da1dac49b0e6a3cf433b84410769311e20083fc8ac713bc2b14bd98262015a5dbc09b22212d3e0f382b90f912b0615d84ef0f9112de0f484b692070ae488947f388f2183a3f8c1e5009e052a3f7c1df1c9204623f6c64f22211fae32e85d2836707c424781b28fd3004c6ed47e78a9a42323f2c4db1bd11f8e01384cb1b751f860098637221a3f823efc5370f911f760d591528643192c7db83208fb32b04581858116491f460108d428f9f105c2038cf68807104c208840319f11b1e3638b4e8f9319447dc47b58cb63dba32fc65f22e519ae31c861a8bc30c3c0b48ebe897b16c415344bb8bc2177c3b7446d8cd6014a226c2bd03ce42c2217c63d08990d4e6988f8486830d4c1ef8da6867f195c705433d8e821e6485c433b89863ddc3b541ef8cc607ba17cc2f91dd90466177890280333f6c3cc4013867a0d0400c84470396004c82e86310949006600980190dc2046400c91d30f9d046600c801306760d0408c91cf0fd9046608c87d10032004c19f83411dea07dc252917121fe1914317865703c61fc423687f30fde0bc423d8591218a1ed208cc0190232045c21787e0896f14dc864442f86760d04585411980260cec1a08119085d006600984bd097612dc3ec87c900323c8c8e287f108aa1fb200cc01306760d0421687d90fa212ec25b84bd0f92004c00c833b06821fb408f8101176e2ec42018bae8fb3004c84391db23b11f3e8ee87e88f8f32a420b8405196903a62c080e8802f07440ad4013802e004a3abc4ef1a69005e00b848f0fc63c3c3e74017a3a61d5a009c7e10026113c3f480130eae005c20b840506760d0416882cb196a2c2c6fb82870fb22f6414a8c98802f004c19d834119e2311a009c01323761f8a009c013237a1f8a009c7e10fd20064009801708aa1f1a3ebc417188d1f0632885628eaf37bc81487e908ea42b48e483cd23b2049c8ed848f091a120c3f587cf0fce1f0439f87e50fbe19242f181690fae026c3ab830f0fb940a600c8013002e114c3e34def86760cf476383d51bdd3c3e8eb91bb0032004c00b87c71e1e077c19e905d0c7a0cfc1a0844703ae0f140e8863708e60c4c0e58631237a1fa43f287df0fd6125c0b486470bc6374472287e70f821f5c04d9028a3af46ec00c8013002e12343e391d70fc1338667084051991477622787e0a3b711443f051d386760d048e94cf186760cf42028407087233c27b4cf691d5510f6187843d0e163a8a8e4c33b067a37be6f783868eaf125c0e386bd0ee61d5c8e451d98032004c00b87c69e1f0cf41a08f0ea3af46f422a87e8832f078c0b481968c1f178c325860ea3ab16c47944dbf8b620a8a074c0e91a470b641388d231b7d1ca61d7900b0e520e628e9c11b086547460b982dea39f046c21751c18cbe0caa8bcc27305460a8431b91788faf14e429b87d723821f7a8e6c6370c5e17528e5c6370c31472621d8462a32f06748cb4ec183ca3b0234ec64d01360f2429b84ef0d391f764ba87dca38f18f41304f0f9e1e1f628e2c33b0682047421747938472094a39bce6d0e6e1e4a8e1c3d51acd45c600c8013002e)))) (q (q (ReplayFast.packedGroup 6 0x15a64ce899f0b222652122c2d51b2a37cc3d6900a83ff003c2968ec71b2a07fc1ba83810aea01848c48ec5006e0e9c748824f049641843db81a683ff463c7638575001e14b46ca824b1be601847178ec500720e9c1c281a70ad2159427b921b0f6d069e6108c2518462ef41ad8bdc814f0afc417407d9aa2084482c400f8ae213dc8ed90ed03fe0a1c147800f00ba05440a6810f20ae006c05390db2116094c03c807d048a3b746a7400f83fe3b1c030800f034e1c948d58dec8e4b3b1c08e8096834f07fc14782871d8e01846f980331a7a00d41298ef70e4a37b40d38d151e0a480a392c4271e1e48da0ffd04b03fd1a968f58bb48cc707ac70486a4865f024c00d41ff8ae2458427d91db21da3b1c030800f03fe0a0c144872505aa198c70c87a3065e14f40e48097211d07fe763857123b60dec030800f1e3200d48b09139070213ec15391bb0492093483087b7244e0a441fd8c55177a30846178c2d184e2f7460e81ff09a6131c303857d1abd48de3308572a44f10cc1488f591f62366a8ddc57122c244e47638061006a476c153837b001e3c641c084fb0cc225d42b987b70a7a20cc8bd8729968a309460f8c21185a1ca46115161a3b643b48b0508ba116422476ec6350ae5257676e895d056a269a87ec07921f932a68dd919e891710cc21a848b07fd1b3e3678ca89adb35b491349618e4a258291acd1f0549383600d8ebf1c1948ce15e88b890cf24e448e82bd10cd229e15d82b9114d48c68f4900aa45f11cc8148f8ea45b11cc2128f8e921324e4484891ca4570c2c8f140f781ee0772914cd6d109d489e44582ad10f1480e122857290f70ae4156887aa25315a42968dd69f57016c72449238a5a3eaa465c8e1056a232a48bcbbf044630f2462c131118a3ada488c8b71839231631f9128916f231445b490f9246224a436c90f10d9231648882f105d6245a45bc8c5116e22e27dcc27905bd09ee13d82e08647192c1914ead851a42724afc1390891213e42788a0928b14fc901465b928a081c4af41ed9f7207b2069cbd902620dec0af40cb81a6032c0ee46439d5a190a27ac65b09e948967c28fe081b33ce406c82a9013e09d400d457589f615d2911c1e3064d4886087801a9bcf046c71b4d9d840a08640068de692d325a46ce50c9884a43220dbcbdf186e2efc619835b186905c60b881b6810707440418d1e92c30c6c68f801b03ba03dc154492392460acc4b051ef84e6415a8e2c64f216544a68948e01097d16262628671068904d609a85888b6f16dc8f750d5925e218c2298928a19309d48e248b5918622d415888b880830104098836e9f3718c47cd500ba1aa0a9a68ec0eb1e1a10ca1e5c3cb20151eb668f8d1d05a900be3d6802e8de7007c8644509857e0ae4470435b8a1201bc1d786f306b5487e68e801b01d6056a5e8c02d00562f4290ec02b00a1486e18d84bf23d2161483852198b7604ec15382831b39485e61e8ae1044a2efa90acc4b182e29cc5cc5213909e2172713cc411c4e2e2a908c6551d1d483e262920d89823132905c14702922aea904d1e90549481e8f48e88a33f075c8cf52058886190a901c51b097d16261f5844686d30da48c98588a3e317ec2fb908c9d07016c7414d739ae647c2900c11500351ed631b87b4a3ff3e142e947b58a3647a2173c5fd05cd076e7c287b481ab073c0ed80d49bef18bc6fb51fd8f5e085a8fdd1e90c8547e680e91f3863a098469b803b23e547de088815899ef009c67b51f59a320e12487c2af121d47ce6f3821ca3e317dc25f4ead9d5a16dc25f51ef86ce139a1a9c5c706a547b60a48147158941e62fa9078a3d7106420d841519f947a62dc85b5097d33ae28884be82af07340eb91bb02ad328e65185cb0b9233aa7dfcfbf0211328e65385c5194508362e3820ca3cf19547b786189eef074c0e68f770361479632a88fd0add478e32986188427084c00d51e18352068c0ee51df8d0235140824eeda0ee3bb22bac65b205a15d27d5cf851f55317613c801a98a318143058c40978b31746288bc51efa303a30bc5ef0c2d1a9668e86a49b4706746d151dd839e076c06c51db8c6218f42b9501180461a9c3479010a3a7051c8e951d98ea2115a62ac3350672315203dc07f00f6353a368c5070da1475e08d8290a3a70a5468d4f8f8bea11c276ac0231daa3e3a8e7c0d91ffe03f475f4fd58a0e3f520bdc17b239305dc00d4edf829a05448448edf012e067c6d74f37894612840e58f36a38b04cc07e51bd9f62427a8ddc10f1ab13ed67f68f189dbf422474680969d27195c74947af807e00ec0ee4611884e3ed2017c4cb004a15fc19a80e50846353453987690e221c5c0ef8d8f030a03743c4900f04e2166c09285e50c8e18443d7879f1dbe00bc35e47b180421ec2690c4c31a410836261820ca35b218481983fa9b6f0a4c713476988461da46db8ff8a2ef01f40ee50498c8e412288ac1e305d6445455a501f8b06407a6ebcf850ba900160058005011516662618dd70b3145c607181850211350e265802708460d2c38b87890b3612bc6a1515f895e166a8aec55b1ab5455e09e8a72a28300946c75139806e39c204ec20701393f362e28fcca25f134c3b64d9f9b3e0e1a7d0c4391f41448e0a28a729baf1de43cd4d3b8afe0a548078d3b1bad386e6cd84328e671634846434781ca) (q (ReplayFast.packedGroup 6 0xa0c144828d16861dfc1bf890706ea43cc915901d059e3bac6ca8deb00c237cc7ed8033078646942924907986e2d2c6338b9318d630440c68bb48a4b094c1d585bf168614945e28b51173231dc60b818d2022131c4834bc58ab6197446a824123fd2ed62608bb496872d4c61f8b9b031a2d0a5dad011120d149661e8c351a2214142924b4398ea2d4c63c8b9b1832404426189068eff42f40998e4b068e483c5a14525898214943c1877f0f1219b474884d109e12d262ac8bb6920f1e847a247a38fca47d21d5c3ab146d16ce7c885b3146d0366144802f01b20a0c1468db504a60dfc1ba83811dd60b541498ef30f46241c63b8b99187a305c5a8818d0836403c80886e8920f38dc78390568f470dd416a8ef30482241c3d140d9851236d406c4b4392361e842ce8f450c0e306248dc719068a2d245c685b5831a40421a3cb55173a306c1a38c4e848b06343b440d981b20f5c16a80d906f23bcc1468deb048a16d47a940d985aa3bac48d8f39168603648b4913924612d0e05191a092370b5412280610f4618f42dc85bb007200cc8b483c31f050eae2d983aa920f0dfc79c81fb152a473c212883290f712d427e486590ca241c157891a8cbf30bc5c48423183d069e47f8919125a218c6af8904813f35b4865402f813e00bc32f81a68a1f2d146178c1f168245020dbc99510f6249a0d3c02f013e175c8e6838306f613e485b865d1e52129c8d291330b563e140e487e51bc2143c28890a5034e093c0db9229116d237646e91029683391c6174a47968a30bc60f9017181100be04f90ad005d04ce6188c411716406460540f981f63d6411f801a805f00bc1c1837906fe37ac04f82cf058e3bac6f98061051a092c7178035217a015c07c84b9144e14ca07cc3c70a3a3c6477d402f9b2a027c16385bf0a3a3bac07c837b070213e43f285cf0ba2093c030828d0506092c0178e2f006642f4099852f1f6e378430d858d0af23fdc1df854f0b0628145299141148504ce85e8b4302663cfc8468f570a160034523835b1491237620b8413189103e604f80f911a714bc91240f99dd63d2407c457591a623dc17688dc81f33bac07c809f058e37a41678eeb049e018414682831c5e00e41c28f571ec63d5c2998e3709fe349c2008bb50cba12848d28425178a2f5c2ba8b4118aa3d0c10388b69e87255c17588cc96832d045b98e91031a40443d04bd79e862efa5dacbe318a631ac6088b9317ae30dc19a8bb49ed32f1c6298c111efa318a7a1cc3306b62f7a78fc1cf03613bee4a489bf132a258c6af88969d232dcc5e58f71177504ce0998c369c97392c61e4e5fa1d230ac2e28c2e9c972d445cc818d1896305c63b876917312d0e5a18b7517b60d1c5f04e0d9692008c5c6402f94961cc451f8c3317163104605802f186104ce5a58b93031a04ca04fc975013d347e15e893c94cb3bec77148df91d613bc4764133988a304463587691725032e4e0892709de26fa04fceeb013e0e0c06591dd09fa135c83190310c2a2a52065ceeb013e13f426d84d9070645a483180cb1b2a092c030803307862e8c1d381a6813f027c3db813311be0dfc7ff837501963bac125824f12d21fa45de8c2b183a2f746108c251e1e0d6c78f8f571845027e09988df06fe032c02d8e45234218c404f8e9491bf04cc05980cb0496237c3db8a6492d33d0c01b8f410146098a46fc0d902650fc610884be8267032c7758d9502660dd41bf8061006a00dc019824b049e237c3db8c21177a30945ee835b18463d5c7ca916b07e242441e148df91be45e42878f6317460fc44b48c1d1e0e3da24b4c92d125e218c40a8c2508a60f244948e5f1249237e8f48e908e4b347c150413381963bac5d18b45183e30ac262802506921c4438d86690d22092c6f9806117ba093c5de803900d23d4460e8c21222e060c78781931ad6444c5c485f7185210dc8148c2681973bac06582d509fa0c6c28584d70706418c8188615152a1e8a06cc1fb00b639141eb86312342028c1c2902f01b1032e16a8725051a032a07cc5110a65032e77580f901960dfc71b8f570a66016c7ff8a950a22432470640f983f60c6c32b9001033a392c41985bb0c29032e84b831b1dd60a0c29984b30972237c4b488331ea610cc07c813301963e0a392c28d0e4941664ea899d05e223b2392ceeb05aa0a24149872506fe0dd471b8ef300c23c1c2a480370a663d5c28882831a4e3d8c82bd05721a93d8e62b8bc91ec6319a82bcf691c4e302a392c2d51dd6415c3928ef3207e20ca82bcdeb0e4a3bcc79f8f529ed3260c27789849ec72f9c1ad8c5e906f1ff441e8453106d3d4e4198f19886a10cc24183fe9e1f26144c184ef21c93c168d785329ddb40bc2728cf89a5716141514671898a19c23d5c7ab1a563d8a338c67106953bae1ea800e9dbb09cc17046f3881e1bca2f0c1e30bc1357e0f38d5e9d8b15947764769804e1da2727c02322e11f8e21187e28bef17dc13d4e3f8792393a70cc4991dd5382e0f08f68887b11e421e40878792021a2f0c4970bc137b62078f529abf14e48bf406d840201b269ec64d1c7d345682d8ef28b1f19342c7450b8a16439a0ffc1a903463b2a007c00f0a5a076c0ff4c559286446c48c4bb589860b6470541ff83fe003c2968ec702c21e8e16a91e904891c9601c80608aeb254446382ef127d) (ReplayFast.packedGroup 6 0xfa61f48432806b235c01a452587aa0e321d3c90f0a4a0e9a5a4c89d0ffa0f2444a4b439b922212058c4331e3202c480f4b4190c624bc22a8926808301041c44a4782623bcc700821c938f073c0ec815e935f07346dc48119022206a4d5c225179902b61e180ad1ce126a66e58c24902747a415342678a9a02bc13347f78fee206c15e8812931b3a9425f4989a41637224bbc28518390ec626d83b092d347a41514961989e2e347d48c0c91b741c469940018002014246ac02100a1232601290c2910b2e2460f8c2f14e63022436d1e30c6e3caa3d7d02f070d18a602781e50d39167638b85c523b1165e2ce84ab0b2d149e3d78e7080af34642938056864718a419147b59a8e3464222844709c6149a2e9cf1b07790d1e45b88d5068e13bc01a45b9a3e20b8201ac03512f60bbc4d74575a136472416f440d930e267c17588ee83ff07fc2ba89a905de25da1a3c8b711aa13bc46b41ff8aea0bc4175898c82ef20ac1e4899281ef265c4458453133903ce4db89b308a62252066c8db11ae0334909845311e103361788988818f14e429b88c880b7105c2038cc2807321b44d88835079226fa01ac8d711c100be0c9818d1761003e01a8383001e073c31a84a6801f00bc00780cd13560182007c035001e0e0c085400f807200bc01a8383001e45a402d837b1f6a20ca02dc0911b2900e6017805b019a018401c802f019a018401a8381086a06a47b5405b806a00bc1c0805b1a3a3eac0308ecb018e067c7b540c7805e00d41c0805b1a3a3eac030843503fe3daa02dc1d3018e3b2a01ac05b215a00d202dc02f1b2a025c01a865d1e46174c31f81fe806b016c01a837f02c1016e01780f7018e033402d803506ea05dc485840d0b721edc6108bbd1c6e39242008f0d01e60d1c61345b99b263922206c177121600bc07b840d049225a2206c02f01ee0334063805b1c9203cc0488d35246a18f42dc8e7301b239520bbc02f02ee03de01a837f02c200bc0308f6b006a0dfc206890b01ee00ba206c02f00c210347b545b78c7a1ed2206c03506fe0b54017831b01ef07fc7f84035806a016c07b88850b6e3c4c3db802f018e033451e840c910b03dc0178035018e033402d85b705aa0c5c20645b781ee00bc01a80c7019a016c18d840d81d6392213ac0271c5503de4ba827481e703cc07b4275805e00d406380cd00b6033c13a890b1c923c342db87b7171230ac60f8c25081a009c262834b0e2a09441248781185a45745ee45b79c92024474a8d930c7a16e473982491ca909d601a802f02ef024404a80c7019a016c0678ec705aa0c6c14487ad1c9207747748f0d04ea05dc6a38885049216dc7c98d8d12c218c481d45b78b6e3c3c60b8c5f17ce03a4636488584a200ba2dbcc371a22241a181c5b70bdd00d601a802f00c222141818f6a910b00d41448db4806b00d40178061110a00e4485c31b0f6e28f2442c035005e018416a831b00733dac0cf81a51d9500d64e3802f00c200dc01c8deb006a1edc32f8bbd171230ac6108c1f09a20cd471687110cd2444c6b58c27086e0944616824d04922f744428579244e378a01ac9c7005e018401b80351bd6365415390330c7a094412490bd1cbe1ed448589c0938f00bc03082d5006a00dc18d8d95201618c404b81ff1c8126ae0f88f6a923f2e2c6188c410ed2302a48dc65d1741242e219843522f6119c7e14907913a271c22989d0915f08bc77e439fa2f610cc25c839f07fd21b641a89bf132a21ae4d88651176d145e28985171b4245a2434d199086909fe13f82a890cb383401380251665152e492892d0792205212ec54b0a5609723f1c0ef1cc11dfe06c902e8ed7123c41147298ca6186a2c4c31b23f5149615c82ad10fd143e3298dd6897b469c2d943f1a36e3c020cec19d0c290eae70d8494874f21b448742b7943628ec21182b681b308f41f8408b8b623a52019c91312320bb4498402f806603641c085d7011600ba099c13310d2347c48f4133935622ba017ceeb005e0364019837f0702397c099403381b20cc40194245874e088c12243a7973231dc0a39214848b2eec5e08b730fc62f2a019c03307ae00cc1c180d90bae09121a3cf7d18110916030802900660de41c180d9005e011c5d183c7185a2d1460f8c2b184200942648349099e1c4438986690cda1dac1ae8437106e026c12284530fda222a122c4f116922672019c0330c6603648b98033048a036477582cfa16e418a122c03301b240b40178244806700cc045c0d9066100ce01991b100663ce405980d9005e3bac122916909fa0dec55e84d722b2460480587b7185a2d1460f8c210e522ef401284c906920d1c388871b171219a4348886b2226022c6148c2700c63fda122cba31cbe30b460f8c2518562d04287855b095a1622099cba313a230b4612855b185500ce06c802f1dd6011c099824500c237cc01c803500660e1425e83c309d20b3a1a3c28f050e0eac12942cf9ada20544858919223a2192122c5bf185a2d1460f8025099236b438b8789168230bc523859d050a181c60e41339746365406c802f1dd6018401c8033070a1ca41e19169074d03660178289051a0a0c06c85bf059e0e0485e8133068e0914263860712361e842ce424596a631345cd824518310b3e017828d059e03642df828305123db43bf42cf81b242b406c85bf005e))) (q (q (ReplayFast.packedGroup 6 0x92c13f82110bdd139e1b885ef091a19ac273435b97d62f2c62d835b18c121be62f8bc917ce0d6c62b4447888e109479b4447888a111c3188f34909b051426e45ef8cae17bc854415983ee0562413c1f71e61205e1b88ef28ff3203447088f9096e23ca3ebd0cf07811b6e61c8c4118163e8461940c791f2031c49988e08c2b38dc01c460d98662efc61c8f7d1815163657283af15cd162660d8c6f17d603a46304583987a1714620457995e2171457644d78b06193436d887110de0bac426405780ae114c405882d05d6209a02bc7f90ff60bac3fa40398072015c5de800f070640c424fc6572049127683d800e8073015c5de803885cb31241e140398072015c128824b049e14cc146800f0a1a41ec141813d02aa01741728fe5217a135c1a38cc2816310d41e6849d093e120c05844d798962e6463b8a73182d0e1620387d6807315e418280570916135c19f8153070a0f3402382ab217a00e22bcc00f00ad153e20b8a4289af015c1bc8657204a003a245c05f001d0fe61468978853f27941e489e283032ea40a28b0680af06042df8057110d06060c08057206109ee130848b19f218f48c940579ca6195c7228251049e092c0c0828d060a14bc2ff903f09ae16fc8468fb70af2015c85e886504f63b146d08a430a9e294a13dc3cd04f620d443387f680af060429783050496093c26b8fb7211a0a3481f84e90556388402b829f217a1f3c40b40578b9e1ca424284f9051a40fc16382830b1a087402b801107f1135e146903f0cae418c27e84d7217a239436386130c2a162430682d4923f11444cb488f839e129242ccfed1d6d160e2c1885885c747c417148878302142c5218a5313da0a0c20b8ac70afe28ea321c70d1b4d160e443888e89bb477c029418192ea0602245cd5904bd11a668e848a86070c0c321405b80b63382221c1f723ed0606128818104960a340fb838d186a0f347ab8e931f6510462c18468853f092c1468e7904bd0606127825121a60a7c0c08f3f04960a341418533214e349c2088cc9030607c40ba8d31123e0ff458582ec882310cc21a8389071a3dcc241849f079a1274249844301610a7e0c0829f200e14ca14fcd050302092c128828d0506137416a829f041e15d421a898f0822331226ec65d058e43cc8fc429f8302081400682d5053e0e34249c49d1e090fd6636838c84bb3974253421f9f02047a0c0c30b03020e241c6852f043e195c1e691ff05aa0c6c8f484dd094a072c805421f871214bc91282d51a2a092c2494181871a0f3432b83891ca614bc8178c5d1b2243dc636821f09ca3fa43dc844321020fd483c866b093e09740c0807320da42f44338cc2843f0e241c6865718da087c7f486429a0b40bc1c44cfd8b8a165267dc09319f5235e102800d11ad33ee0f58e8d2139124e7768d2d096a33e2186c4930619332685e8cc583fe330e4328c41187a30c48638c0a997b2aac571914115e109fe8e3827e9973356469b4cb79d7e3a2a13fcd2d04be075c13f8d5898db0f347e54c5d9a324134707456b85be07442b547b189961ec2624c0a9210d19ae319866a885b123432b9001207e10b4854861b039604542f885ed1c0a0ffa61ac51502b124de0e5917492673f9c857491d8c7e11222a7cff909963bfa26ec6130c2a13742a74817923a24cc40b8fbb126d2f5e6cf838c88d3450c234920508092f360f490ae939b3d247ab84728c3717bc30d47b180d21ec241cc9b5139a0f2441c43038c720c0a5e2c2e105be18bc8dc47cf807220d40278896880b160c6f2440388061012208cbc50f9e0d1c20884131a012f165e283471a12105c67d42ed9386265417689808f9f10442098cc8880b1f3c67e84051a092f16673841719892ef6168800e8a17142c299463f8c6e18f431f864297633c0468c8266968f0b1400749a984ce3464687498da37a3d6242dc2bb10b5257613991ef0c6e0b82484c5fb1db9229e45389a3057e2ec2239c5f508e5232e2be8598916b232c45a48cf92ba2422465c8cb05760ab446748fd879e35f2292cea91b9e149232ac65511fa15ca3fbcb47186e02ec57042a7a0960a9a379d1e91ced15ae7b082df03a6417203cc07922ed1496754898c8797171c26186f2854f1494153912907960a9c19885650cc213dc3db831b0a5a3c9c8f48d2a87970a9c2b587f7135215441e547f784a20a9a1e5cc1f184a30bc5a284cb0795029e05387f69777064c4774bb5997232f43048cb69687310461f86051875269e5df822115c1242e18b890a897b020425e408383ae020a2c2c5850521248e2648f551b5922ae894892285cb436c62e82e0808b436c170827905ca006c0e881d300890a9e15390448b17123430f453fa112025a153c4fb0cc20cc46e883d520960a9c0e585730f6e415429f42a7854e0dcc3308dd107aa072c6b385730a7e162c82a8d328b1719842508e37080210ac2128adf1842309c5c48bc31efd0a9e33091c30b160cc46e883d52096072c8ed87b70f5e0a9a2c5c3d50cc215cc29e84a7039635048ed8e6f19323b1c29f8387115620cc2249193023e162a455d06b224220dc7b589a88b17162c5a1486791ca265417589809003219c4558897057e269a053c8010572029a400c7fb057620025d8c8a71119206640c881a974309048524b5192ca3072487cae304422f0246bc1130c41) (ReplayFast.packedGroup 6 0x4c0edc52d03b5004e00981b7a0fe015a009c01302e314bc2874013802605c41288e370bae06dc007838321d506de0be81b9217a2624363885682e3004c8e085bf0a3a175c85b84f90496094414385b9074638dc46e8267036e05c40ff87311862310461d88c918150e8e2d89071224e48d2009c8ab23823cfc7a48f290cba175c85b85b11eae08540098ceb074610148758e6f001e12544c48fb109af213c5a48c36880b14741e3837d070642f40ae8efa874719742eb8f290b623d5c85b82150b5e3d1c8e08e37080a0e8c8758e6f2292003c25bd121070d0e8e71b80131e7e3d2467583c70706094428e83a3034e12dc0db87ce896f35b43e34493909e013c14e417183d6345c0b8805d02bd10262048fae81170b1c04544918bf62e821a0c33906810ed618883b4888b17d4917443d89321d5a218c5f5245910b61898e188823078c21e43ff922e30721fdc09b1d6909f62e983bf04fa31221b2c36505c90c0e19591a906510bb661b8b4b03263192133cc1d168a30a40c98302846b01a47a88dcd0469068660f8b4517ba2b7c61787b11849020e04182a482eb1b8c1334041808225d402b4041808205d40f59069022e01741288fe482eb094419681750f6e01040c1876b049638dc00781a109220c0a0d0c32d0f6e3d248188013043243345a0417584a20cb402081f10ed634c41258e3702ea0a1c0d0852f0922345c90441a18636060c7a48f5701060a8470a81a117460c0a0bac1f10ed605d419682911e12263c84f8491161620041768c1c87eb151c69b43bd80ba3f92074cc27183a2f7461180e918110e8e7098f570a290d9e102800d0c410d6e02e801a861b18c431f430398522f745a28c2f183e36ec03480251da50ad670b859680fb32bc2e485cb1a0501066da807d20620ad402b8041001e397c17dc989113d0ad617d807d2062015c020800f06060a4c128824b050e3d5c0418bc51aa20a848c383f51c6e10a420082b50db50c0e81880570f6e092c1438bc5056a307217dc041001e38e403e9031071240c402b824b050e14cc8c38d27056a31046188c3d177e3074570868520110ad672f803483b3109c208404180fa3cfc7a481f700820c5c19681611dea3b0c01c828d06fe3cc42de84928083015c03e804104a2092c7ab835a808301f47a48f3f2062015c15a863500820174318811b021e38dc00d8d1305f605e46a78e15209e076217dcdf1092a100c0ff8ca313810106020905f1c6d01060fb838d079a010215ad025112220c402b807d206207dc7a48251049614cc8538f5706ce0d6c020811b021e0a1c02e84951dc6349c0bc89cd043646b40ecce5f006a2d42020c04102bd01f632b8db30a5e195c02b807d1bea20c4812848507460ad4128824b06b614541438e1310ee0e0c0ec42b58cae015c03e8df5090a14bc41883a304a2092c1ad8287240e259213dc2bb056a207a03ec0570cae0c3403e8549215210b42f9837d03b330747878c2a80fb0c3429780570cae09441258e3700fa0a1c84988770f8e219c60e407d8bfe0a44181863f00fa263417d87b5088a12fc27e81d906c209ec83b407da2c6486403e8d46861b14bc02b86570f6e0c3480085492152123421681cb0be2205c9048d9b050e10c2186c52f0f6e47a4186828720da48d2186ce3710021edc1868b0b22c601f490c436786fe38e40ae435b8a2a37f2186c2911c6e0fec585880086070a441fd8c1d185e2d145c48c1f10ca2e9c61342fb86ce111214ec641100a20a4175880e8537274c1e489b882ef05dc4cd4261a10623620ecc30303b23d6c48e4215879a3cca02bc0570072098414e830b0072015c130829d0ba20a6c10a429d8a16073c1be810a8537015c13085cf007214bc309828321a21cca130c24f00ae234c7a48039058e004c29985111e7e3d5c146851d04a23fac27f8bbd05a20a0c6938261229a38dc868876b05361fdc61e8ae1177e089440a429b85362b3c5758add01d22b9a130ce3706e209844c786c70862441c32e84a5223207247c783ff01be0a7490b829b15ca2b3c56e8af115da0cd4267857f05b2130c362429d916e205446088b9096e22f2130c3711c6e1004868860d04c2123c14dc84f116e05145cc822516e509865728aeb15923df456e421589f2186a009c5331e923cfc80385870025084666c85c519b9015e02b8039042a08441c0837f06ea38dc200824b05060cfc8968f57214e43441de8f6904c226dc13fc83d07922742131c01501fa0fbc1d4426190de17141ad421180ae0a3401c8e370496094419f8f570421085630a8057051a0b1412582151bd205548008f48842b08140068e7904c604b40ac42118a2a0562063c5f70aea085425f40578072015c818837d0a9238da02bc24f0422185401c828d018e0b54130800f071640bc78385330a220a4c48482832432015c6058e271879098629985111e92429c1308d3705360a740e981cd1c2a03f421284a28423093c01c82d5102e0dc406385330a220a4c007861508020a3428e890904a20a0c1e6876b0422109436d805780ae22da108c6c70422015c2c187f880af213c01a8057009e15e2108c8b70b06230a063c6150a920a3430a800f05aa084401c852f23d20c2c28e82ab078e205c128824b061a0bec2738205091a0f3436380c70b06015c2bc84d708a6013c45f42118616)) (q (ReplayFast.packedGroup 6 0x81c49f43db86220b1430d840d05d20b1c4c283db05d610f422a80390b1626021edc3db087b186c2ed840c87b718ec4c18311058e2614872882b08a618a44cb90a113250c4616283db05d614c4174861b081a10f418889848a6310f44c28973057a0b140ef861b081a147429889830bd624fc29c8f0f0f2d17ae8cb8038887b186c20681710c361034174886c858b0b14404843d215a23b221ec2c51012186c20681fb087a4004433443d858a202402c8688858b236432a89830d0a26143358621078e07a41628853057a3c3c3e442c591b219544c18685130a19ac30d840d05d21a3430e88e9092e23442f586d3143a18841e3830f058a376c473843d21c91b4e328830f0562169479d8da68d1b236432a89830d0a26143358621078e07a428e90af0d170aec8724685816600e405986210d16186c20682e90d0a21b2345c61b081a0ba401c85d10fd5195630d840d0a620ba48f2861b081a0ba4703861b1ede1032310c61b081a0ba431085310ca9188631090e48d131154429462191b2186c206868905560aec15686208d1323644c181e90c3610341748689130a3c3c7dd866b11c61e5c28e858b10ce097422788e68d1302cc01c83ea8d0b236427482ab07aa260c7dd83cd11c519ae29b88e30c3610342df86418cae0f342a488310c7f0974419463b8c3610342988057130a0ba418843db80ae261430d840d05d20674188c58b0c7d067601c8059001e0ba4128858d01ad015e30d840d05d20c448f18e070e5214bc7c28f2b058e015c0ce831d18aa0032188c61b0fc2103209dc9930136260c29b861b081a17c44cc863b0c7218bc2ee86370c9a23640f0897302ce0ba430f858b08ea219c18885a50b4628744cb90e502763bcc6a3902b0c5207640ac888a8623125c1888d990ee60484380905107b60f6422489968c7f1154433462191da23ec50e461b8c36425446c461b85e2419a30ac16120960b5220ac415032204121d1c12f07450d261a485ef0e29036611d8d3501b1183600f860c8c27182c477460d8176023c34686891a8a19f485f81028bf7119c7c845f7828a33da2fad155001d17ce24580388bdf01a4369868b0f02374c04682ef134917667a782d90daa1bf417945d3804e009459f441f883e09d2086c10d201907b624581ec8ba318c48e541d583aa3c7a009c01310d9173e32785cc8b7b225c4df89b1138220d431489268b7343741a5458d87ae004a2c4c06b09c1161e7a88eaf13490dae5808af30c0e2c0a12ec25d06d504de76381368b0b3e142ec45798afe03947df457585720c9a1b5c3cd06c20dac75c83c284bb0f341b0863304b9159602c800f01ad154e02c800f01b512de25b838c8a8f3edc8f142378a0e08da270c0251f9e3a9a252d0230f81056e24183e709c2129431b904081eb378c6f280f502b514ce76380388a5b141423543f387e6125228ac1fb014a0f4c06d4469886a478409c84688a2318246288c788a1f31c43038c728a1b30e46198c3d1f9a3102285c12b2345017e31385cc80b3017c02c43f98be607ce32b861882bf3e14794405987f201640f9815f0256392465b43f983e6017c1fc80911d590fe602f83f889cf30946338223178d0ade51e82b714a5138e283846a89af1e044d240438086006a133c26715dd11c6685920d1a02131c67f439f9a4e0e7a235c4c70a52355c6a6440591aa00846cb42a185420a9427187a687d71f848f143e98996354a1d1c861223e48221cfc5f7097d0dbe0c7848086d343cc23843678aa640e21b2cc4f17c2303487a8c4c861b30ec6398c71182a43d45f2429da2721eba127c05d01f104de82581368487124c45b4137851a04dc43482890072003c1218387139221a4219843500ee363404b8d4106c20eec1cf81a90c6a3c32121c3cf0aee36346554137849e13dc27d8039001e0f548768387048609244a291db051a25d433082d51a8204da133cacf15c22bc487a8adc8487003c1c3828904a6476c4ba86611a82090a127c0392089090e16a828d026e1dfc25f900b04861eb209bc4b907d231741b781372015076e00a83eb12bd073e0a9800e836f00441b241a786660cd467640419fce214201cc24f0027004c01c8531008102c60f48e57017900e601c800f209602c20d0c2df1ec24722066cce30b8a339a01cc039016237440e781cd03960f543308e6f1dee412c6da852d0026092c71d80cd09ee15947938585243638e40d040cd9d1e37dc2fb90551b3a1edc8668910807302c42968db50026412c16a91e9052637440e781cd039607241ea8ef70cc239bc125825120160a0c71d902f05be069c1c583871f5a352c71b842508d610040668039103103360db87f7019a213c027858d15d106de14e86da834f14b418681c9039607347028d6f1e4e41e48ca836883430ec416a82a6821704341b340b180260102022c589188100e645b87f68027076c009852f0ca606dc6eb4013874613e40098f3f0a66429c7ab8ceb0072011402b8f251e524534875810b042a16c400781c91d4a09440588e391312135a058c00f013e0682022c3170a16470201cc3a30a66143427c8f3f19d6429c00984010b7e14741e3837d07060ddc01c91c11e8e3c94794865d0b5e16c48f980b107620944143811b008a069c20284271ada099a202c60d053a213c02787d919790e8e0db85d68027) (ReplayFast.packedGroup 6 0xa345ce84b10506042c008828d173a12c41418249170e181c263857f038a2df45bc9005218a1e0a0e2c607098e141c4d2877d1a5e03742bf8a84821738dc200850e80230a345ce84b10a3a0a242728e370a62139408583330a2209241468b9d0962181c263807708ce0e947b284b907fa00441fb8d8d0a2612cc27f8b9d0afe38dc10d81c507762dd45c68b73171e0b6426982c4814b363403b8097014a07ec2a943338506092428884e51c6e0a345ce84b106662c2c87a43339c6e2e745bc8b8108160e7a085c28d173a14442bf8203051209242728e37071e12c430384c70556153c23a810b21ea166c5bc8a190f320ccc06e874101a22e047e98d6915123d2c22f8e7b1b1a35ec3ac83b709fe1bbc5bd876d09a63c72085c28d173a105c1468289096213942a78e371486042a2a7ce37173a1474298c61f172e181c4e14511851a0a0c2728b9d0962181c2884527882e2e72288c24916ee38dc5cf8b9d098e26943c28719082e38dc5cf8b9d098e0d12287c249073d13961418249080212c41468b9d073f0e7c5c344b5866a44ba258c28d05122e2a162c203066612c4362878901be311c16244ab958a2c0459787691629124e81e86dc84b314e412c42b38566081c11543f58c9a158a02fc62300bd0e7e87a8b7486bf0d7c256885e870b03942bf8fc086ab03942bf8d228463039c1188f788693016400342eb83ce15d2095c65705d50436095810c834f0cdc0d34347843a12d41fa821686830d541a0432b898633f20bfc17f0bfa4292175c5f1206d0b7e2998572854b07dc83242a38626191c2d2862c8487077c0f081e30ff5087e01c848b04a2434a0e8c0e3142e393a0afc15f0ca2192c4e9415f933619244cf411f9dde1394780410b88022c2c068cf6508ce12e41dc83fd01a23c32076cd791389031e7838e368117174c1a4403f86fe15c201dc205001a3dac01d803f23c101c616c8ada808b2d0c288850e800f001c1268249051a0a1c02280c702be042c076800f183a2b7c08f8242800f0934124828d050e0114063815f021603b4007807104a2001c045811f109e22dc24982b915ba2b3c16c897c823f0934128824902160a341438045001e14bc87785d1214638e415182a5246a3fcc8c381d10396149c1c4408b82be087c00780852322047c8a48d9301162af416f421f988230fc2638c0b0afe2f7c200859b09ae1e72003c24d04920a341438045018e057c08580ed052609442ff832b0b7e16c491a906d08020bac20085ff043e302c61f8c411c72131c7a2800718610bae00782ea865717fc1268249051a0a1c02280c702be042c076800f00e20b8419588b7068e124c576432b80e20a34143804505c20934124810b01da003c128808505bd0b8655e916912d106fe91988c2818f349c063917882bf024c46b872481db057c19484b303964822022c24d1b6a0112074cc850c0a3202022c1bf050e0a3408580710492094412680e921de38e43ee90bb008a0b840768c1c85c30944126824900e2042c1468287037e03a443687b681db2f746168c09183e309c20590f481d3003c07483a7183a2b7c6178bdd185a302487a8401023e03b47dc824281d3003c04280e903420e7c17080110ad6371c3db8e2505bd03a610f87dd217603a43db85d7059e473428d8f850e65087e1958401043d0cae0078267061a31441218c3e85d722dc2498266837f0a1c146810b0492094412681ab23a235dc0df809f095506fe1d381bf130d057e1958303050e18c4838410b851a0a1c1268f2d00e20924128810b022e046c0af8abd10f613f443084cd1586379417588cf012e09241268077008a379c1c242eb837e0baa0afc0710216045c1248251059e47348a9851b02bd042e2eb810a85d730246178bdd185a309c2638fd485bf2b8460e8c3d1882089c2e3893d1242206c68886511d0e3a144808e21126904ee0d080ab0275042e2988249049a379c72f8dbd05be26bc796811702360e248c3886104be042c47a8ddf05d6248432d90cd044e2f22175c54f037e0bac45a454f928224547d2895882170ffc6058c1d177e0a544864071851a0a1c03882510a9e3cbc744852f1dbe379c153810b1ed638c22a7c0710492045c087854f09b6385471d8f6b1ce1153e038811b051a38dc29882a680e301c4146800f023a235c71b82a680e3003c146824904a2025c7b580710a9e0a9c71c90aa8a9f38ec73890c10cc215ba298cedf0a5f0a3c52985310a5e153a298c0850a5e28241248a531476290451a90f504a22942297ce390c6a223a255cbb5194e32843028ca4887b12b42558227146109ae2f4826b1dad10360128fd087b7198471a4311820a06d670b8f4482df07ac0da81b91b8201cc0b7835a858b132c2cd42bf828a37b20ddc17b1bb906760ce82b9057e25ea0cec889057622020b8cd831a7904ee74087b880af0b140b882eb0376222c30d840d07b60b140b882eb00ae19540dd888b00b22614174819d0c361034415865703e604ec81241718376186c20682e911060c444c2817105a221b20b8c1bb1106186c2068311130a0b440b843118b7e1954787831087b7195c418431192e61a2c2df89730376220c02c88250caa260c30d840d1f7619044bf41bb862204f4162861b081a0ba487283db143a0b54329805705d60fac0dd852f00723e146d1831d001a))))) (q (q (q (ReplayFast.packedGroup 6 0x121dcc23119290d0e1418c1b026a181c00283431916108c1dc833b16b50ee66458c1b0c0e09242718bec875306a403b84671eca03441dc84b908d10d0e1418c0d0506306c00283ed026b0a0c1448c0a81d30a0c60d8081011e0014144861f026a320c57980e9075104d61418005011e020460d81350512023c30f8283183602040028343193a2bf430383a98b8a05144ea82d111410d0e1418c1b0512023c30f8081000a0a3421086090322270c47791bf1e0622840a28adc826b326c64f8aff0842051420a86a30d4e1e0409a42bf8506306c040808f000a0a2415f861f07c60ea41de8e3707ee181c1a18c9b07df064478388ee86870a0c15f8c150506306c1448005011e020415f83e307ee181c1f7834315f10fde30f8c1b190631f4074855b0b8a274c7cf89d487df0a24047861f0ab615c44e943bd983632246458c7b190e1084304855b13a604dc4e143a9898e0ea464d83bd19050ea62118027098e0d2c38b878907de31f407483a887df108c01384c706961c5c3c48607077a0ea464943e3993e32145808c9d0687182421085c5028a165c70b8414857f0a0c60d8081011e00141a182bf191a327c580839fa1a2130c00f839f192d0afe1418c1b098e0d0c040800505120f8c63d8c8315e643442e2801f057e0e921f1c2831836001420d828901020d0c1f784c70c0e0fdc57f8af50ab61714868859707162bec3ec87990f36039c7c487410cda2ab41f184f1049210dc2688eed15950fde1418c1b000a0204118838d0506434460943ef990e31f457c90d1046232421f6c60721c50fa66c680770a2a025a1a1c34301020e321d4c55b07510ef630384231bb21c5c3b2819109010eee20d8145003e0e121d7ca6b20250c460a28310842714140358da91d5e445a0c0c4c308360604109406f85b201bc11b43a9a2be248a0c7c18f032206345b8418f96d2063c67243a598fe21d4584439f8b8a0afa0e2cce31a12181c683418b8afe38ca0bccb5515e231ac0c681450c1905561d78b1e81171324045414f8f0a04d63d0810d8c0e131c88640fd99a2171466940df8e9a1162040c289051a037c040800f02aa0ef2040c081011e037c1448253001e01740a7849d177a122c71b837507020a0c146818b21fa006c09a810d03a603f4868861f0d8e0114477410d831605548708f0d02f6015c28640df8102122c1bf828905060a34007814f02aa017406f853f0c6a409206fce0902de006c868810c8103023c002828905060a340bc8081073e122c8a9800f01be068c0b740df8916454c00790bd177a17d406f810d00ba3fba06fc48b22a6060c03b8ff708ce12e46c683a5001e017409b801b22d2037c0e2847104e90e9612e83f6873f05e40408365811e32aa040c2890506003c7c88577010216cc52b814f02aa1f9c0578ee91fb50cee01784af08d50cce0c6802301ca15fc16c8da502110b160728023031a3d3c76d810884c743d41aa8cf28427171418841c586ca30c20bcc28d217a003c0aa813d093a023c0028289050605e40c981c505ae0ef402b41c590ca25840e28b5518c231e40c6806b099210320e2cfa91832303c303852c832731046058a731861062e18c818a82f3003c0aa814f093a122c047800505120a0c146824902f214fc18c819282f342f4007813d030604146a2871702f21c3c1b241938a7e062e02b8a4080c3122c0304179801e310460591571861047e128806482170fa47fc408f8512023a002c289000a023e12880390b1a1592032c5650071004620b9140800b00141468b9a800b0a345ce84b10c0e0ccc0028011082e00be263859b1c3a370a008c28d00222cca002c333058a00441468b9d0962181c1418005166e2cd410d8b31005e0dc41bf85771c6e2ce455483ad06fa1004016833b167900be002828d00222cdc5ce84b105062cd410d806516610016162828d173a12c41448283000a2d1c047802f17661f9425e81c4805f0a34144851d09622e743038011000a023c0178283173e0ccc162832b0f3234bc3a08f4f16f214640408ff71f222ebc585919c811f0e041bf8333058a0a345ce84b10c0e131c71b84010b361e743c08043095226945bf855b1709001614680051575019602182c4800b0a340858005171900be0dc861f0d4a00bc21a88f6800b0ccc008828d173a12c430384c70a3a0a2410d800506e238dc200859b0f321d040328b7b1fb22e0486881b90c3e2eec5c14065851a2e7426383330962181c71b84010b361e643a082c505120a0c0408f910b6612f422f8a89172a0fb41f782131bf1010e28c8042800b0a345ce84b104360ccc1628607098e38dc200859b0f321e843ce80dd0d1e1e0429484a909fe1404281804316fe02ec6b1808f0ab61574002806300ca019c0c58193170a3f741d48b8306e610b44f084891395010e71b828905060a3404085771f2216cc25e811f0a9a06dc7808179008614ac1314333851a2e74141857f170d0b16008828d173a12c430384c705060b1419984af0afe14a459a8b9f0f0a009438c903486670a3400882c5173a12c430384c70666166c3d0879d0e321e0429485051676370c5d64333851a0b145c6828d0a4d07165cf81c516f10b161468b9d0962181c085857f058a14145ce84c71c6e10042cd879d0f0214a2162c28d1721086e7b690f482170a341418b868023) (q (ReplayFast.packedGroup 6 0x7c23a84210c0a187c1c2893113a6013c763883e82170a2461e8003003221d400240cd828a0e12052cfa31fb101c61d28cde8087131c00c80050006007c021841b0af1010e04080430a0e0294038838b098e18141c680190afe0014001801f01ca080c1448e37080238cc08482930d3e1a9c3d08f451a32042c3b683391ee203348688cde8217007c07281090d4e1e842bf8e33028a3dc45e9802b04121372038c2890086141c26380190afe0014001801f01ca080c0388e3706e610042bc81090c0a1a7c35186a70f021e847a285bf02161db426684fd0aa2356a085c3350672333c8688ccc81d343447ec8cd480e301c41448c30814b010c117850700e2131c00c857f000a000c00f80e504060a2414680e906fa0ddc5d58cbf014a38cc084833505261a7c3b684b5099a2f3c27e8567076103a626380050006007c00c80e5051203a471b8371080215e408486050d3e1a9c3d08f450e823dc406680fd21a23f6466f40e980e20064002808105120a340c08cc6814b16fc5d5831080e3131c00285f70005010e00280030086131c0028003003e0064072828900e215e408486050d3e1a9c3a087a1014a3dc4074824917ea2fdc868837317e63f645f840e996ca2d9c868837316c63f645af40a585122d741248bee80e3106c0024043898e17da001c0190102023c002828900062cbc586857f008601c456c82d920261ba406e87470e321e646a68b151c6e43442008b231fb23d7458c8373165501c6144808f0102000c586800505060a3407484ab1c6e02942008071165503a60c68249156d02960218019011e02040018b2f0afe0a24586800521a209245918ab71f2e385c7ae407180860a24047808100062c34002801901ca0a0c1468249156e008c0c6810909561a7c86883730e822c8c7ec8b1880870a24047808100062c345978005051a187c59381910c12010c12482be80870a240478081161a2cbc00c800501162b62001c08105122b8400c8081011e0014144828d0086000c2bf84c70c0e034403880a5156206340a785d908422b4458985fb04262c3a052c60721a2187c55782be80e3001400180190afe181c0688043010201c40c181910492029471b90d1080243d456b40a5814a2c4a068c0270846042a052c24914862b4487a835508022c3c0688467014901c6001860700320204002876900e20924568808b85b20eba038c081011e0a241418e370492100413340038086001400c80e50102023c144828d011601c40748e3721a209242008b2915b6064430582f30df21bfc69786a7046e000c08440e9962e1324074818303222ca41248adb1bb21c4438a8d2f0f023dec58f846707d103a658b84c901ca106413a408b9572063409a90d1162e022c0748ada826b187c594810d8372184a074c4c9083e1384594806b0bf62c7a038c019010201c2021c0810032001402180e91c6e10040868135098e43d40a7815504922b3a0aac0811555053e011818d0af104d60408af0821b010c0748e370802020414187d9000a00640728607165a2c94260810d04e21ba437386e50d4e1d1c3c0866d1fb22a247a58b1b08be0dc4590855b026a060c0c68ab91f1a0fa458f4135886e38dc2008005003203940408109020a008c2298ab909e209242688eed159904363038e370802001400c80e501020b641778adb04922ae401181090d3e1a8c3a087811fb22a2458d845f06e23e445908f8d163d03a604082830fb2001400c80e5011e0a342388abf01d2181c58b8027069609d438882ef202903a6040828d157e0a0c3ec8005003203940748b17164a009c1a587110e2a03743a0878104e22a2416c845f15b640147c88b1e81d302041468abf05061f6400c80e90009010e04082830fb20064002828d00862afc09a8607021904d6002801901ca020458b802709920d2c13a8711031a037455c827100e30924038410d898e03a687a859b0f421c646a68b1115a23e241248ab080870dcc1be80430c0e03a2021ce370802020414187d9000a00640728b2516422c6c7ec8f7d08721d243a18acd0dd61c7c26d826f04e20a4c16c821d15b600a4021815506b103a671b840101020a0c3ec8019000a131c10d859b0f321e743a0878101d23e247ec8ab304922b4a074c08115aa34fc0218b1c80330204047800505120a0c60d80e9026a0434579836b029e38dc1b9837d08022bdc0c490d115f61f6400c418986d62bcc30f83ef15f9053e60d8d4315e9043600281350506023c144828d021a302c0a782491836051411881888003007c35386830001062660d86071c6e10042638c1317b64344186841509ae1a8a0a7ce370802007c60d84c70c0e06246a483430b6a053a1a1cb5721a2187c15fc1b911dd06260c8818d16b243441188b56821b04341418c0c821b0a0c1448005003e302c1418c1b000a108c09a84c706961c543c087170f12043209ac08f05063062074c28318360204047800501d204d464f8b01073e323421187bd0e2e1d442e2814508b904d609a80e9057e0a0c60d8081000a0d0c71b90d106e210040c48afb0fb22bdc00cc0e71ef210e400c4189868638dc20082bf06e203a48688283183604d430383c7000a007c1dc83bd14ba296c64785c5028a00b42cb87990f4219a435386831e9a3e2c8c5810500a210fc0c4818d07f50ef61418c1b0462) (ReplayFast.packedGroup 6 0x3dac139807321b6344c0dd80711d9a18e446283ab08690346050800f00b200e406840d5822e198a068c0a100020ffc0078f2d00ba015c066c00d00b207ac3318007029a3a3403c8252819301740bd40b98142003c09e8245110902b60c18096814b17cc05040a38c0e0cea050c0a30142089c1108bc881472b24576822301430004866409d80020a42047c5411e0202b2045c4790bc605a40f1870b0d6e1c040cb81991cd2118c0738ed481030bfc1fc4071919e24e44b58ee512a9018e11c813a80a30a3c0008ebf01de028405180c903ae073402c8329022609240d082a100a2027c60e4051839a0ca402b4041848632c4020400d801a000451e400d80a20aac0068a4f00c60aac7a340638702271c485400d80c628ec1438a1b1eb62934006822309a2294c2e3857d081e1662031c00d041a294a028c05100e228d418e8319146e29245208a4300c614bc502802500d602040c1808d0d221e1c1258a510a0a36a4529408194820c6418b805680c7290418c831700ae09240ea405180e20c64040806314822944128805080c702042978a5100c600e2040c22f00e21474040852f04a5020600080711436290451e808114763d6c5048a4d1f12294a040ca41001a0c6418d82d9052a255a038c28f050a290c00082b680c7122c06a4051862e0ba40ea80568087007c426402989b6236a00cc651244500160a18fc6800731241df4001800a006407280030002010c040802905de3e1c80940298052022c02180050006007c00c80e5011e02940318cef028a106c4c58d1b1f521a84149809d0cfa34645b58bd500e200ac67a80bb00a1018e052808b00c6023c1b98c58814b00a40458063011e02941be8c4c814b000c0168005028a022c0218001000a000c00f801901ca023c081869f0d42037433e901300a20b646348be9017609245a940818116010c00080050032023c05283af05b22fa405c8001014a38dc20080050006007c00c80e502121a8c37d82f5063e010c0c582930d4e1e842cb85bf05aa0ebc16b8081051209247598056814b02e471b840100c60dcc04580430002000c002801901ca023c144818d019a09240c78b6d21a2262c0528b6e819b00140008191011e0064001804300c6022c05c83731c6e100400f80e5028a262c7d4869f05b21d045fd8c031fb243445ff40b9811e00a4626808b800a00640018043098e000430383ba80df181c0454063800a000c021801910ea000402180630c0e00642bf800501a201bc625409d8002006404782d904922fe2038c005000206340218003003e00640728203011e0ccc0c5810917f20a4c6a28f671a3233cc5ea833700d600ac337406f800a00640218063098e38dc2008003003e000430380cc80c7010c0028003003221d40478c74808700140018145008600a4000801f003203940318c4f1c6e0dcc20081070d3e1a8469780dd0cfa01bc62d8beb14de0b64283823304da095410382931a662f2a037c37d000a0004040824902f1018e0148043189e00140018145000202040318179000a00640728003003e38dc20081070d461e0434f80dd0002023c144824918ee13046358beb0ab60b6428382710a46160402290d118dd018e002801901ca000c0a2801f1c6e10040838001078e0dc4031824918ee316c350867d0d3e03743348d2f1f1629bc5f582d90a0e01bc038406386e2001400c80e50006051400f8e370802041c34f86690002080c0478289051a2d540318c7718b60cd40168f8b0cce0eb4035857718c101c6119809d04d9018e0728145003e38dc20081070d3e19a40c682c517fa301c74b8c0121a2187c0868c048087023c63c4029800a000c00c80e5011e0a340148bb9028a3f12014c4c90006001400c80e5028a106443e4001851231041448001000a0a0c05c8192800300140018019011e0a24000802910ea33a2014c0011c6e100401480050006007c00c80e50102023c1448283098e05144c588751a360e1434f86a10d4e0a4c30281c50e8219f43d090d11e8a01c47ec80fd06e234641088bd301764872000c029000a000c00c808f0512010c263837d06e638dc200801f01ca05144c58001070a1a7c05d86050e82332c0748cd680870df466d814501760002014c08f051230fc0018005028a042c014837d0086060c2638019000a000c00f80e505120a340a7815506ee0374807829306fa007c0728203026a037c031415581ca16fc5d581b5020d037e00f80df0d022eac7ba414f8d3e2eac083413594e62d7206fc0b31d8e2af45e8805080c7025c7b5806300ee44940d38bd10ccd00a6085804303060014001801f00320394101828900522d8405c80df1c6e0dcc0008401199602cc0838335005a025c34f80630ccd037e00c8005051229cc66040b98006051400240298512042c021800300320014014814514e636ac2ae8555098e007c0728e37000210040f080b91f520e140838d1b02ce1804350842d01bd00a61448043098e0014001801f003203940478135005207840a28a731b5638dc2008fa9070a041c0b3917d0c021a8c35987810dea356c16e4029800a000c0a28289000a006407280030216131c00f8081051a00045d581070d3e1a9c06e87a1201e3d1414985bf0c2a2f5a000c01f01ca38dc1b98401020e000435086e90cfa403c0288293005244945e84135898e))) (q (ReplayFast.packedGroup 6 0x28c0dc8a15142200ee2dc847c801b292c52a81c1022600ec510841b001a033c4fa814500b2126c24b83d3114a120c451400d94aa044c01d8a21083600340dc8a87038209241268097147229d403b803d04c6181c3978a590f12165c2e49150807b01dc03a81d8807700ec0e08349217500ee52a81b902262a1c2638a7f03760f843a087990076355453a403b849a0702006c11314aa06e454384c70382125c0d581af144229d420d8607001a29fc19e83e4801b044c52a81c1035e29d40d58a2103722a1c0c18249147201bc52c8093012a068c0d48a4b001a03ec53d801b073a00ec01e872b146629e438f80308227075c0e08a550932105c1018059022642ec0d889fb07c21d0c3a684570b920a344f941b1804208446ea8149051a29b2089c05903c629540d8811313f207ac51241b18042009c4f441139d8e295420b8499036237547fc87170ea2115c2e4821d03d6084c5148a1f02263d92101c1d70382086c0f1820313f21f7410ec9e914aa105c01381b113fe292c24c8d4d1baa1c5c4fd875108ce3d9422b8d8d0b9227cc1e781128407292c52a8021201207ac3888dd50cd205ac101821d144a297c514421d8fba17e20f1ca55082e06e44f7802103d6078c6ea9146843729540eb813d13de084620b84991f7a4022101ca8b0fba288a0ebca4b0382033c00381d714aa105c5258379144644f41c18a2c83af295420b8a4b0382033c0dc80ff004e37540d88383154a2a7c0f18a97001a454a0e0c0a314aa282c0e08a03004e108c0d88a1303d6075c4f341eb884612648a2900883c73f241ca41d78706292a0e0c0a30382283c05181d7051e281a0ebca5508160f843a08799014606e450a84c71aa90706213828f14aa028c0dc8a15140e181c24b8209137a18744e141ad8916001a051c1ad14aa06e454e81e31532028c54d860503ae29f40f59135038107ae210860506de1d943c187670f421efc42f40a3835a29540dc8a9d098e12640f58a7d004a105c1a587170ea2080c22b84410b92028c534828d0381080e20b849908ae17241448a6883d7078c8688a9883c7126420383e10e861d3422b85c9000229a2018c49b093200c20d6c1b9035a078c543802503d62a4c0dc8a55082e07747fc8aa50e220e0c334821083c706e452a849906e20df41bf8a93154a28042618353000229c20d6ca55093206b41b8837d06fe3db40ed82030b8a115c3a5874f0cd21d8c1ab847d03c5080e24d8499152227fc01683590e461d4489a821283b7126c24c82030e46086c0ed8a90843712642e2835708ae44fc546420389321d143a883e108ae171454f41e3a1a22a3a0d6ca550936126410d838306ee078c4fa8a79005a0d6439387230e421b643a8872d073229ec10184010836101c2098e99144229fc540909f0c2237c42fd8a59097228e47a78ff710b229d40d6906c8407126422b84590b920514531828d1441078e52a81e3082e080a10dca5504362a0c0f1915b04070f34101421b94aa291401281dc842712645168f0b227508460b58a008407126c24b8499136626d41f389b083d7078c52a84cb072e00940dc849b092e0ddc1048ff904061c5c5528a970eca11f41db81eb1545082620b8a548407295401281b083d7119c4da41e394aa00946ea81b9154236b4388866903c62a341bb81dd153d078e1ab816b153e0e0c4fd41dd882e06c20edc359005a27fa0ecca39073a29ea0d8c4990361075e24b8dbb083a437a0eac5c7038b132c7fc8d8f0e2612b43bc41bb880e29fa0dcc1a1007106d67fc8d6106ad06c62ce8ff8834f1d9c23f41a187ae292a0b5c49b093205aa0ccc4930f75064e1288c68819b0c2406641539b4e41f47f140cd822e064c02e80590072054c06641938002198a0c8c1e921b104b67c88bb0822f045c732812d1b8207ac1848cfb0361063e098902b1b0d062e71b838883130f442a0866105bd0606274803482f70bdc3c9417984b2362c00c415582ce0b6a0a7cb9d0b8e2e6209dc80911c60f24475400d801a0ea203dc00d00f501e60068078826b00340ec4113801a145a086c00d243d042e00691fc807b003401e4109801a3b2a081c00d21f903f60068dae81d7003407540ef801a0772074c48b1be5039e77c83e708dd03965d1904f12c9037e856800100b23c4c5d140dd8c6e35ca068c88b009e246205cc1e103c6222c02c882a814b078c18785e50dee11ec88a8ab5052e1ae2050c45310a500fe0ed83f3089100d6000800d0142003c0fb803500ba32a412f823b243d00d6050800f000200d401f82f703ee142c1bf90251a260d6a038c11b1bf900fe0008e5f00020294273803f0142003c01a8071050a21842eb849d06ea01640fb90250a1618cc172827f12a50296050837f006900fe0508035014a00fa038c03501420dfc00083ff014200d424e8e371e0e015a01ac035051e000401a8285017100d600080a1001e01641ff80d1006a001c79685d71cbe198c24f9058806b000406880a1001e0ffc0388f2d0bae397c24f80d5006901c600080a1001e175c72f807101be02e2038c00f1e5a0a1c03840d181a2028400780dd050e037e7b0805d244103760008e5f0bae037406880a1001e3cb405c8071a17a09cc0388433049e016401c825281bb0344050800f00b20de40008f2d000e092405c8fb10bae397c33190bd012e) (q (ReplayFast.packedGroup 6 0x16ec8f48241106642ac28d854909060e3c4508e6b1135030676387fd03d216fc18f8ba314c21c0c6c4886300720f54330856d1f3623f429a88950f7614ec102887920e6402a057c4832155028602781df0e0e1c2c357869b01ce0e6c3f8408d890e03f203ec0af00fa239c050904b1176030403e88e7015e16fc47588df08a6113c42988e500b20cfc40488ef20f623647dd88e3079a44b423a8483011a178c47440c1815e01f447380a1025a06c4057407d8182034c429813100fa0b3470940d3818206ac05740c18182034c00740c18182236405780d310a60af4327813b1fce0c9c38386cd117604d4274822c826b030409a8dd1039642ac1ea838d00723e6c86884488277030406988531012013c45d413591b203040698fe7015e193c42982bd064e1c243c8870b0e76202412e88e3013610dc3e587cd11d604ec09a85370ac239b47dd8fe30322141427584ed06a23d340358ef30e421c7c466872d0ede179c0cf40c180b2214c76388eb015e16fc72285db0cca23bc06088d8815f23b40d788bb1ba207f446c84fb07aa02bc4298ec71012079415c81b511c606e446381bb11de192c19387031b1214ec46682c7123506ee27d8a27242106e61ea84fb07b506d627d910e835f23b4057885311d625d446c830f0ca2079c45d82b905d61c1c38587030d5e1b3434d8701215a20240278135079a097488388e708ea049c0a5845111ca123424188ef007223a42f181af036a231c04c8efd001e2bbc05880cf004605b436b41b59a7205d41c7820508c208ac21d855700dd06be02789030eba070c4638ebb08c904d640488eb0ca2238c09d8bb6815f02bc096d07b11b102be057904b026a239c475865100b220240f488bb21d60f1c29b82cb119a0ab485887c9176e1c1c1129026815f06bc471408d811a214c02c880903d20c7c06988e70b460c3c32681f7036242c4381870500de1e7c29a85390a6e231c47180af079a0f040da912d2092239408d84831ca204b20dac2e900ae08e44ae8bb0818323b4046c2bd0c9217fc0dd81b503ce42c4385873b0d36154421b825d11c606e4404813b1fc6026c71f80c1176e01ac0258f4d1db202320dcc48b1c8a07ec1eb81b88377079c15e90b10e121e442ff845311ce097447185371f76349440483c7091639140fd81b9952a3a0c06b906f0c6200fe01f8e48835706ac0dac45311cd06ae33288bb1c8a410c12e880911d618a447140d391b2034c476914b0269034e0d588d880fb46d406988ed00ba016409881b51c06291c16490a106f20dec09d807c81a707d416980d31ce906d645d8161070600d20d5d04b035606c615d88ba835706c4801804700b220240d5825d11c506c612e8059101223ac1558da70e121e44471813b1a7a22ea09ac059101223ac2d78bd906a207dc8758135078e231c0d785390132238c0d883b2826b2f641a885af00b2202447581f721d604d44718fe30363063c39e82ab0c8504d6370865d03ee37145ec854d026a3f7a0d7c65d106106ae0f4809b03562edc6b287ed0c4a1a4c47687351d622f620d5c3ad0166412c09d40178392005a06ac30901a906a6633822715d1069e3278190834b178c0b541a3996632b458284091749029656f8c2717121024610400d801a02920d0c00d0545067e00686d282df00341b3416b801a36620adc00d1e79044e00686ba81fb003435e40f1801a1b02073c00d038d033e0068676815b003435f40a3801a1dd2037c00d0ee100f61e689b08077056c318862f01cd00c6262834a801b003471b80a3006200ec501800d149629542008371141a44f40378a130702279a018c00d1eda003471b800d007a10940568031001a292c1b88a551f321d343cd85c50ea21dec89e81b9151e2a4c2c98001087a299a018ca55001a00f421280ad227a17140188a4b0372295424b89f7151e2a4c0678605226e2a2c8a985970306069c3d040ad8076292c006837d145a0dc4548806f06fe27fa037c499028a34a40b5403d807a011c0068a4b06fa29541b881da807b292c006803d06fe27ea01eca4b001a29541f087410f320dfc52a857d00760034525837d13fe3d744f4403b949600341bf837d14aa0dc471b84010852076a018c00d06e2292a006ca55001a00c48a782090063003401e8031004201bc0d08007001a00f4018802114aa07ac0dc8a55145600ec517403d8342003405181b914aa125c5058a871502181489b8a7b00ee00f43b080ac807b028c5058a5503722a1c0068a81226e29ec03b86050342125c01e80ad815a11fa01ec0a3141606843b387a1000e29543348a4b03722a1c0068a81226e29ec30280310936125c510803d14f20edc21a89d70256276201ec49b093200b41af40318342003452580a30372295424b81a314162a1c54089f50c0a044c89b8a7b06f2454c53c8183007a11fc3b08669006228cc6f9824d02dd00f624b8183033e069423f80fd0ec21c743a0803d07c203c453f41138346003408941a394aa105c0d481a1001a068c4fe81ab000e28aa0d5c00d149629540138379151e06d41c18aa28347292c0dc8a550346009c01d8a010356295401381dc834706840d481b90346001c51741ab87062a920d1ca550996068a0d4ca550996003405181b9142a284420e81a388fa1d9438b83448227453c52a403b899600ea037ca550996) (ReplayFast.packedGroup 6 0xdf409c40a5878e0294058816119323bdc5d18e371c722e241c0811f014a111c07b8adf028a023a08fc373016338dc09c811f093e44b4066807d066202c400880a50856120c6fe8e5f139e048441e899d13aa178405b8aa6823f003c10f8139014a38dc72f889f0a9226244ea842b051e0112058ce5f0272122c06b8059043e029444f89891c7202c408f413986fe029472f813902ba0bea09cce3708563bd471b842b1cbe029410f811b023f2e8c877910113a902c6003828f03f1029605885d706e60e048a690eb02c238e471b842501ce0292088c4c5022103be6168adf183e308c28287d081cf2e8c8ea809e81830d1c12f407f89ee12fa03dcc49003601fc1e04061836e018403d87d6815f07a403a407f80fe03ba041cd1914ca40ba03ac64b064a183a032c139003631241b6842f0789010e00083810bae010a02ac11b00c1010e1c08ca306fe0e042f9857106fe0e042f990f113a100e60e6912a803f16dc041401198d6004402a8c44802300445c9803915d2007c0218bc7000230940a38065186e0a1460888751a36319c1498247027501960088b9300722ba40008c25028e17240738c6500ca02bc63440658002004486880c10006019202ac0111726000461281470b92106c2658a731c52387c6088285186e181c0c68193169500e60218bc700222e4c0008c25028e172420d8039188a1e8c2658a731c52353470f829318221c6c1428679186e0bc4160403980862f1c01b8011000203a48cf805917260e041ba8c670072314c6348055186e0a141238c111b6e0d1a02ac0111726000461281470b92106c073860718ca165c3d0875308b601d2021c0111726000461281470b92106c102804315d201540138c450702319c01a8d3b09a230441428c3701ce319486888cb18c501560218ae9040a000461285c900222e4c8e98c11050a30dc02a8035070217cc08f8c4480ab00445c98001184a051c2e491d318220a1461b80e718ca106c02a81051ebe06346318b4b21a23114128811fa33631a202ac0111726000461285c900862ba43508d450cda1c5c6a68d21188a0e04633404380222e4c0008c25028e172420d801f005608848e98c11050a30dc02a86f10f420b0c2cb82f1008501560088b93003e000461281470d06014a008c01115d2068c633814d051a30940d4814918d6047c634828f050e30dc60886070afe0cac3d0868300aa02cc003815083470534146828f0006054671b8c6b023e31a461b8607050e00445748c2502920534215861f1046475c176885c829b047c6348c6b098e00445748c452306402438b8789051a30942e48f45034500460088c6718d6171408f8c6909820a3c1438c371822181c2bf85950f3234bc0d68b4b1e9e2f8c03cc00f021e05440a6807906b50046146848b070231ac6128007050e31142e48b4b002230420d1c287182104467d38ecf006101ee03d811081b3083c06c419f9116228485c889a82af222c45087b31135055680081cb1c0a123432b821f0c2d00ee241803a81cf106c20a8609056903065c98c2518ce2ba463583cb18c502c61be85d68123055c1324073902209ec07340039c6e000400190ad00063c4c048837d070241bc02c8ec706e645a455e881320421edc724920117120944126809d01f60552001c381000638dc08d800102b9000e71b800100e614cc1be90ed049a13dc27d8003231e001c124809d016201dc4a282770f6e3092058c09701823092057c23100eb4344631407380060e041be8073157a2ba45e38001000e30944c4822110c501ce1be8f07012e01cc03a8f8122a600e4126914d0cba38e404e80af211a3a9414085b720a502be25c80011bad000e001838106e60df405880af1692111c01c80f3229a38e486891ed0002068a057c24d00060dcc1be84fb0a6602ba058c24d00060dcc1be851d033e13ec057d1e7010a058453b8447015e19846b381af0356026c5d190d501ee023c027916d0161023e047889e835f06bc0d884530fea200c3fd8aa70ffd06c64058845105a2a9c42141af909220bc4068aa7108d06ae0d781ab10aa22a44468aa7114906be4ee89a111e22a9c4ed41ab88a6278c4d18ef111e610444ef419f86e60df404281610a923c1c2239153012e01cc07984f9086201f40bb8839154e0a6c41f40f3920e03cc1e4883682770ec426f8543059d000e0cf813b06e60df418491531f02000a0cfc13b06fa0dcc003809d04fa0d3c783915282ab30bc6168adf183a08c4613413b86fa0dcc8ac84d51d8e13f409ac6330c7a00042ea413180f232e2096c6610a66470a07ec53b0d960aca073c81b105e0ab441040dd840e1eec3158298802315fc00840d389f613d471182190069030615584fb03de2e8a047c3d50cc2023c737807c811f19841ea8ec70072359c43980c10cc20f5476380391ace21cc3fe81e90b7e0c7c5d18a610e06362438587010e0e1b3404780d31106059c0c1831f00ae13a476387fd03d216fc5d18a610e061bd438386cd10c60c3c04c80cf024208a4103887901ba167c31382a904d2055206ec4e91d8e1ff40f48a610e061bd438387a50c9e0f542e690ab08ea471488a80891a36106c79088970a922282047c873040a40bc0478dff1129034e27485bf1746218c0698879040e08a2069c6611d8e13dc06e85bf00720f5483991b30c7a)))) (q (q (ReplayFast.packedGroup 6 0x6b620b845c83572bc45e58221051a30ba0d4c2d10bae0e0487c8e3683470f5c00841a18916434a0cfcb05197626ac0ba4193985e308c60f8c2d168a131c2c4418993120062010c0210695042e00c810100f904260008c2c80b336fc170405580d219cc7fe401b801e0e040008e370036016402e80550212010c1a3812f1bf9010e2eb80351cbe24ba00dc00f00f20174000919f002e091c06a8f2d00860e0424f8dfd003607dc097823b047e042c01a88b68073128401c84a28303173c3d48a6082df13240c641618a6e361473640fd83ca03f2098c3731e6d04362d88d3281fb026467840d385560352065c3d5012b198427d8f9c80ff0f246b2403d924e00f403f80cb1b02265402c883521d60b2c1e38963055a0252065c07f007a249c007801913d6197483f821f215a265441a82b915be02541e391a500fa0b1c4b180d3024a26fc06c83c9014226c404c83f11291025600883d5079a21ac4df407f807a249c03f8019009e42b441a407f807a249c02c8d81106a26540f4865d209620c487582cb137e26c41e389630a6e0ab485887c90e0e08940c086ef1a323c745ec89ba802701641688012807f0b442eb403d807e00441ea803c807f00f41e3810d007a00fc1e38ec7106a02544d8904b124e006402782df0a86252429e84e900fe03f44b184a702de24da04ac189007b00f41e3803f204a00fc49389c1003226fc22989bb012a09744d840958c52391441a403d807a00441eb83cd0b7900f601f803d0d92265201ec059106a00444df80cb03263eec01e403f807e198406589bf124e19944ca816100322d3c29b8131136100fe330863113820f1c332865702c2003c00c8453137626fc493825d136218a441a8a950aca07ec8378e83012a00fa0b0c1610cae270a0b0c9bf132a064c02c883501963eec4d886311382193c0f483270e121e4438387a50e1a0c3c066807d05e204c41e3912d08ea3b844dd85a30b9a028c191855e8147155430080a282630f34008410d843e15c2072c85110b6212a00dc1f702190056007805d03ee005400d80010a1500561c1800f204a18cc318864521d607dc066816106f6122c02384e9002a0b94098801101ca01f42a58177045a02e43674131802a003c26d913922ca04c2084c1d3039a467c0844193924e0aec4e0419187463d020b5c1670bca05aa0c6cdd90e361a440c69117001609d20bacf1102a105be71b829c82af087c2e841518bae24ba076c7e101d9053601d892882933a8c0de8e6a828f1eec7688256827716c41638f2882730e1c001838a820f312c5c68c4f178234ec60640ed891a087c88540e78002175a05cc1df01710146028800681b31944175406780ce0742064c55902dd02ae00080d880270c2c009408f9e0234640ba408b8a4a03246de406380c61b0c13c80ab065e3dda044cea305e23af4403401980320aac19880810033039c03e80191142022c2df90ad0ffa03b4047889b08f20222047c08b020e225c00c88a101ce01f4076888b1d461c2c39d90ad0ffa023c44e848321fe441c0e488951f7638fc274838f06d1022600c88a111163a8c382879f0e161adc178808f113a192444d8157033e178c55381971aba02246f6410780322284073807d01da222c751870b0d6e0bc423d81071136055c0cf840f032d041e00c88a101ce01f423d80ed11163a8c3818d8905e2022c85687fd011e227432481071106179488a841b0641041e047889d05ee3ec47fa813881db41fc045c975011502ce2bb844a8117039c03e801901161004450889f0b2211ec4458ea305e21c0c190819f1b12179444182f7106605fc7fa825d045e21cc74f88948117227c073807d0032228444b814702c2222c751870b0e02022c09d8895016612842518633039207341e083c3071e0d8c73580ed113502ce073807d112e051c0b0808b0276225412e88990ffa0064450888b1d461c2c38086b705e202e423a84831136055c55381691cd23a6c0cb83df01120e6435481068117039c03e80191142225c0b0888b05e23a8c0598a950116120c44d413b875a02e444580191142023c44e87c30f8a1ff45a4813a828f039c03e80191142023c44e87c30f8a0f1c1eb83cd0ffa1cfc44a8537013604ec4458ef508ea120c44d85e302d21cdc1c9839110c61a7469e804d0f2a1e343c887010e761e7c0d084630766163c43c83511de622640a2c3dd068104ee04d85370c920c3c7518bb71f76435c56081910e161c0c27684eb0a3e022439d83b314de19ec33e876d0976168403740e7811e227443190751116039c44b8f071e4a0f5c1e6889f17461ff487d889481cf05140a3813b20ea222c047889d01ce42b48d287fd078e2f32073c147027641d44458863011e227444f84ef01ce1e5a0a3c401011e052444e413b8802023c44e8145028e04ec0a4c537112a0f3412e91a51065051e20083c7234a1fa4047863f1691051683a80808277023c44e840120ea222c43181ed0ffa07a46d38ac10f921c2c44f869b0e7646941e6889501360ecc1a88e371dcd039e0f481ed0ff9020615580e68033087c877847506160c140908ba3011e227444586511ca604ac040807d1136220c02b8019222a1c0c07f86f51aea027209cc22f1b6221ca090c21f06160faa047d043011e087c822408f89f6023c445411f809e2eda052c0a50022) (q (ReplayFast.packedGroup 6 0x1362278928807702544ce803b132e019c48c80650032412c4cd8095133a13bc01d89970b4602040af899f01b60134241912d078e0f344c9809b0a6e058469e838f0f16399c0ad8972809b00ec4cb8095133a168c03280192096266c06d804d079a01844ad8965011e04a44a18c550a720662030c065003201344188633079a07dc097807b00c2394203dc3cd106218cc0db81f708860564054807a809b02044cf89990bc6019400c80cd04c22464825899b012a2674277815f00fa02e401d89970fb6036c4c9817701361a7429b816107ea01341c883930f2a1e34380873b0f3e26441d9858f028902560328019209602040af899f1336033403e80b90076265c06d865d059620c44ad8993062604a42d4809b0a6e0254152899902d2069204ac081133e019400c82cb12b60c4c06d865d1062264c04d803b132e04a4066807d0172412c4cd85370b52057c0b589730dc212540bf82f70165020603280190076265c19f811f0079019601d813d010203dc01d8065132d020603e80db015a264c04d803b132e049c48c804f03ca04f400789eb0102025434b8693017a1abc0678aab0fe209340c38ae0812b036c48c804f027a02b44c981e5007601fc6b2899b078e025407b40bd83ca1a5c34986af019e06143f84081827a0202056c03b132e0f34229899d0cba441c25381cd015a15140088451007a120c6eb81351f2235ec1b240ad81b600ec4cb8453133a0f348d2807d220e049c0f28215071e02f401e80ed0906267c4cc81691cd61d7c0568943017f04ec04740bd8076247a033c44f00790196792805f88a200f201dc05f01b60974779899306a202f44ce803b0032412c4cd8177123205c47f1403b807600f405e80648077017c6a383d91de60d4412e899300ce01f406d803b02aa26644cf89910eb61ce47f1899b215604b4212813722c502f609d805e80cf017c06d80cd03e200640f280671de646941a883c701a242846e889931c7a266a033c0cd00322674033805f1e0e123c40b904680cf115401e406588aa267202fc95b01b6246402f803b1332019c00c80d1013e079409280cb00ca02f405f894301ba1a5c34986ef01e21bd44cf899900fa037c11782391d3a25ca078cf251ae206cc4ce863303a644c478a40dd80ce006448c809f01b6256c092805f007603440f28999017e250c06e83c71aca09744c940dd81b6023c4c9807f0362266a05fc313013202fc06183c71e0e01f40b480f102261b7c37780dc817b256c0338019024a027c48c80db010a02f44a180fd017f1a5c34986ef1b12037205ec05f0076019c06880db0032079404280bd0d26256c48c809f019601940928999062609744c9809b019e05a40b6807d12e607c424782f8817b036c05e80bf01360f1c047899281bf05a44ad831301b61d540678e6b01360e3c4d4899280cb049406d81e500760c4c07f814b0d561ab43588d890dda1ad434c80dd1286019404280bd023a070c03e82610329032e0aa805e80cb036c0f280ff02961aac3aa803b1332267c08e811500fa09846ac81690fde264473580cf12e60f641c7809b213201944c9406780be019c4ce89190236209c023810080cf1b848758dc50b5e109c3f58383104d017e48c806701960b4448c80670196087c155895b062626742d2904b04ba04044cd80df132605dc02384ef1a7a14dc413878f0f1601bc14587a50bba017c0f985688197400c02381b5002a4614080899c80cf00f400c825d1326087c22a899d01b6079404f80d1001e032c4cd81771c7a019c1a884e903150406066807d0172036c825825d13361a744c9406d80da1a1c04c812a8047040409f8023019d04ae0b38165028d014e2838069003a014c236867b0cfe34bc3b685ef04d608da08fc013089e267206fc99b02be1934090899c80cf036c04d899b123204f43148ec101be267434a815f00ce1ad41748e53043e01f40ab812b08ea12344cc8e630079037e00c80df01b60344884899a81bf1f7c06f811f125904d61e381350781055e10f87e12215019e03381571fc1072e14f80fa818f031c60e41c785ee071a033c21f0a8d0036325800c8047008c03340d181a2036a002c423000907262118e28838f196424884be838308f47c241bf83520e22079c28f000e06ba04ac21f012902b618a8099015903ae05282a680f703ac03d405180a203ca0dec051169101060288040800f0144003417780a205da039c05100e5029e02880a6837701442a5410380a2040a0d1c05122a506860288840812f014404b419f80a2205209cc051103904460288802821b014441e40fb80a2212206fc0511075036e028882a81af20fc028c00100a1031e61e822715c1014624583d701ae031c0dd81fb09160f5c721863120de036c28a8e831d7e014425b844901f60272063c21f03760cb424583d7021a0dcc54a8e43018e18bc0d0824901be43447648515214a43dc0cf80350345043624583d701ae122c1eb81388217042c01e41079cbe041c5c48c1f181240646174107a17a041c0868027037a2e72086c035021a2e645e48c7723a6305a086c11103aa2f2a00dc37f003500a655e810d0051066e23d819a83473b1c49681a30ab6015c61e41bd96e62e641068b868377122c1eb824d01ad06e66518150836b412c00741b1843e45820d7c21f04a503960728509037d) (ReplayFast.packedGroup 6 0x1cec386821f004a002c328813903d20c3c47f804f003201d44a383cd04ba0044875894b0ab6253c15d85a300e101d61e48d3d1fc601844a7835109d206fa027c073001600ec09c81e911fe0364027870b0d3601fc47f8139009e00ec15c801b061e254403e894705e20f3412e8ae10022252c1268127155602dc0504073801600ec09c81e911fe033400c80d9009e1c2c34d807f128e0f3412e91a51296114c4a7407181460602017cc09185e15fc20b802e80c314dc6924029811e13e410f803900e200a48348dbd20be04840098f290b5616bc6f28df9088a125403040298006087c143907f00260a3c039802903823ca2039c03b007212f402c809f183a064c17880ee807300041c0803900e305740c4406f9d461c2c38086b705e211ec2f18075032e103c23b402f8c0e00ba036c01b126101a615d916e80cf034c5d14065803622ca02ac2fd00c5014e2e0806e805b026c29b865103d20c3c38587030e121a6c39d879100fe0ecc2b08049099e148428f89f109e6177c3bb806f0cd2169c1ae401d9b4e1c2c39d8e3f0a0a00747dd8153099e00b4260809b0e061bd402a82350f56014c09185e1010d016e3dd802b00d20074036405780122b7a025cea30e1a0bc4328830f08f23a6c03d80ae807f14dc492401b8002006c71b821f00b6012c729801b0616195c2428065060e0fe402b803e80cb450c2f6861880b7006c0258e37090a016c585909f0616027202dc01b0079012e185821f0c3d00de00182528037087c24690ee801300dc00d90bd001200f201fc05b007900de03c80f28013002403c8009048e0274007801b0fc610cc004805d06b603e4081812f00e100260048285043e004c000806501d200dc025919f007d019600d808f020d012e0c880e8807f34dc060863d1d11002600181ae800f1c0c37a870b0d361d7475080531cfd001601f8e5313aa001c0028e5308a6272a003c0cd00310016003803f20ea0334729825d000a00244498111116622a405486511bde2edc1a882b11de621fa002c25d1ca6001c01f806522da012c07d8005012e278c6f78bb706a20abc779897080cb41d4032404b84ba394c00380d71ca600fc8b682bd012a2edc4dc4007807e41d40668e53030601cc10f802513aa00ec00c80d7000e019c0f382bd009e113402589b9012a1c1c381809b02a61f7c00886ef1b12069c27685871d3e114c4e5820b102e3c5c4b34073808e00fc83a8e53019a275401d801901ae001c0f382bd00ce26e404a81531fae1f7a033c3cd04ba3c1c03389ca807f0334729803f0032035c0278930807f03348d283cd078e41d4729803b01ae029400389b9223a2edc27482ab12360e9a006c2ab02ba010c82f8287051e000c6de907b022e00340d589a7007e04840d482e303fe105c487403f919e01cc0468027080e105c561890f1bca0df45a68aeb01760042006d07b055600344b2401380064212006c00d002624c2006d0eb079a249432e800d0972375a006c081007e07dc07a8017001a3ca200bd08d0b0900362d6863d03ee142c06a803b015a14dc2ff86e1007e125423a82cb0cba022c00680ff02fa005c1ad83a108e5022e174808b116d00360568649033e00f403e89051c1600340b181c7122502060fb90eb0b5e063a01fd0f9011e00fa014c081005101660408058815b020449640a9810206f2052c08102bd025e04081ca812b020414d4093810206ea046c08110f501de0409168808b0204831403181022af2013c08109f90086040896c802b02044b7400b81022532004c0811161001e04089d2800b02044f2400384a20934018858b04a2009400380050012006c0008003001600545788c2f18ee050c113815d10c50056303898902ba397c2eb88b280172aec5c48b99029e089c0a84009800a09440128031080209240038009173a181c04a4009800a09440128031049200240058c4f004e10041a687150f021c4469784c917d600546308f7b091e01f200ac48f0345002e1288025000a181c000800b049a09240188015012601dc04080250c0e2f84263800908ea02146218db5133e057c03e90b30da1005604b81830802307c2e485970f421a9c082813d0286003c571400b84a2009400286071a8500260038434800b09440128031049209340038b8b18822f7c28380a5187a000c6188005008a11aa002c081000230745ef80071716100400a8475186228fc0428ae10286131c010800503921c44005800901c2038c6978ffb080a02640f0808c814b13a412680a50036000406381b8814b13a4126858304a2009451f8c41000e2e2c01884011862387c85a8027038a180c256857b0ce203240008703018e175c0868eab093a267204acb8d16ea13241a28d57134901460408132806300f471b800721790096018805115de073c0038c2d16a6006c626802518f2029426585c9012902960288aef0036313420b8c78812b3fe438b878901290146084805118ea089c155817480a30144626810918f2402420b8e1d0062132c2e480959e8a0a1c60c4051806200e671c808106fa00441b9912d0262453401c805080630004018815d17362bbc6168143003100c60078001010200546168b9b0036313420c8027027a31d401885cb0e2e31e43a881ac811f0054040c00107aa06d405280eb071a04b414e407b8b86028a030c4030079))) (q (q (ReplayFast.packedGroup 5 0xb408a8011002500b610f8003168a015c2008025171230ac2608c2f0162307c891818d12ee3022015c001004700240ae821f0026043c008c0b100860e248c680110105001e12a800680170244005401d82f6002a00dc0ab00150066181800a802f3884005401184b6002a007c035000b00146da8301000b0064056803b03ce00740cf800f000a005c72c87090f2216fc05691a50fa61f541e383cd0022249200bc01b00660074007821f00760ba40cf80ad02e6018c80d8ecd0016005c01b82ab115d0016002800f803624c401d8019003a003c03e8023078e024c69c8f01071e0d848a68149125224ac241805e804700ec00c81e7033e00b403e87d50fa602b472c870b0d6e1c0c007830f005635fc01f8049016a008c0cb811912560314489403f807600640f3801d033e02b472c870b0d36030c03f81c3124a022488383cd007a120c05f402b8076006400e819f005a01f432e85bf08ea45343e980ad079a00fc015402d807600b4036400f8036003c498803b005b0bc403e400f803624c403e801d043e002c0cf80ad007600640f38e590e0636246d882010e161adc04c85390cba16fc007802b08ea120c495819702821782015c0ad0faa079c72c84a1220a0f1c0168924801f02b40cf87d5001600ec00c81e71cb21c0c6c48db1004a141c100822f0e161adc0078539007a042c23d808900de066c08c892b00b6244c55d828705cd00760cf8019007624bc056844d0e161c0c34d8d8900560074026804b01250076015804f091e011c00c892f00360954025809300aa0072027c0ad003200ec497802b089a1c0c6c4870b0d36006c7208ff10c5e0f1c1e6804d04aa26b4498801d807602b422687090f221c2c39d869b0e060af40f386f5015a00ec32887d50fa624940198913013614dc71f807f00c21584742815b00d61414276801d0b4239f433a404d843e00ec0058db11d4208bc04291668057006c4988019007624bc03e80ad089a1c243c8865108aa00f40258093124a14dc030802b1256114c0a6404b84ba4352023c92f0032006c22a893a80571c143cf8703061e178c02987f2800f033410f8047004a24bc01d800b033e01b40f480ad005601f43e987d505e2001a015c1e9015a00ac025807c80570f1c896892b0126120c12e804d0079001e04c8651094a3aac2e584c109d63bf40bc91110056001a016c02d1c99004601680608017004447f907f129e002c023d07b0031002e005813908a618a44a5825d128d0046039800b003600ec47f895100fa3a8c38386cd0022011c007808f00ba00d4102821700d20b2c4a740118076006c4a8807300fa3a8c38487910e16) (ReplayFast.packedGroup 3 0xa401c8057183e2f0c2648d0d1dfa00f400a844f0041003e1478009000200a403b803900620a144b4815d0f6e015c5c48c09183e448c6174009801200ac0028035000200440078001060200640588e11071238c48c6801a802346340588388801f039c00880170026003c10280050076019c0728051014e0ae415d80650a72026465a8ea2802f0044009800f043e0aac00187b700a2006c00e9167006e005c002803b01ca029c02082e906160a1415c82bb114e06743288e5b02ce354400f88b30a6e026c38188ad071e0ed2009c0110556008a008c00100ae00440158c2f0162397c60f84170341004610f80010012)) (q (ReplayFast.packedGroup 2 0xe410f8005050e01643db8025183e2d140178c1c800b001c002803b0012000401480310006087c007809d00161edc03380e5134e0ae415d82731bf5002e01c8b890cbe009460f8b4502de3072003c00f000204f40048029043e417c018803b00ee011401386f309b22b0c01b800b045e001c7d28025001a) (ReplayFast.packedGroup 0 0x83310012023c0038009000200a40188003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23577 : (runProg 6 (evenMask 217) (s23577,get4 s23577 0) p23577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h82 h86 h88 h90 h100 h102 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z6023,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2136,(R Z7478 u122 122),Z2136,Z2136⟩,Z3182⟩,⟨⟨(R u65 Z239 65),Z4991,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1287 u81 81),Z6555,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2374 u38 38) u48 48),Z7584,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3355⟩,⟨⟨Z472,(R Z5220 u84 84),Z472,Z472⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6816,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2701 49),(R Z7767 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3613⟩,⟨⟨Z669,(R (R Z5673 u38 38) u102 102),Z669,Z669⟩,⟨(R u100 Z1860 100),Z7076,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u49 Z2932 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4836,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z978,Z6131,Z978,Z978⟩,⟨Z2155,(R (R Z7503 u24 24) u88 88),Z2155,Z2155⟩,(R Z3229 u122 122)⟩,⟨⟨(R u79 Z331 79),(R (R Z5028 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,Z6667,Z1388,Z1388⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z7639,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,Z3413⟩,⟨⟨Z512,(R Z5266 u84 84),Z512,Z512⟩,⟨(R Z1628 u24 24),(R Z6868 u122 122),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2764,Z3645⟩,⟨⟨Z704,Z5726,Z704,Z704⟩,⟨Z1917,Z7108,Z1917,Z1917⟩,(R u63 Z3019 63),Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4887,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),(R (R Z6358 u24 24) u88 88),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2209,(R (R (R Z7521 u24 24) u88 88) u122 122),Z2209,Z2209⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z377 u24 24),(R Z5070 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1417 u26 26),Z6742,(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R u49 Z2542 49),Z7690,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3464⟩,⟨⟨(R u44 Z569 44),Z5452,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6918 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2840 127),Z3697⟩,⟨⟨(R u15 Z730 15),(R (R Z5800 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2027 u111 111),(R (R Z7310 u24 24) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3073,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4926 u84 84),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1177 u88 88),Z6454,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2316,(R (R (R Z7545 u24 24) u88 88) u122 122),Z2316,Z2316⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u1 Z408 1),Z5146,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1495,(R (R Z6795 u24 24) u88 88),Z1495,Z1495⟩,⟨(R u113 Z2634 113),(R Z7722 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3542⟩,⟨⟨(R Z617 u108 108),Z5607,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u100 Z1796 100),Z6985,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2883 u24 24),Z3742⟩,⟨⟨(R u15 Z760 15),Z5831,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2104,(R (R Z7401 u24 24) u88 88),Z2104,Z2104⟩,(R u63 Z3126 63),(R (R Z4596 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4759 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z6062,Z926,Z926⟩,⟨(R u44 Z2140 44),(R (R Z7489 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3196⟩,⟨⟨Z258,Z5000,Z258,Z258⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z6566 u122 122),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2380,Z7593,Z2380,Z2380⟩,Z3373⟩,⟨⟨(R Z484 u26 26),(R Z5240 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6833,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2719 49),(R Z7850 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩,⟨⟨Z683,Z5686,Z683,Z683⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7083 u24 24) u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u113 Z2956 113),Z3823⟩⟩,⟨⟨⟨Z88,Z4848,Z88,Z88⟩,⟨(R (R Z992 u18 18) u24 24),Z6147,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2171,(R (R Z7508 u24 24) u88 88),Z2171,Z2171⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z341 79),Z5035,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z6713,Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z7646,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3420⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1653 u88 88),(R Z6880 u122 122),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R (R Z2778 u22 22) u38 38),Z3661⟩,⟨⟨Z712,Z5737,Z712,Z712⟩,⟨(R Z1922 u102 102),Z7118,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3037 63),Z3864⟩⟩,⟨⟨⟨Z146,Z4903,Z146,Z146⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z6370 u24 24) u88 88),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7527 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨Z383,Z5094,Z383,Z383⟩,⟨Z1426,(R (R Z6765 u24 24) u88 88),Z1426,Z1426⟩,⟨(R u49 Z2547 49),(R Z7696 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u44 Z585 44),(R (R Z5474 u38 38) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6949 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z2849 127),Z3706⟩,⟨⟨(R u79 Z742 79),(R (R Z5805 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2040,(R (R Z7317 u24 24) u88 88),Z2040,Z2040⟩,(R u44 Z3087 44),Z4100⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4934 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z6467,Z1235,Z1235⟩,⟨Z2327,(R (R Z7550 u24 24) u88 88),Z2327,Z2327⟩,Z3318⟩,⟨⟨(R u1 Z426 1),(R (R Z5160 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,(R (R Z6799 u24 24) u88 88),Z1500,Z1500⟩,⟨Z2647,Z7730,Z2647,Z2647⟩,Z3560⟩,⟨⟨(R u15 Z622 15),Z5630,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1800 100),Z6990,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2896,Z3756⟩,⟨⟨(R u15 Z766 15),Z5959,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2112,(R (R Z7409 u24 24) u88 88),Z2112,Z2112⟩,(R u63 Z3137 63),(R (R Z4616 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4771 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z6087,Z961,Z961⟩,⟨(R u44 Z2147 44),(R (R Z7494 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3201⟩,⟨⟨(R u86 Z276 86),Z5010,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u90 Z1337 90) u122 122),Z6591,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u112 Z2390 112),Z7612,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3380⟩,⟨⟨Z489,(R Z5247 u84 84),Z489,Z489⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6842,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2733 113),Z3632⟩,⟨⟨Z690,Z5707,Z690,Z690⟩,⟨Z1885,(R (R Z7087 u24 24) u88 88),Z1885,Z1885⟩,Z2977,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R (R Z6238 u24 24) u88 88),Z1037,Z1037⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z7512 u24 24) u88 88),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R u127 Z3249 127)⟩,⟨⟨Z349,Z5055,Z349,Z349⟩,⟨Z1401,Z6721,Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R Z7672 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3436⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5284 u38 38) u84 84) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1657 u88 88),Z6886,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u86 Z2794 86),Z3668⟩,⟨⟨Z718,(R (R Z5789 u38 38) u102 102),Z718,Z718⟩,⟨Z2001,Z7133,Z2001,Z2001⟩,(R u127 Z3051 127),Z3874⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4910,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z6394 u24 24) u88 88),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u44 Z2246 44),(R (R Z7531 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3273 63)⟩,⟨⟨Z394,(R (R Z5129 u38 38) u102 102),Z394,Z394⟩,⟨(R u90 Z1436 90),Z6783,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2598 49),Z7702,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3517⟩,⟨⟨Z602,(R (R Z5480 u38 38) u102 102),Z602,Z602⟩,⟨Z1765,(R (R Z6956 u24 24) u88 88),Z1765,Z1765⟩,Z2859,Z3729⟩,⟨⟨(R u79 Z747 79),(R (R Z5814 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u112 Z2064 112),Z7344,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3115,Z4168⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4955,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1260 u26 26),Z6487,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2345 u111 111),(R (R Z7562 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3324⟩,⟨⟨(R u65 Z441 65),Z5166,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1516,(R (R (R Z6805 u24 24) u88 88) u122 122),Z1516,Z1516⟩,⟨(R Z2668 u36 36),(R Z7740 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3586⟩,⟨⟨(R u79 Z646 79),Z5652,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1845 100),Z7032,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2908 u88 88),Z3771⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5982,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2121,Z7435,Z2121,Z2121⟩,(R u127 Z3153 127),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4778 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z6110,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u44 Z2151 44),(R (R Z7499 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3225 u122 122)⟩,⟨⟨(R u15 Z308 15),(R (R Z5023 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,Z6631,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7622 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3395⟩,⟨⟨Z498,(R (R (R Z5259 u38 38) u84 84) u102 102),Z498,Z498⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6854,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2745 113),Z3639⟩,⟨⟨Z695,(R (R Z5720 u38 38) u102 102),Z695,Z695⟩,⟨(R Z1894 u38 38),(R (R Z7092 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2989 u26 26),Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4871 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),Z6311,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2191 44),(R (R Z7516 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3254 127)⟩,⟨⟨Z360,(R Z5062 u84 84),Z360,Z360⟩,⟨Z1411,(R Z6730 u122 122),Z1411,Z1411⟩,⟨(R u113 Z2534 113),(R Z7684 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨(R u79 Z556 79),(R Z5296 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6892,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2815 63),Z3684⟩,⟨⟨Z722,(R (R Z5795 u38 38) u102 102),Z722,Z722⟩,⟨Z2007,(R Z7172 u122 122),Z2007,Z2007⟩,(R u127 Z3062 127),Z3881⟩⟩,⟨⟨⟨Z172,Z4918,Z172,Z172⟩,⟨(R Z1154 u24 24),Z6411,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R Z7537 u24 24) u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5139 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1452,Z6791,Z1452,Z1452⟩,⟨(R u113 Z2623 113),Z7715,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3525⟩,⟨⟨(R Z613 u108 108),Z5596,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1787 u36 36),Z6967,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2870,Z3737⟩,⟨⟨(R u79 Z752 79),Z5822,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2083,(R Z7387 u122 122),Z2083,Z2083⟩,(R Z3122 u108 108),(R (R Z4436 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4982 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),Z6535,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,(R (R (R Z7566 u24 24) u88 88) u122 122),Z2358,Z2358⟩,Z3328⟩,⟨⟨(R u65 Z450 65),Z5190,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1532 90),Z6811,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u100 Z2681 100),(R Z7758 u122 122),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3598⟩,⟨⟨(R u79 Z657 79),Z5660,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1851 100),Z7072,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2912,Z3794⟩,⟨⟨(R u79 Z792 79),Z5999,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2131,Z7451,Z2131,Z2131⟩,(R u127 Z3164 127),Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6031,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2137 44),Z7484,(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3188⟩,⟨⟨Z244,(R (R Z4993 u38 38) u102 102),Z244,Z244⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6559,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u112 Z2375 112),Z7585,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3357⟩,⟨⟨(R Z480 u26 26),(R Z5236 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1538 90),(R Z6817 u122 122),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2705 49),(R Z7831 u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3614⟩,⟨⟨Z671,(R (R Z5677 u38 38) u102 102),Z671,Z671⟩,⟨(R u100 Z1863 100),Z7078,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u113 Z2952 113),Z3814⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4838,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,Z6135,Z979,Z979⟩,⟨Z2156,(R (R Z7504 u24 24) u88 88),Z2156,Z2156⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z334 79),Z5029,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,Z6691,Z1389,Z1389⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z7640,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,Z3415⟩,⟨⟨(R u15 Z513 15),(R Z5267 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1629,Z6872,Z1629,Z1629⟩,(R Z2775 u22 22),Z3647⟩,⟨⟨Z706,Z5730,Z706,Z706⟩,⟨(R Z1918 u102 102),Z7112,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z3024 63),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4889,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1059 86),(R (R Z6362 u24 24) u88 88),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2229,(R (R Z7523 u24 24) u88 88),Z2229,Z2229⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z378 u24 24),(R Z5071 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1420 u26 26),Z6744,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2543 49),Z7691,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨Z579,(R (R Z5455 u38 38) u102 102),Z579,Z579⟩,⟨Z1712,(R (R Z6932 u24 24) u88 88),Z1712,Z1712⟩,(R u127 Z2841 127),Z3699⟩,⟨⟨(R u15 Z732 15),(R (R Z5801 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2028 u111 111),(R (R Z7311 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u44 Z3074 44),(R (R Z4085 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4928 u38 38) u84 84) u102 102),Z194,Z194⟩,⟨(R Z1179 u88 88),Z6455,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,(R (R Z7546 u24 24) u88 88),Z2318,Z2318⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5157 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1496,(R (R Z6796 u24 24) u88 88),Z1496,Z1496⟩,⟨(R u113 Z2635 113),Z7727,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨Z618,(R (R Z5618 u38 38) u102 102),Z618,Z618⟩,⟨(R u100 Z1797 100),Z6986,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2884 u24 24),Z3745⟩,⟨⟨(R u15 Z761 15),Z5837,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2107,(R (R Z7404 u24 24) u88 88),Z2107,Z2107⟩,(R u63 Z3127 63),(R (R Z4600 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z6063,Z940,Z940⟩,⟨Z2144,(R (R Z7490 u24 24) u88 88),Z2144,Z2144⟩,Z3197⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5003 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1326 90),Z6571,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2381,Z7594,Z2381,Z2381⟩,Z3375⟩,⟨⟨(R Z485 u26 26),(R Z5244 u84 84),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6835,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2727 113),(R Z7852 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩,⟨⟨Z685,Z5691,Z685,Z685⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z7084 u24 24) u88 88),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u113 Z2958 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4850 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z995 u24 24),Z6155,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2180,(R (R Z7509 u24 24) u88 88),Z2180,Z2180⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z343 79),Z5040,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R (R Z6717 u24 24) u88 88),Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R Z7651 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3432⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5280 u38 38) u84 84) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1654 u88 88),Z6881,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2779 u22 22) u38 38),Z3663⟩,⟨⟨Z715,Z5750,Z715,Z715⟩,⟨Z1923,(R Z7127 u122 122),Z1923,Z1923⟩,(R u127 Z3045 127),Z3866⟩⟩,⟨⟨⟨Z152,(R Z4904 u84 84),Z152,Z152⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z6375 u24 24) u88 88),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7528 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u63 Z3268 63)⟩,⟨⟨Z386,Z5116,Z386,Z386⟩,⟨Z1430,Z6766,Z1430,Z1430⟩,⟨(R u49 Z2549 49),Z7698,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3508⟩,⟨⟨Z586,(R (R Z5475 u38 38) u102 102),Z586,Z586⟩,⟨(R Z1736 u36 36),(R (R Z6952 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u127 Z2850 127),Z3725⟩,⟨⟨(R u79 Z743 79),(R (R Z5806 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z7319 u24 24) u88 88) u122 122),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,(R u44 Z3091 44),(R (R Z4153 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4935 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,Z6470,Z1254,Z1254⟩,⟨Z2329,(R (R (R Z7551 u24 24) u88 88) u122 122),Z2329,Z2329⟩,Z3319⟩,⟨⟨(R u65 Z434 65),(R (R Z5162 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,(R (R Z6800 u24 24) u88 88),Z1503,Z1503⟩,⟨Z2652,(R Z7731 u122 122),Z2652,Z2652⟩,Z3561⟩,⟨⟨(R u15 Z630 15),Z5636,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1808,Z6999,Z1808,Z1808⟩,Z2897,Z3763⟩,⟨⟨(R u79 Z785 79),(R (R Z5973 u24 24) u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2113,(R (R (R Z7410 u24 24) u88 88) u122 122),Z2113,Z2113⟩,(R u63 Z3140 63),(R (R Z4620 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4773 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z6091,Z962,Z962⟩,⟨(R u44 Z2148 44),(R (R Z7495 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3211⟩,⟨⟨(R u86 Z281 86),Z5011,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1341,Z6595,Z1341,Z1341⟩,⟨Z2393,Z7614,Z2393,Z2393⟩,Z3392⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6844,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2738 113),Z3633⟩,⟨⟨Z691,(R (R Z5717 u38 38) u102 102),Z691,Z691⟩,⟨Z1886,(R (R Z7088 u24 24) u88 88),Z1886,Z1886⟩,Z2986,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4868 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1045 u22 22),Z6255,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7513 u24 24) u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u127 Z3250 127)⟩,⟨⟨Z353,Z5056,Z353,Z353⟩,⟨Z1402,Z6722,Z1402,Z1402⟩,⟨(R u113 Z2530 113),Z7676,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3451⟩,⟨⟨(R u79 Z550 79),(R Z5285 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6887 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2800 u102 102) u114 114),Z3670⟩,⟨⟨Z719,(R (R Z5790 u38 38) u102 102),Z719,Z719⟩,⟨Z2002,Z7134,Z2002,Z2002⟩,(R u127 Z3056 127),Z3875⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4912 u38 38) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z6398 u24 24) u88 88) u122 122),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2252 44),(R (R Z7532 u24 24) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3291 127)⟩,⟨⟨Z397,Z5131,Z397,Z397⟩,⟨Z1439,Z6784,Z1439,Z1439⟩,⟨(R u49 Z2610 49),(R Z7704 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3521⟩,⟨⟨Z605,Z5486,Z605,Z605⟩,⟨Z1782,(R (R Z6957 u24 24) u88 88),Z1782,Z1782⟩,Z2860,Z3730⟩,⟨⟨(R u79 Z748 79),(R (R Z5815 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u112 Z2065 112),Z7350,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3118 u108 108) u122 122),(R (R (R Z4217 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4957 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1262 90),(R Z6490 u122 122),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2347 u111 111),(R (R (R Z7563 u24 24) u88 88) u122 122),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3325⟩,⟨⟨(R u65 Z446 65),Z5170,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6807,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2671 u36 36),Z7746,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3587⟩,⟨⟨(R u79 Z647 79),(R (R Z5654 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1847 100),(R (R Z7054 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2909 u88 88),Z3773⟩,⟨⟨(R u79 Z789 79),Z5983,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2122,Z7438,Z2122,Z2122⟩,(R u127 Z3154 127),Z4692⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4782 u84 84),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z6114 u24 24) u88 88),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u44 Z2152 44),(R (R (R Z7500 u24 24) u88 88) u122 122),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3226 u122 122)⟩,⟨⟨(R u15 Z309 15),(R (R Z5024 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,Z6639,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7627,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3397⟩,⟨⟨(R u90 Z501 90),(R Z5260 u84 84),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6855 u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2750,Z3641⟩,⟨⟨Z696,(R (R Z5722 u38 38) u102 102),Z696,Z696⟩,⟨(R Z1896 u38 38),(R (R Z7093 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z2990 u26 26),Z3843⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4873 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),(R (R Z6350 u24 24) u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2192 44),(R (R Z7518 u24 24) u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u127 Z3256 127)⟩,⟨⟨Z366,(R (R (R Z5064 u38 38) u84 84) u102 102),Z366,Z366⟩,⟨Z1412,(R (R Z6734 u24 24) u88 88),Z1412,Z1412⟩,⟨(R u113 Z2535 113),Z7685,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3460⟩,⟨⟨(R u79 Z557 79),(R Z5297 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6893,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z2826 63),Z3686⟩,⟨⟨Z723,(R (R Z5796 u38 38) u102 102),Z723,Z723⟩,⟨Z2016,(R (R Z7307 u24 24) u88 88),Z2016,Z2016⟩,(R u127 Z3063 127),Z3884⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4919,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1168,Z6425,Z1168,Z1168⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z404 u88 88),Z5140,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1470,(R Z6792 u122 122),Z1470,Z1470⟩,⟨(R u113 Z2624 113),Z7716,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩,⟨⟨(R Z614 u108 108),(R (R Z5599 u38 38) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1788 u36 36),Z6968,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2871,Z3738⟩,⟨⟨(R u79 Z754 79),Z5823,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2084,(R (R Z7398 u24 24) u88 88),Z2084,Z2084⟩,(R (R Z3123 u108 108) u122 122),(R (R Z4517 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4984,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),Z6539,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2367,Z7578,Z2367,Z2367⟩,Z3351⟩,⟨⟨(R u65 Z452 65),Z5191,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1533 90),Z6812,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u100 Z2690 100),Z7763,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3601⟩,⟨⟨(R u79 Z658 79),Z5661,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1854 100),Z7073,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u49 Z2914 49),Z3797⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z6007,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2133,Z7459,Z2133,Z2133⟩,(R u127 Z3165 127),Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z6046 u24 24) u88 88),Z917,Z917⟩,⟨(R u44 Z2138 44),(R Z7485 u122 122),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3194⟩,⟨⟨Z247,Z4996,Z247,Z247⟩,⟨(R u90 (R u82 Z1319 82) 90),Z6562,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u112 Z2377 112),Z7586,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3359⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5238 u38 38) u84 84) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1539 90),Z6827,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2706 49),(R Z7839 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨Z676,(R (R Z5678 u38 38) u102 102),Z676,Z676⟩,⟨(R (R u100 Z1865 100) u108 108),Z7079,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R u113 Z2953 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4840 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z6139,Z980,Z980⟩,⟨Z2167,(R (R Z7505 u24 24) u88 88),Z2167,Z2167⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z335 79),Z5031,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,Z6703,Z1390,Z1390⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z7641,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3417⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1630 u24 24),(R Z6873 u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2776 u22 22) u38 38),Z3649⟩,⟨⟨Z708,Z5731,Z708,Z708⟩,⟨(R Z1919 u102 102),Z7116,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u63 Z3025 63),Z3860⟩⟩,⟨⟨⟨Z139,Z4893,Z139,Z139⟩,⟨(R Z1075 u81 81),(R (R Z6363 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7524 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3264⟩,⟨⟨(R Z379 u24 24),(R Z5072 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1423 90),Z6746,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2544 49),Z7693,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨(R u44 Z580 44),Z5462,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6947 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u127 Z2846 127),Z3703⟩,⟨⟨(R u15 Z734 15),(R (R Z5802 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2029 u111 111),(R (R Z7312 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u44 Z3085 44),(R (R Z4087 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4929 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1180 u88 88),Z6458,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,(R (R Z7548 u24 24) u88 88),Z2319,Z2319⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5158 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1497,(R (R Z6797 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u113 Z2636 113),Z7728,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3555⟩,⟨⟨(R u15 Z619 15),(R (R Z5623 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1798 100),Z6988,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2886,Z3746⟩,⟨⟨(R u15 Z763 15),Z5872,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,(R (R Z7407 u24 24) u88 88),Z2108,Z2108⟩,(R u63 Z3128 63),(R (R Z4604 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4766,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z6067,Z941,Z941⟩,⟨Z2145,(R (R Z7491 u24 24) u88 88),Z2145,Z2145⟩,Z3198⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5004,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6579,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u112 Z2386 112),Z7595,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3376⟩,⟨⟨Z486,(R Z5245 u84 84),Z486,Z486⟩,⟨(R u86 Z1546 86),Z6837,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2731 113),Z3619⟩,⟨⟨Z688,Z5692,Z688,Z688⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z7085 u24 24) u88 88),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R Z2961 u122 122),Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4853,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z6159,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7510 u24 24) u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z344 79),Z5045,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1399,Z6718,Z1399,Z1399⟩,⟨(R u49 Z2515 49),Z7658,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3433⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1655,(R Z6882 u122 122),Z1655,Z1655⟩,(R u86 Z2783 86),Z3665⟩,⟨⟨Z716,Z5751,Z716,Z716⟩,⟨Z1977,Z7129,Z1977,Z1977⟩,(R u127 Z3049 127),Z3868⟩⟩,⟨⟨⟨Z153,Z4906,Z153,Z153⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z6378 u24 24) u88 88),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2241 u111 111),(R (R Z7529 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3269 63)⟩,⟨⟨Z390,(R (R Z5118 u38 38) u102 102),Z390,Z390⟩,⟨(R u90 Z1432 90),(R Z6778 u122 122),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2594,Z7699,Z2594,Z2594⟩,Z3510⟩,⟨⟨Z593,(R (R Z5478 u38 38) u102 102),Z593,Z593⟩,⟨(R Z1737 u38 38),(R (R Z6953 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u127 Z2852 127),Z3726⟩,⟨⟨(R u79 Z744 79),(R (R Z5808 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z7341,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,Z3093,(R (R Z4155 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4936 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1256 u26 26),Z6471,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2342 u111 111),(R (R Z7554 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3320⟩,⟨⟨(R u65 Z437 65),(R (R Z5163 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,(R (R Z6803 u24 24) u88 88),Z1504,Z1504⟩,⟨Z2658,Z7733,Z2658,Z2658⟩,Z3572⟩,⟨⟨(R u15 Z634 15),Z5640,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,Z7007,Z1809,Z1809⟩,Z2906,Z3765⟩,⟨⟨(R u79 Z786 79),(R (R Z5974 u24 24) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2115,Z7420,Z2115,Z2115⟩,(R u127 Z3151 127),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,Z6095,Z963,Z963⟩,⟨(R u44 Z2149 44),(R (R Z7497 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3217⟩,⟨⟨(R u86 Z287 86),(R (R Z5021 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1343,Z6607,Z1343,Z1343⟩,⟨(R Z2399 u102 102),Z7620,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3393⟩,⟨⟨(R u90 Z495 90),(R Z5256 u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6846,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2739 113),Z3635⟩,⟨⟨Z693,(R (R Z5718 u38 38) u102 102),Z693,Z693⟩,⟨(R Z1892 u38 38),(R (R Z7089 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z2987 u26 26),Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4869 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R (R Z6294 u24 24) u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z7514 u24 24) u88 88),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R u127 Z3252 127)⟩,⟨⟨Z354,(R Z5060 u84 84),Z354,Z354⟩,⟨Z1403,Z6727,Z1403,Z1403⟩,⟨(R u113 Z2531 113),(R Z7677 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨(R u79 Z551 79),(R Z5290 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6888,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2806,Z3680⟩,⟨⟨Z720,(R (R Z5791 u38 38) u102 102),Z720,Z720⟩,⟨Z2003,(R Z7136 u122 122),Z2003,Z2003⟩,(R u127 Z3057 127),Z3879⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4913,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1129,(R (R (R Z6399 u24 24) u88 88) u122 122),Z1129,Z1129⟩,⟨(R u44 Z2258 44),(R (R Z7533 u24 24) u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z400 u88 88),Z5135,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1445 u84 84),Z6787,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2621 113),Z7712,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3522⟩,⟨⟨Z608,Z5492,Z608,Z608⟩,⟨Z1783,(R (R (R Z6958 u24 24) u88 88) u122 122),Z1783,Z1783⟩,Z2862,Z3733⟩,⟨⟨(R u79 Z749 79),(R (R Z5816 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z7360,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,(R (R Z3120 u108 108) u122 122),(R (R (R Z4219 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4960,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1264 90),Z6495,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2348,(R (R Z7564 u24 24) u88 88),Z2348,Z2348⟩,Z3326⟩,⟨⟨(R u65 Z447 65),Z5176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6808,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2678,Z7752,Z2678,Z2678⟩,Z3589⟩,⟨⟨(R u79 Z648 79),Z5655,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1848 100),(R (R Z7068 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2910 u88 88),Z3774⟩,⟨⟨(R u79 Z790 79),Z5991,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2125,Z7440,Z2125,Z2125⟩,(R u127 Z3162 127),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4804 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z6122,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2153,(R (R Z7501 u24 24) u88 88),Z2153,Z2153⟩,Z3227⟩,⟨⟨(R u15 Z320 15),(R (R Z5026 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,Z6647,Z1375,Z1375⟩,⟨(R u112 Z2494 112),Z7628,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3399⟩,⟨⟨(R u90 Z504 90),(R Z5261 u84 84),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6857,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2753,Z3642⟩,⟨⟨Z697,(R (R Z5723 u38 38) u102 102),Z697,Z697⟩,⟨Z1897,(R (R (R Z7094 u24 24) u88 88) u122 122),Z1897,Z1897⟩,(R Z2991 u26 26),Z3845⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4874 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),(R (R Z6354 u24 24) u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2193 44),(R (R Z7519 u24 24) u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z374 u24 24),(R Z5065 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1413,Z6737,Z1413,Z1413⟩,⟨(R u113 Z2537 113),(R Z7687 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3462⟩,⟨⟨Z565,(R Z5310 u84 84),Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6898,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2834 127),Z3688⟩,⟨⟨(R u15 Z726 15),(R (R Z5797 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2024 u111 111),(R (R Z7308 u24 24) u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3068,Z3885⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4920,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1174,Z6427,Z1174,Z1174⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R Z7540 u24 24) u88 88),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R Z405 u88 88),Z5141,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1471,(R (R Z6793 u24 24) u88 88),Z1471,Z1471⟩,⟨(R u113 Z2632 113),(R Z7717 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3539⟩,⟨⟨(R Z615 u108 108),Z5601,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1789 u36 36),Z6982,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2873,Z3739⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5827,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2095,(R (R Z7399 u24 24) u88 88),Z2095,Z2095⟩,Z3124,(R (R Z4520 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4989,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1271 90),Z6543,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2369 u38 38) u48 48),Z7581,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3352⟩,⟨⟨Z455,Z5192,Z455,Z455⟩,⟨(R u86 Z1534 86),Z6814,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z7765 u122 122),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3602⟩,⟨⟨(R u79 Z659 79),Z5662,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1856 100),Z7074,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u49 Z2920 49),Z3810⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z6015,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2134,(R Z7460 u122 122),Z2134,Z2134⟩,(R u127 Z3166 127),(R (R Z4742 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,Z6059,Z922,Z922⟩,⟨(R u44 Z2139 44),(R Z7487 u122 122),(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3195⟩,⟨⟨Z249,Z4999,Z249,Z249⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6563,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u112 Z2378 112),Z7590,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3372⟩,⟨⟨(R Z483 u26 26),(R Z5239 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u86 Z1541 86),Z6829,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2707 49),Z7849,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨Z677,(R (R Z5679 u38 38) u102 102),Z677,Z677⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7082 u24 24) u88 88),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u113 Z2955 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z6143,Z990,Z990⟩,⟨Z2169,(R (R Z7506 u24 24) u88 88),Z2169,Z2169⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z340 79),Z5034,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,(R Z6710 u122 122),Z1392,Z1392⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z7642 u122 122),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,Z3418⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5278 u38 38) u84 84) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1631 u24 24),Z6879,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z2777 u22 22) u38 38),Z3651⟩,⟨⟨Z710,Z5736,Z710,Z710⟩,⟨(R Z1920 u102 102),(R Z7117 u122 122),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3030 63),Z3861⟩⟩,⟨⟨⟨Z141,Z4896,Z141,Z141⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z6366 u24 24) u88 88),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7525 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨Z380,(R (R Z5093 u38 38) u102 102),Z380,Z380⟩,⟨(R u90 Z1424 90),(R Z6747 u122 122),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2546 49),Z7694,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u44 Z581 44),(R (R Z5473 u38 38) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6948 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u127 Z2847 127),Z3704⟩,⟨⟨(R u15 Z741 15),(R (R Z5804 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2030,(R (R Z7313 u24 24) u88 88),Z2030,Z2030⟩,Z3086,(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4930 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,Z6459,Z1181,Z1181⟩,⟨Z2326,(R (R Z7549 u24 24) u88 88),Z2326,Z2326⟩,Z3317⟩,⟨⟨(R u1 Z415 1),(R (R Z5159 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,(R (R Z6798 u24 24) u88 88),Z1499,Z1499⟩,⟨Z2645,(R Z7729 u122 122),Z2645,Z2645⟩,Z3557⟩,⟨⟨(R u15 Z621 15),(R (R Z5624 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1799 100),Z6989,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2891,Z3747⟩,⟨⟨(R u15 Z764 15),Z5955,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2110,(R (R Z7408 u24 24) u88 88),Z2110,Z2110⟩,(R u63 Z3136 63),(R (R Z4612 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,Z6079,Z960,Z960⟩,⟨Z2146,(R (R Z7493 u24 24) u88 88),Z2146,Z2146⟩,Z3200⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5009,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z6587,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u112 Z2387 112),Z7599,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3378⟩,⟨⟨(R u90 Z488 90),(R Z5246 u84 84),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6840,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2732 113),Z3620⟩,⟨⟨Z689,Z5706,Z689,Z689⟩,⟨Z1871,(R (R Z7086 u24 24) u88 88),Z1871,Z1871⟩,Z2976,Z3828⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4857,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,Z6163,Z1023,Z1023⟩,⟨(R Z2184 u108 108),(R (R (R Z7511 u24 24) u88 88) u122 122),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z346 79),Z5054,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1400,Z6720,Z1400,Z1400⟩,⟨(R u49 Z2518 49),Z7670,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5283 u38 38) u84 84) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1656 u88 88),(R Z6883 u122 122),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u86 Z2788 86),Z3666⟩,⟨⟨Z717,Z5752,Z717,Z717⟩,⟨Z1978,Z7131,Z1978,Z1978⟩,(R u127 Z3050 127),Z3873⟩⟩,⟨⟨⟨Z158,Z4909,Z158,Z158⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z6390 u24 24) u88 88),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u44 Z2245 44),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3271 63)⟩,⟨⟨Z392,Z5125,Z392,Z392⟩,⟨(R u90 Z1433 90),(R (R Z6779 u24 24) u88 88),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2597 49),Z7701,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3512⟩,⟨⟨Z599,(R (R Z5479 u38 38) u102 102),Z599,Z599⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R Z6955 u24 24) u88 88),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,Z2855,Z3727⟩,⟨⟨(R u79 Z745 79),(R (R Z5809 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z2062 100),Z7343,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3106,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4954,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),Z6482,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2344 u111 111),(R (R (R Z7556 u24 24) u88 88) u122 122),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3323⟩,⟨⟨(R u65 Z440 65),(R (R Z5164 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,(R (R Z6804 u24 24) u88 88),Z1510,Z1510⟩,⟨Z2665,Z7739,Z2665,Z2665⟩,Z3575⟩,⟨⟨(R u79 Z645 79),Z5650,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1817,Z7025,Z1817,Z1817⟩,(R Z2907 u88 88),Z3767⟩,⟨⟨(R u79 Z787 79),(R (R Z5975 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2116,Z7434,Z2116,Z2116⟩,(R u127 Z3152 127),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4777 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z6098 u122 122),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u44 Z2150 44),(R (R Z7498 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3224 u122 122)⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z5022 u38 38) u102 102),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1345,Z6619,Z1345,Z1345⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7621,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3394⟩,⟨⟨(R u90 Z497 90),(R Z5257 u84 84),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6847 u122 122),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2743 113),Z3637⟩,⟨⟨Z694,(R (R Z5719 u38 38) u102 102),Z694,Z694⟩,⟨(R Z1893 u38 38),(R (R Z7091 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2988 u26 26),Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4870 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),Z6302,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R (R Z7515 u24 24) u88 88),Z2189,Z2189⟩,(R u127 Z3253 127)⟩,⟨⟨Z357,(R Z5061 u84 84),Z357,Z357⟩,⟨Z1404,Z6729,Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z7683,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3456⟩,⟨⟨(R u79 Z555 79),(R Z5295 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6891,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z2814 63),Z3682⟩,⟨⟨Z721,(R (R Z5794 u38 38) u102 102),Z721,Z721⟩,⟨Z2004,Z7159,Z2004,Z2004⟩,(R u127 Z3061 127),Z3880⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4914,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1153 u24 24),Z6402,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z7536 u24 24) u88 88),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R Z402 u88 88),Z5136,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1447,Z6789,Z1447,Z1447⟩,⟨(R u113 Z2622 113),Z7714,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3524⟩,⟨⟨Z612,(R (R Z5589 u38 38) u102 102),Z612,Z612⟩,⟨(R Z1786 u36 36),Z6965,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2865,Z3735⟩,⟨⟨(R u79 Z751 79),Z5818,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z7363,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,(R (R Z3121 u108 108) u122 122),(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4980,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1265 90),Z6507,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,(R (R (R Z7565 u24 24) u88 88) u122 122),Z2355,Z2355⟩,Z3327⟩,⟨⟨(R u65 Z449 65),Z5177,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6809,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u100 Z2679 100),Z7755,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3595⟩,⟨⟨(R u79 Z656 79),Z5656,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1850 100),Z7069,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2911 u88 88),Z3793⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z5995,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2130,Z7441,Z2130,Z2130⟩,(R u127 Z3163 127),(R Z4734 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u81 81),Z6123,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2154,(R (R Z7502 u24 24) u88 88),Z2154,Z2154⟩,(R Z3228 u122 122)⟩,⟨⟨(R u79 Z328 79),(R (R Z5027 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,Z6663,Z1376,Z1376⟩,⟨(R u112 Z2495 112),Z7630,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3412⟩,⟨⟨(R Z507 u66 66),(R Z5265 u84 84),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1606,(R Z6862 u122 122),Z1606,Z1606⟩,Z2755,Z3644⟩,⟨⟨Z702,(R (R Z5724 u38 38) u102 102),Z702,Z702⟩,⟨Z1911,Z7097,Z1911,Z1911⟩,Z3018,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4875 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R (R Z6357 u24 24) u88 88),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2198 44),(R (R Z7520 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z376 u24 24),(R Z5067 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1414,Z6738,Z1414,Z1414⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z7688,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3463⟩,⟨⟨Z567,(R (R Z5445 u38 38) u102 102),Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6900 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2837 127),Z3691⟩,⟨⟨(R u15 Z728 15),(R (R Z5799 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2025 u111 111),(R (R Z7309 u24 24) u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3071,Z3886⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4924 u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1176 u88 88),Z6450,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,(R (R Z7543 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3297 127)⟩,⟨⟨Z406,Z5145,Z406,Z406⟩,⟨Z1494,(R (R Z6794 u24 24) u88 88),Z1494,Z1494⟩,⟨(R u113 Z2633 113),Z7720,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3540⟩,⟨⟨(R Z616 u108 108),Z5606,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1791,Z6983,Z1791,Z1791⟩,(R Z2881 u24 24),Z3741⟩,⟨⟨(R u15 Z759 15),Z5830,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,(R (R Z7400 u24 24) u88 88),Z2096,Z2096⟩,(R u63 Z3125 63),(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4990,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1277,Z6547,Z1277,Z1277⟩,⟨(R Z2371 u48 48),Z7582,(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3353⟩,⟨⟨Z459,(R (R (R Z5213 u38 38) u84 84) u102 102),Z459,Z459⟩,⟨(R u86 Z1535 86),Z6815,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2700,Z7766,Z2700,Z2700⟩,Z3603⟩,⟨⟨(R u79 Z660 79),(R (R Z5672 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1857 100),Z7075,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u49 Z2921 49),Z3811⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6019,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,Z7477,Z2135,Z2135⟩,Z3177,Z4746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23577 ok23577)
