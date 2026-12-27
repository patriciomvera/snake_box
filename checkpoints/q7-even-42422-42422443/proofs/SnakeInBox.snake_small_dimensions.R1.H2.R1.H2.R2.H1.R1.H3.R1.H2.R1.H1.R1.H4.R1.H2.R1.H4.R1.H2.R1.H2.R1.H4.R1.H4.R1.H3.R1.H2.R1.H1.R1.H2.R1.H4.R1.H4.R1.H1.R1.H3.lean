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
private def s35832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 990873289667346452) (lf 57349)) (node (lf 6509830169) (lf 8043483061248158040088) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 9298167925027583557696) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 1004423676336767044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3482023) (lf 891806192492920874) (lf 11476787339)) (node (lf 1941645) (lf 9150666008041444212760) (lf 1941645) (lf 1941645)) (node (lf 8043744303020015894674) (lf 9150666042126304673878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 7231790284410349322248) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 1135014320695902262) (lf 8560226100085774745656) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 1008901980485435432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 846758098034458644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 8707854069482969071624) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 783705503087001616) (lf 990907374527807570) (lf 3959644179)) (node (lf 1564847) (lf 9298023799943902789678) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 1004403883919212594) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 8707610881700160389140) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106662426919046) (lf 3293521) (lf 7231952430489609371686) (lf 106662426919046)) (node (lf 352291) (lf 7084333434206809341976) (lf 352291) (lf 352291)) (node (lf 114912858300559) (lf 138552693194836) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 1062958370959122502) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537279629) (lf 3383707) (lf 7748479285549995622450) (lf 10537279629)) (node (lf 7583686697) (lf 7822203199355556839452) (lf 7583686697) (lf 7583686697)) (node (lf 7852499029) (lf 860278797419986952) (lf 7852499029) (lf 7852499029)) (node (lf 7986667575) (lf 7231889363602151653384) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 16107724912) (lf 8560172059089269456956) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 1116994970222805032) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057755) (lf 1062930883168428052) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 6789149493632830849036) (lf 2105595) (lf 2105595))) (node (node (lf 33537319477269) (lf 8855220860888101011472) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 9150593962542034059310) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1062947375842844722) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 7453286327881157722132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 8707745999584586399782) (lf 11208302727)) (node (lf 126456052375686) (lf 7822284261949826400280) (lf 126456052375686) (lf 126456052375686)) (node (lf 1513271052884099088) (lf 7896161339924160348238) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926084186217) (lf 1044957723190165586) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 13087473688) (lf 891810590539431986) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 8855301932278463594524) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 117112082825364) (lf 860278797688422412) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121131065) (lf 8707664918298619166728) (lf 8121131065) (lf 8121131065))) (node (node (lf 5838921751) (lf 1080981571400237142) (lf 8560280145480326545468) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 16912449576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218709) (lf 1004413778718703654) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105473) (lf 7231970430594467725324) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 116557896908816) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736546106338197510) (lf 9298023806540972556346) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 1044957721445335096) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 7674692292762348781588) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9731907719) (lf 3309923) (lf 8560090984400371990570) (lf 9731907719)) (node (lf 10994736874783047434250) (lf 9150512885654113337368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618214931) (lf 8265105231896812109908) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837160) (lf 129757338304620) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114908697043081) (lf 107214597963816) (lf 1062947376379822130) (lf 114908697043081)) (node (lf 1515669) (lf 8265105201110486532124) (lf 1515669) (lf 1515669)) (node (lf 5839167513) (lf 1004418175020449804) (lf 5839167513) (lf 5839167513)) (node (lf 8255135803) (lf 8560136001704948105224) (lf 8255135803) (lf 8255135803))) (node (node (lf 3825410057) (lf 6420151563962208682000) (lf 945863681672626244) (lf 3825410057)) (node (lf 16980123837) (lf 1135039055815114792) (lf 16980123837) (lf 16980123837)) (node (lf 1827035) (lf 882810541734133802) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 8707800028486463782924) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 9298113855443775946768) (lf 1269903) (lf 1269903)) (node (lf 15638077637) (lf 123158187999296) (lf 15638077637) (lf 15638077637)) (node (lf 1925227) (lf 1044957721713770556) (lf 1925227) (lf 1925227)) (node (lf 3178813) (lf 891794097865015316) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 6789167522324991524902) (lf 548869)) (node (lf 10805813401) (lf 9297861658262689251352) (lf 10805813401) (lf 10805813401)) (node (lf 981897982089117834) (lf 116562057658446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1639371844329750628) (lf 1062957271447494724) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624500363) (lf 3277173) (lf 8707809052178392956970) (lf 13624500363)) (node (lf 3154468903) (lf 837755296490520604) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 9298276025712291807322) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 8559955857719852957704) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 1008913531397734458) (lf 8560235107285029503032) (lf 14161191059)) (node (lf 1515577) (lf 864791188308672552) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 882810540257738772) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 1062924286635638792) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 9664004112) (lf 1044956067614490716) (lf 12550643867)) (node (lf 141300197695649) (lf 131953073193006) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925351) (lf 1004406082942500914) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 7231889370199221420052) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 8117396146029278461990) (lf 1409392645)) (node (lf 30239321546759) (lf 8264925054926368129048) (lf 30239321546759) (lf 30239321546759)) (node (lf 8781650092566125297862) (lf 136353804124246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 1004417079669555274) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3539327) (lf 846774594265645106) (lf 5301739535)) (node (lf 4362412049) (lf 7084387479601361141788) (lf 4362412049) (lf 4362412049)) (node (lf 7852433429) (lf 882810539452432392) (lf 7852433429) (lf 7852433429)) (node (lf 16712130743) (lf 8117333079141820743688) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 16913031292) (lf 7748524327043827548220) (lf 10268876947)) (node (lf 16711688377) (lf 954868679756480552) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 81371645861908) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 747674511742386188) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 102264245534736) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221260487139394) (lf 105565330604086) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274535) (lf 860290895269298232) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 8560090972305744085012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 8707800042780114944038) (lf 11208417415)) (node (lf 7046766631) (lf 9150449835259330035736) (lf 7046766631) (lf 7046766631)) (node (lf 16174948559) (lf 8043744299713359953998) (lf 16174948559) (lf 16174948559)) (node (lf 8657969261) (lf 1044957723861254236) (lf 8657969261) (lf 8657969261))) (node (node (lf 1140973577) (lf 963877532842246168) (lf 8117504239017405317170) (lf 1140973577)) (node (lf 16308953267) (lf 116558702215196) (lf 16308953267) (lf 16308953267)) (node (lf 5839151175) (lf 1004400582834143244) (lf 5839151175) (lf 5839151175)) (node (lf 136905775456441) (lf 7453313342881852227592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429659287) (lf 1080987068958376032) (lf 1044938475428446268) (lf 14429659287)) (node (lf 68723839311931) (lf 1008922871206674472) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520916) (lf 1044926379995160614) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067521) (lf 8117414146134136815628) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 131951059927056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13893165191) (lf 136351925076026) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 105015709433912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 8707709960891962720276) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3228009) (lf 8560118005998136262698) (lf 1138699)) (node (lf 15772016811) (lf 8855392002071987912728) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020455122562727954) (lf 9150566961834990714964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011597586640) (lf 6789032397843495747592) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7674566190327676371080) (lf 113262784528424) (lf 8560136028093227171896) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967253) (lf 1062972117002059788) (lf 8120967253) (lf 8120967253)) (node (lf 16980598971) (lf 7748515291257270468616) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349909) (lf 7895891089861657165840) (lf 1044942873474957380) (lf 101715631349909)) (node (lf 1548445) (lf 100067235512366) (lf 1548445) (lf 1548445)) (node (lf 6510321745) (lf 1004413778987139114) (lf 6510321745) (lf 6510321745)) (node (lf 3162371) (lf 945832895347048460) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 9150548910053085855760) (lf 1564823) (lf 1564823)) (node (lf 127557309087940) (lf 8265069192104676802624) (lf 127557309087940) (lf 127557309087940)) (node (lf 7315742763) (lf 122608163913788) (lf 7315742763) (lf 7315742763)) (node (lf 3326269) (lf 909808496374530068) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 6789203551122010554406) (lf 155659)) (node (lf 10805780625) (lf 10200875032) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 131955220676686) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 122608700784708) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944059559941) (lf 3449251) (lf 1062942978333311018) (lf 15944059559941)) (node (lf 131403384971431) (lf 963856087935942684) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933397) (lf 122606687084582) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 6789149491433807593480) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 13826023502) (lf 990893080876646456) (lf 14161240211)) (node (lf 31339772715033) (lf 1116992771199516712) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 1004411578487455764) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 7231790286609372577804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627467) (lf 1080943082922639376) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 8265096203806836424750) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925315) (lf 891810589130145842) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 7748398204264028389396) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 7231970444888118886438) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 100065759117336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 136354072559706) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 1062972121162809418) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 954870333050617872) (lf 7748515314347014651954) (lf 9731956875)) (node (lf 1369129474180055056) (lf 8855274910680699322396) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 64327135043605) (lf 1004423672310235144) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 6789203534629336137736) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537345173) (lf 1117005970372755534) (lf 7674755365147364638780) (lf 10537345173)) (node (lf 1531963) (lf 1116998268757737512) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 860285396503117862) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 8560090967907697573900) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 105562780467216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940565910645915652) (lf 136351656640566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1004411580903374904) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 7231952420594004721684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3473761) (lf 945847188998209574) (lf 1122313)) (node (lf 7046897705) (lf 123155503644696) (lf 7046897705) (lf 7046897705)) (node (lf 16175079633) (lf 9298122896727891165262) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 1062977068226936936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957261) (lf 1135014318682636312) (lf 8560235103986494619698) (lf 5435957261)) (node (lf 133602945163411) (lf 131951865233436) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 1004406080392364044) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200477880) (lf 8560117987306438590472) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14429642887) (lf 1135030264486920288) (lf 891820486144081988) (lf 14429642887)) (node (lf 1423205656064114716) (lf 1008923970718318632) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135028616763703452) (lf 105014501474342) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969217) (lf 7674728317161321299980) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 8265069165716397735952) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 9150566947541339553850) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004648) (lf 1004410481660166204) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227955) (lf 7674728321559367811092) (lf 3227955) (lf 3227955)))) (node (node (node (lf 5033271307) (lf 3178861) (lf 8117414162626811232298) (lf 5033271307)) (node (lf 1053944579064422538) (lf 8855401009271242670104) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361361107) (lf 9298167936022699835476) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 8117197971152999383048) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155217544) (lf 123158389325864) (lf 8117450199120411656248) (lf 936836693155217544)) (node (lf 30239992635415) (lf 819750793317302312) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248956272724) (lf 860278798225293332) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846250171) (lf 8707754990291166740488) (lf 16846250171) (lf 16846250171))) (node (node (lf 720660063086346376) (lf 702640709391581200) (lf 1062958371496099910) (lf 720660063086346376)) (node (lf 1564735) (lf 8855274920576303972398) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1004423674591936554) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3285391) (lf 1044912087149379596) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 9150593946049359642640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127557309087880) (lf 9150539929242110165056) (lf 127557309087880) (lf 127557309087880)) (node (lf 16846266603) (lf 909834889686761540) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 8707800032884510294036) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 8560090982201348735014) (lf 1597575)) (node (lf 15100813457) (lf 1008889885857480728) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 119860995244116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1004418178912763974) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094170578948) (lf 3391869) (lf 7231970451485188653106) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 6862972507520915324956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 122609640030271) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 747672312719130632) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 14362001475) (lf 7305793462074738245692) (lf 46731190542357)) (node (lf 66524816023593) (lf 954865381221548072) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 1004423673115541524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513899808129212) (lf 8117234002149041668108) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1004418177570586674) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 765693308298412052) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764917767) (lf 3293529) (lf 846767997195878438) (lf 4764917767)) (node (lf 127005875298439) (lf 102264782405656) (lf 127005875298439) (lf 127005875298439)) (node (lf 62127843434513) (lf 138553498501216) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 1044957723055947856) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 878287699444989976) (lf 882803391284674610) (lf 11745222795)) (node (lf 1369155863667081232) (lf 7600923335263932383260) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 121510330671253) (lf 74774576095240) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147449) (lf 7674647250169005228040) (lf 8121147449) (lf 8121147449))) (node (node (lf 954848893111279762) (lf 1080980466318344227) (lf 8560226102284798001212) (lf 954848893111279762)) (node (lf 94905178124558541550665754) (lf 14362001448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 860290894061338662) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 7674674273965792755724) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 8855301925681393827856) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 7822284280641524072506) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 1004418177973239864) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 828743703081713684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061028098481635332) (lf 3162467) (lf 1044926380800540710) (lf 9740061028098481635332)) (node (lf 1400875) (lf 7822347312344609701912) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8855446074954330406990) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 127551134302303) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79724190736521) (lf 963877533110681628) (lf 8707854092572713254962) (lf 79724190736521)) (node (lf 1548467) (lf 7896161312436369653788) (lf 1548467) (lf 1548467)) (node (lf 1108007568553853078) (lf 891789698409218060) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 7453331357280361742344) (lf 2056315) (lf 2056315))) (node (node (lf 1677910025) (lf 1135043453861691459) (lf 8117504248913009967172) (lf 1677910025)) (node (lf 12685107357) (lf 1080987063388209192) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 860288695306485802) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 882782500563746828) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 8043735258429244735504) (lf 1319055) (lf 1319055)) (node (lf 13356277897) (lf 9298276008120105762874) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 945860937725395004) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 8707745989688981749780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597722763) (lf 3309933) (lf 8560172049193664806954) (lf 9597722763)) (node (lf 15906349227) (lf 9298140881439586730008) (lf 15906349227) (lf 15906349227)) (node (lf 120410953375891) (lf 9150566962934502342742) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 6124985639985762959368) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 13087719478) (lf 8560181064089500958776) (lf 5570207763)) (node (lf 101717107859607) (lf 927837185984806952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 860285395295158292) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 936823497069035528) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828750302635262088) (lf 7895909104260166680592) (lf 990906275016179792) (lf 828750302635262088)) (node (lf 516143) (lf 7896071250339426730030) (lf 516143) (lf 516143)) (node (lf 843877) (lf 105014769909802) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 6936723450620822208532) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 702645107438092312) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 9150548936441364922432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 945863686705791044) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 8707809040083765051412) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8707908119275567382548) (lf 90117)) (node (lf 4362346513) (lf 8264843990133075312664) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461643) (lf 9150666030031676768320) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941613) (lf 1044942878508122180) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3178869) (lf 8560226092389193351210) (lf 13624270987)) (node (lf 15906349197) (lf 9298239960631389061144) (lf 15906349197) (lf 15906349197)) (node (lf 8929188018558074372242) (lf 9150593986731289870426) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 7305577260705321746440) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 13087752250) (lf 8707800052675719594040) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1080959575597105192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 860290892853379092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 990866692597579784) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 819734300642836496) (lf 8707908153360427843666) (lf 6107389979)) (node (lf 1581121) (lf 116559910174766) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 846774590708875314) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 747678909788897300) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3342673) (lf 7305739406784581795878) (lf 872488965)) (node (lf 417827) (lf 95667712540696) (lf 417827) (lf 417827)) (node (lf 131405666967751) (lf 119861129461846) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 1062972120894373958) (lf 7449927727) (lf 7449927727))) (node (node (lf 85771571798154) (lf 3408255) (lf 8117414167024857743410) (lf 85771571798154)) (node (lf 4362461201) (lf 8855220867485170778140) (lf 4362461201) (lf 4362461201)) (node (lf 6241820693) (lf 1004393985495842824) (lf 6241820693) (lf 6241820693)) (node (lf 16712130803) (lf 7305676339897124077576) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 16643981347) (lf 8707746011679214305340) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 1135009369000722472) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1062972117538930708) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 7674593209172499939340) (lf 2105591) (lf 2105591))) (node (node (lf 33537319477261) (lf 9150368766067990708240) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663171) (lf 9150666020136072118318) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1062972119552196658) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 7674647256766074994708) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 882796794214907942) (lf 13355786375)) (node (lf 1035927981531652230) (lf 7896071238244798824472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716473473078771728) (lf 8043735292514105196622) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 1062964968028889170) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 927848735823216664) (lf 8707773027779420438578) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 9150449837458353291292) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 1004393985764278284) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658034793) (lf 801715508247674888) (lf 8658034793) (lf 8658034793))) (node (node (lf 10268893331) (lf 1117010368419266646) (lf 8707854098070271393852) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 1008919572671741992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890928797) (lf 1004417077253636134) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067577) (lf 7305757406889440149516) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 117657408552976) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 116560715481146) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 1062954527768805432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 7748479269057321205780) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10268778631) (lf 3342691) (lf 8707664936990316838954) (lf 10268778631)) (node (lf 10994736881380117200906) (lf 7896161310237346398232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 9150548947436481200212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1085498367919587536) (lf 5460866824533992112136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817677) (lf 107214866432040) (lf 7231970454783723536440) (lf 114909770817677)) (node (lf 1548437) (lf 8855401011470265925660) (lf 1548437) (lf 1548437)) (node (lf 8120967255) (lf 1004423672578670604) (lf 8120967255) (lf 8120967255)) (node (lf 16980599027) (lf 8707709954294892953608) (lf 16980599027) (lf 16980599027))) (node (node (lf 84122774184073) (lf 7084234350616960499728) (lf 8560280149878373056580) (lf 84122774184073)) (node (lf 12953559197) (lf 1135043453861691432) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 882798991828877354) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 936825696092291084) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 8043744265628499492880) (lf 1564827) (lf 1564827)) (node (lf 14027366537) (lf 131954281152576) (lf 14027366537) (lf 14027366537)) (node (lf 7449976939) (lf 1062954528037240892) (lf 7449976939) (lf 7449976939)) (node (lf 3244349) (lf 7674755343157132083220) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 7231889380094826070054) (lf 90119)) (node (lf 10805813393) (lf 783709901133512728) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576127045770) (lf 117661569302606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639378441600868458) (lf 1062972120760156228) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 8707854088174666743850) (lf 7453250302387237781643)) (node (lf 3154468879) (lf 864776894657396764) (lf 3154468879) (lf 3154468879)) (node (lf 6241820755) (lf 9150666047623862812768) (lf 6241820755) (lf 6241820755)) (node (lf 66528306159701) (lf 8707529810309797806088) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013723795) (lf 1080971125435793466) (lf 945857084602859576) (lf 12013723795)) (node (lf 35737953558569) (lf 12214255656) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 882786897200971796) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 6272559594774731063308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 954842291477217296) (lf 1062977063193772136) (lf 14698127515)) (node (lf 869299194305118368) (lf 136351119769646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 882810542271004722) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 7305676346494193844244) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 8560118003799113007142) (lf 4630618117)) (node (lf 56628540153895) (lf 8855220865286147522584) (lf 56628540153895) (lf 56628540153895)) (node (lf 8191291231262545068174) (lf 138552827412566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 1004418179181199434) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 1597475) (lf 7305793456577180106802) (lf 5301723147)) (node (lf 7583834153) (lf 102265050841116) (lf 7583834153) (lf 7583834153)) (node (lf 64327672045637) (lf 882780300131205128) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 8560054936911655288840) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108257235091) (lf 963883583041880142) (lf 8117459208518689669180) (lf 117108257235091)) (node (lf 16711622809) (lf 963875879145439272) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 122605479559188) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 7231889365801174908940) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 7896044212248988041232) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459212463387459588) (lf 8855301946572114755638) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449927751) (lf 882810542673657912) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 8707664924895688933396) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 936839989743452198) (lf 13355901063)) (node (lf 57728185999399) (lf 113259898847256) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448465) (lf 8265105228598277226574) (lf 14027448465) (lf 14027448465)) (node (lf 7584194641) (lf 1062970465587028060) (lf 7584194641) (lf 7584194641))) (node (node (lf 18143082815497) (lf 1008913529116033048) (lf 8560226096787239862322) (lf 18143082815497)) (node (lf 12550824083) (lf 117658213859356) (lf 12550824083) (lf 12550824083)) (node (lf 7986667603) (lf 860288693293219852) (lf 7986667603) (lf 7986667603)) (node (lf 141303956185273) (lf 7674674271766769500168) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 1117015860944044067) (lf 1062952873937961020) (lf 12282159251)) (node (lf 68723570860061) (lf 1080980466318344232) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 1044957720237375526) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034785) (lf 8560136003903971360780) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939724) (lf 136349106503696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503909063) (lf 138550948364346) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044900) (lf 122607895478328) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326257) (lf 846758101591228436) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1006739467) (lf 3260777) (lf 7231970447087142141994) (lf 1006739467)) (node (lf 12550758539) (lf 9150539907251877609496) (lf 12550758539) (lf 12550758539)) (node (lf 120410953392339) (lf 9298140914424935563348) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 6936606350433440595976) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 116561319460904) (lf 8707709980683172020280) (lf 936828446616682632)) (node (lf 31339772796951) (lf 9150666010240467468316) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510256153) (lf 105012756643852) (lf 6510256153) (lf 6510256153)) (node (lf 16846315739) (lf 8117450172732132589576) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094446217) (lf 8264825971336519286800) (lf 1062957271984472132) (lf 101715094446217)) (node (lf 2072765) (lf 7084387489496965791790) (lf 2072765) (lf 2072765)) (node (lf 8657838161) (lf 945860936517435434) (lf 8657838161) (lf 8657838161)) (node (lf 3187075) (lf 8560280119092047478796) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 9298122862643030704144) (lf 1826967) (lf 1826967)) (node (lf 114362498449544) (lf 9298086860234290741312) (lf 114362498449544) (lf 114362498449544)) (node (lf 8255266891) (lf 891820491177246788) (lf 8255266891) (lf 8255266891)) (node (lf 3350935) (lf 7748569341049868779540) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 6936777503711955402790) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 927825091356852248) (lf 12953329817) (lf 12953329817)) (node (lf 44535523139655) (lf 136353267253326) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 1004413780866187334) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 8117396152626348228658) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 1080949679992406044) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 105014501302310) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681444) (lf 6936723444023752441864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 14227767331) (lf 8707908139066776682552) (lf 14161436819)) (node (lf 66524279136297) (lf 1135007169977434152) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 1004413777510744084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910172) (lf 7305577262904345001996) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111115) (lf 1116971880478474256) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 8855392014166615818286) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 1004411580500721714) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 8117333085738890510356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 7305757421183091310630) (lf 4764803079)) (node (lf 100617059360903) (lf 8855256894083166552088) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 138553095848026) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 122609103437898) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 8117450195821876772914) (lf 9731956871)) (node (lf 1369155863667130408) (lf 9150422815860589019164) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 121510330785989) (lf 1044909887320743944) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 6936777487219280986120) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525703317) (lf 1135020368882270286) (lf 909830486607085628) (lf 117108525703317)) (node (lf 33539064487979) (lf 1135012667535654952) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441811996) (lf 1004400584578973734) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023663) (lf 8707664920497642422284) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 7822284257551779889168) (lf 86322065875085) (lf 86322065875085)) (node (lf 14228693186) (lf 9150566945342316298294) (lf 14228693186) (lf 14228693186)) (node (lf 16577798375) (lf 1004413779926663224) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 7748461254658811691028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 8560280133385698639910) (lf 22541666230281)) (node (lf 7046766601) (lf 131951596797976) (lf 7046766601) (lf 7046766601)) (node (lf 15101206673) (lf 8265123242996786741326) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107217) (lf 1062977070374420584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214731785) (lf 107212853018652) (lf 8707809056576439468082) (lf 2214731785)) (node (lf 1089973376620322962) (lf 136349911810076) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1108007568553951430) (lf 882810539720867852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708339384) (lf 8707691939896383438856) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14429905047) (lf 1117024657037197347) (lf 7674755369545411149892) (lf 14429905047)) (node (lf 1423205656265465884) (lf 1080981565829988392) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135030266232471708) (lf 122606687518758) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8657838145) (lf 7748515293456293724172) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 8855364976076177129488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 9298140900131284402234) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044840) (lf 1004411581171810364) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277107) (lf 7748515297854340235284) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885804043) (lf 3195245) (lf 8560136020396645777450) (lf 2885804043)) (node (lf 1548459) (lf 9150548914451132366872) (lf 1548459) (lf 1548459)) (node (lf 120410819158163) (lf 9150666041026793046100) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 8559919828922833928200) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 136352529055784) (lf 8560172056890246201400) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 837765192095219752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549291054145634328) (lf 1004393986301149204) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846119099) (lf 891787500795248648) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278484) (lf 6862891436130552741904) (lf 8707800062571324244042) (lf 828750302635278484)) (node (lf 532543) (lf 9297996778346138517550) (lf 532543) (lf 532543)) (node (lf 1013431976714698912) (lf 1044957720505810986) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293443) (lf 1062926485658894348) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 9298167898639304491024) (lf 1318945) (lf 1318945)) (node (lf 127557309071496) (lf 9298113881832055013440) (lf 127557309071496) (lf 127557309071496)) (node (lf 15906726091) (lf 1004413780731969604) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 936830094138802196) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 8707664934791293583398) (lf 1204363)) (node (lf 15101075617) (lf 1080947480969150488) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644899552838074382) (lf 123159530176596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 1004423676470984774) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930116) (lf 3416479) (lf 7305757427780161077298) (lf 1206980094371930116)) (node (lf 8781505959233624260750) (lf 7084333436405832597532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 127558314950719) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250566740) (lf 6567806576947399835656) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182728842672787832836) (lf 14362894422) (lf 7674728343549600366652) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 981886979388424232) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 1044916484390510612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548160517701820) (lf 8559955859918876213260) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15944730714125) (lf 7822203192758487072784) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 9150548926545760272430) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1004423675128807474) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 6936777493816350752788) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 7453367402570055188518) (lf 4765048839)) (node (lf 100067236438150) (lf 7896044216647034552344) (lf 100067236438150) (lf 100067236438150)) (node (lf 62128917192721) (lf 136355548954736) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 122609506091088) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 107212584583192) (lf 7674737345251296985138) (lf 13892706443)) (node (lf 1466419) (lf 7822284264148849655836) (lf 1466419) (lf 1466419)) (node (lf 120960574963908) (lf 122604674252808) (lf 120960574963908) (lf 120960574963908)) (node (lf 70926621122665) (lf 7748434226463977652232) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 1117009268907638868) (lf 8707800054874742849596) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 15033172008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 882796792805621798) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 8117396131735627300876) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 9150449830861283524624) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630151012359) (lf 8265006138411358617658) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040911015) (lf 990896933730746424) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 7231970434992514236436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061028098951421958) (lf 3195235) (lf 1062940779310055462) (lf 9740061028098951421958)) (node (lf 32438747488267) (lf 7896134288639582126104) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618231379) (lf 9150593980134220103758) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347153) (lf 127558315049064) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059469) (lf 1008913529384468508) (lf 990889782341763122) (lf 114908697059469)) (node (lf 12685041813) (lf 8265096193911231774748) (lf 12685041813) (lf 12685041813)) (node (lf 9076798001593970114710) (lf 1004411577950584844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 7674692286165279014920) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893641) (lf 1135043458626453624) (lf 8560226106682844512324) (lf 1677893641)) (node (lf 16980091067) (lf 1117015860944044072) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 860290894329774122) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 8707754992490189996044) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 8265096187314162008080) (lf 1564833) (lf 1564833)) (node (lf 15638077639) (lf 113262583201856) (lf 15638077639) (lf 15638077639)) (node (lf 16712016103) (lf 1004418178241675324) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 882786898610257940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3342701) (lf 8707746001783609655338) (lf 10403029131)) (node (lf 15906201741) (lf 8855446045267516456984) (lf 15906201741) (lf 15906201741)) (node (lf 133605092909203) (lf 8855446079352376918102) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 6272559592575707807752) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422740499) (lf 927848737836482614) (lf 8117477220718175928376) (lf 3422740499)) (node (lf 135802102669479) (lf 954858784151683112) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 1004400583371014164) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019261) (lf 8707809033486695284744) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 8855139796094808195088) (lf 8707908152260916215888) (lf 1269787)) (node (lf 1581247) (lf 8265006131814288850990) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 93466273767466) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 7231871355800711905300) (lf 3227913) (lf 3227913))) (node (node (lf 6509830173) (lf 6862891440528599253016) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 9298140903429819285568) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 945863680263340100) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 945837293393559572) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 1044916485195890708) (lf 155653)) (node (lf 6509830161) (lf 8855139800492854706200) (lf 6509830161) (lf 6509830161)) (node (lf 129207314768011) (lf 9298239982621621616704) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408036) (lf 1044957722250641476) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3195253) (lf 8707800044979138199594) (lf 11476885643)) (node (lf 129754989936780) (lf 783712100156768284) (lf 129754989936780) (lf 129754989936780)) (node (lf 8929206032956583854226) (lf 9298167939321234718810) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 7748299118475156291592) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 927848738104918074) (lf 936849885348102200) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1116988373152940072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 846758100181942292) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 8707908112678497615880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 837748699420753936) (lf 1044950570056351826) (lf 10537361555)) (node (lf 4362575929) (lf 117659421818926) (lf 4362575929) (lf 4362575929)) (node (lf 876611) (lf 860290894866645042) (lf 876611) (lf 876611)) (node (lf 3195149) (lf 6567806583544469602324) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 7453313359374526644262) (lf 1409359877)) (node (lf 1368103) (lf 7822203197156533583896) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 123159664394326) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 108859436556358) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3473791) (lf 8560136024794692288562) (lf 1171471)) (node (lf 7583834159) (lf 9297942725255005323292) (lf 7583834159) (lf 7583834159)) (node (lf 7852433477) (lf 860288693024784392) (lf 7852433477) (lf 7852433477)) (node (lf 16712130791) (lf 7453250292487068925960) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046451145187332) (lf 16643981379) (lf 882808888842813500) (lf 10182981046451145187332)) (node (lf 136901614297241) (lf 12885426216) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605909) (lf 81371645599764) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 8560036924712169029644) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 9297942718657935556624) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 105015306780722) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 7748434233061047418900) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 8560199068592405823526) (lf 11208351879)) (node (lf 3825541159) (lf 8265006119719660945432) (lf 3825541159) (lf 3825541159)) (node (lf 1513271053890756624) (lf 8265096221399022469198) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584194665) (lf 1062972121699680338) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187857) (lf 954846689523687448) (lf 909824989048946738) (lf 1187857)) (node (lf 12550856883) (lf 9298023790048298139676) (lf 12550856883) (lf 12550856883)) (node (lf 120960574849172) (lf 860280996711710732) (lf 120960574849172) (lf 120960574849172)) (node (lf 8658034745) (lf 6936804508817045258248) (lf 8658034745) (lf 8658034745))) (node (node (lf 10268893319) (lf 1135024766928781398) (lf 990895279899902012) (lf 10268893319)) (node (lf 1548349) (lf 1117005965339246632) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 1004418176765280294) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 7674692288364302270476) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 119856431841296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14430101703) (lf 123157785346106) (lf 14430101703) (lf 14430101703)) (node (lf 1908841) (lf 1062950674377728056) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 8117414150532183326740) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10268844169) (lf 3178857) (lf 801734199945347114) (lf 10268844169)) (node (lf 12550791339) (lf 8043735262827291246616) (lf 12550791339) (lf 12550791339)) (node (lf 102157552558725185994768402) (lf 9298122900026426048596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837136) (lf 6124949611188743929864) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114909770817673) (lf 1597480) (lf 7674692312553558081592) (lf 114909770817673)) (node (lf 103366442500244) (lf 9298140883638609985564) (lf 103366442500244) (lf 103366442500244)) (node (lf 6510272537) (lf 1044957718492545036) (lf 6510272537) (lf 6510272537)) (node (lf 16980599019) (lf 846751504521461768) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462601) (lf 83572547584016) (lf 990899677946413124) (lf 101715094462601)) (node (lf 16980123837) (lf 6863008546213539004462) (lf 16980123837) (lf 16980123837)) (node (lf 1827023) (lf 1004410480452206634) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 8560235083095773691916) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 8265105194513416765456) (lf 1826971) (lf 1826971)) (node (lf 15637979273) (lf 136352327729216) (lf 15637979273) (lf 15637979273)) (node (lf 8255283307) (lf 1062972120223285308) (lf 8255283307) (lf 8255283307)) (node (lf 3277117) (lf 8560199058696801173524) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 8560054953404329705510) (lf 155655)) (node (lf 12953329821) (lf 819738698689347608) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173196812426) (lf 119860592590926) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1639378441399517284) (lf 107764958265412) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155085) (lf 3342709) (lf 8707908131370195288106) (lf 1155085)) (node (lf 7449468971) (lf 10469310492) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 9298276037806919712880) (lf 5704933445) (lf 5704933445)) (node (lf 68727329415253) (lf 666607519426314248) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161207443) (lf 1135014320964337722) (lf 8560280143281303289912) (lf 14161207443)) (node (lf 35737953558553) (lf 1008906378532012072) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 1004410478975811604) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180253) (lf 6567707499954620760076) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 963849490866176016) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151800) (lf 138550143057966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 882803389875388466) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 7453250299084138692628) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 8707691956389057855526) (lf 4630683653)) (node (lf 56628540203047) (lf 9150368770466037219352) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 123159932829786) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 1004423676739420234) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 878285499884830736) (lf 7453367409167124955186) (lf 5301723143)) (node (lf 7583637521) (lf 7822257242551085383708) (lf 7583637521) (lf 7583637521)) (node (lf 51132995510293) (lf 1004410478170505224) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 8707628889501600137224) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 1008919579315667022) (lf 8560181066288524214332) (lf 10537312403)) (node (lf 136902151184537) (lf 1008911876090232872) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555767837) (lf 860280998456541222) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 6936777489418304241676) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 8264979093723850162192) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221259480481796) (lf 9150449851752004452406) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798663) (lf 1004410481391730744) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 801722105317441556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8560235097389424853030) (lf 13356032135)) (node (lf 57727112241161) (lf 116558433779736) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353743) (lf 8855401038958056620110) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584161873) (lf 1062972122370768988) (lf 7584161873) (lf 7584161873))) (node (node (lf 1140957193) (lf 1080971123154092056) (lf 8707800049377184710706) (lf 1140957193)) (node (lf 16308986035) (lf 119857237147676) (lf 16308986035) (lf 16308986035)) (node (lf 5839151127) (lf 1004403881369075724) (lf 5839151127) (lf 5839151127)) (node (lf 140754200477928) (lf 7748461248061741924360) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14429642899) (lf 1117015860944044099) (lf 7453376426261984362564) (lf 14429642899)) (node (lf 68723839311901) (lf 1117009263874179112) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811344028) (lf 1062954526560845862) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034753) (lf 8707709956493916209164) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414155484147122316) (lf 138548129792016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430036103) (lf 9298113878533520130106) (lf 14430036103) (lf 14430036103)) (node (lf 108807751488355205487820840) (lf 882810542942093372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 7305793440084505690132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1812045835) (lf 3309929) (lf 7305757423382114566186) (lf 1812045835)) (node (lf 15772115115) (lf 9298113859841822457880) (lf 15772115115) (lf 15772115115)) (node (lf 133605092925651) (lf 8855446078252865290324) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986913395) (lf 7231754255613330292744) (lf 7986913395) (lf 7986913395))) (node (node (lf 936836693155233932) (lf 117660831105064) (lf 846777892800528440) (lf 936836693155233932)) (node (lf 65424767508531) (lf 9298239962830412316700) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120868889) (lf 76973599350796) (lf 8120868889) (lf 8120868889)) (node (lf 16846315707) (lf 8707745983091911983112) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349897) (lf 8855121781696298680336) (lf 936857581929496646) (lf 101715631349897)) (node (lf 16980091037) (lf 102266258800686) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095471648) (lf 1004418177033715754) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 8707854071681992327180) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 8855419019271705673744) (lf 1564815) (lf 1564815)) (node (lf 1044949476048404616) (lf 8265096213702441074752) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7181262891) (lf 891820484734795844) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 8117504222524730900500) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 7231925408891845099558) (lf 1138823)) (node (lf 15100813465) (lf 954846689523728408) (lf 15100813465) (lf 15100813465)) (node (lf 61028197556295) (lf 138552290541646) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517101) (lf 1004417079401119814) (lf 16980517101) (lf 16980517101))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 8560118010396182773810) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 1116978477548240924) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 122608700391487) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681428) (lf 8117315064743311228936) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 1044936276405190712) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 864793387331960872) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 1004417076045676564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910140) (lf 7453151215494289850380) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 1134986279256391696) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 9150539919346505515054) (lf 1597507) (lf 1597507)) (node (lf 133056612319426) (lf 1004413779524010034) (lf 133056612319426) (lf 133056612319426)) (node (lf 3178773) (lf 8560054943508725055508) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3227993) (lf 8117414160427787976742) (lf 2617368583)) (node (lf 127005875364007) (lf 9150404799263056248856) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192783) (lf 131956428636256) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 1004418179583852624) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 1008913528579162128) (lf 8560172053591711318066) (lf 11745239183)) (node (lf 1369155862459121680) (lf 9297996768450533867548) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 121510330785941) (lf 1044957718224109576) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 7231925392399170682888) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295441557) (lf 963886881576763476) (lf 7748569363040101335100) (lf 14295441557)) (node (lf 67624059232299) (lf 13825065000) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890978005) (lf 860288695038050342) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023647) (lf 801717707270930444) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 7896071233846752313360) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 105565599039546) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1004417078461595704) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 8117396136133673811988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 8707854085975643488294) (lf 9739988966106397196292)) (node (lf 57728185999369) (lf 136349643374616) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948497) (lf 9150566958536455831630) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 127551134302271) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957257) (lf 878301993364799516) (lf 945853786067976242) (lf 5435957257)) (node (lf 1515699) (lf 138548935098396) (lf 1515699) (lf 1515699)) (node (lf 999917328870719638) (lf 882782499154460684) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 7231970428395444469768) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7896026202252887867526) (lf 1117024662070427760) (lf 8707773037675025088580) (lf 7896026202252887867526)) (node (lf 12953559227) (lf 1117010363385823272) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 860285396771553322) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 8560172032700990390284) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 9150512881256066826256) (lf 1319067) (lf 1319067)) (node (lf 14027382981) (lf 9298167921729048674362) (lf 14027382981) (lf 14027382981)) (node (lf 13282196226605860028456) (lf 1004413780195098684) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309875) (lf 8117450179329202356244) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2885902347) (lf 3244397) (lf 7453367404769078444074) (lf 2885902347)) (node (lf 1400973) (lf 8265123213309972791320) (lf 1400973) (lf 1400973)) (node (lf 133604958691475) (lf 9298276022413756923988) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896979) (lf 8707493781512778776584) (lf 7986896979) (lf 7986896979))) (node (node (lf 1543675923) (lf 13087653934) (lf 882806689819557944) (lf 1543675923)) (node (lf 101717107957927) (lf 864786790262095912) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248285167640) (lf 860280997248581652) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9298289549712696230074) (lf 7748542312855034740744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828746454143238280) (lf 7084252365015470014480) (lf 1044946172009840714) (lf 828746454143238280)) (node (lf 516155) (lf 105564793733166) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 1062954526829281322) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 6567788569145960087572) (lf 3326211) (lf 3326211))) (node (node (lf 2214830105) (lf 9150666003643397701648) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 936856487451033668) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 8117513229723985657876) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3211601) (lf 801732000922091558) (lf 1597579)) (node (lf 8265006124671490523280) (lf 1116976278524985368) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 114912858300615) (lf 131955623329876) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 1044943972181205062) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 3539325) (lf 7453331380370105925682) (lf 9731940491)) (node (lf 4362461225) (lf 95667980976156) (lf 4362461225) (lf 4362461225)) (node (lf 64327135158293) (lf 860264503768612872) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 6789167505832317108232) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980732527781374738436) (lf 14631329882) (lf 7748515319844572790844) (lf 83418980732527781374738436)) (node (lf 66524279021593) (lf 1008908577555300392) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 1044957719029415956) (lf 1810525) (lf 1810525)) (node (lf 1153060608667254972) (lf 8707529812508821061644) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 33537051025429) (lf 7895990169053459496976) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 9298140893534214635566) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1044957721042681906) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 7231925398996240449556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 7674728331454972461094) (lf 9597689991)) (node (lf 126456052433063) (lf 8855274908481676066840) (lf 126456052433063) (lf 126456052433063)) (node (lf 1513271053890756686) (lf 138554572243056) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 1004423677276291154) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 878301993096364056) (lf 7748524321546269409330) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 7896071240443822080028) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 990909030104334484) (lf 860268902083624972) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131113) (lf 8117369107938839773192) (lf 8121131113) (lf 8121131113))) (node (node (lf 3691192343) (lf 981902379597906006) (lf 936852084371357756) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 16107044904) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733455517) (lf 1004410480183771174) (lf 121510733455517) (lf 121510733455517)) (node (lf 1827007) (lf 8560117989505461846028) (lf 1827007) (lf 1827007))) (node (node (lf 121506840682637) (lf 9298023783451228373008) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 8855301948771138011194) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 1004423675531460664) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 7305757411287486660628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061028098951421956) (lf 3228003) (lf 6936777505910978658346) (lf 9740061028098951421956)) (node (lf 10994520702000933650442) (lf 8043708241229526974488) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63228026200147) (lf 9150666037728258162766) (lf 63228026200147) (lf 63228026200147)) (node (lf 141303419314385) (lf 129755190820972) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114908697059465) (lf 1080971123422527516) (lf 8707908135768241799218) (lf 114908697059465)) (node (lf 1466517) (lf 9150539909450900865052) (lf 1466517) (lf 1466517)) (node (lf 6510272597) (lf 945860934504169484) (lf 6510272597) (lf 6510272597)) (node (lf 8389615675) (lf 7748479262460251439112) (lf 8389615675) (lf 8389615675))) (node (node (lf 3825410069) (lf 5756068777307456864272) (lf 8707800059272789360708) (lf 3825410069)) (node (lf 1581245) (lf 1135030259721961512) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 1004406082405629994) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 891789699818504204) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 8855391997673941401616) (lf 1826977) (lf 1826977)) (node (lf 14027382921) (lf 116561118134336) (lf 14027382921) (lf 14027382921)) (node (lf 16712081641) (lf 990896933999181884) (lf 16712081641) (lf 16712081641)) (node (lf 3506491) (lf 7748524305053594992660) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476770955) (lf 3285391) (lf 882798993238163498) (lf 11476770955)) (node (lf 1548429) (lf 9150593950447406153752) (lf 1548429) (lf 1548429)) (node (lf 133605361344659) (lf 9150593984532266614870) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 6567707497755597504520) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570224147) (lf 1008913531129298998) (lf 8560199078488010473528) (lf 5570224147)) (node (lf 135801968418983) (lf 963865983540641832) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 860288693830090772) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558125) (lf 945830696323792904) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 9150287701274697891856) (lf 1044949470544724048) (lf 3959660571)) (node (lf 1564859) (lf 8855301942174068244526) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 122606955954218) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 7674593213570546450452) (lf 3260681) (lf 3260681))) (node (node (lf 2214797329) (lf 7084252369413516525592) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 8855446067257749012544) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1004418178778546244) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 8560280123490093989908) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 1062930883705405460) (lf 286725)) (node (lf 6510092321) (lf 9150287705672744402968) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212802) (lf 9298276011418640646208) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408036) (lf 1062957277017636932) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3228021) (lf 936842188766707754) (lf 13624369291)) (node (lf 1433647) (lf 819740897712603164) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 9298239996915272777818) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1126035163082014898) (lf 8117233999950018412552) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12013707411) (lf 981891933633462330) (lf 8117513249515194957880) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1135002771930857512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 1004406080929234964) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 1044909888126124040) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 864770297587630096) (lf 8707908158857985982556) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 123156980039726) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 846774592856358962) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 6936741465019331723284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 7674674288259443916838) (lf 4630585349)) (node (lf 30239724216359) (lf 7895990173451506008088) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 131955757547606) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 122608835002438) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3506559) (lf 8707709977384637136946) (lf 3154255887)) (node (lf 7583686673) (lf 7084369465202851627036) (lf 7583686673) (lf 7583686673)) (node (lf 5704818709) (lf 846751500964691976) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 7748398197666958622728) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 16644595832) (lf 7674737350748855124028) (lf 86321931657363)) (node (lf 12953526425) (lf 927847081589604392) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 105013293514772) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 8707610877302113878028) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 7084387473004291375120) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 7084387493895012302902) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 122607492825138) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 8117369114535909539860) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 8560226090190170095654) (lf 13355835527)) (node (lf 2751782921) (lf 8855301930079440338968) (lf 2751782921) (lf 2751782921)) (node (lf 15101206735) (lf 9150539936938691559502) (lf 15101206735) (lf 15101206735)) (node (lf 70926084186193) (lf 122609640308818) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9346855575561) (lf 954870333587488792) (lf 7748569357542543196210) (lf 9346855575561)) (node (lf 12282388627) (lf 113260167282716) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 860285394758287372) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 7231952413996934955016) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282175639) (lf 1117012567442522202) (lf 8707908141265799938108) (lf 12282175639)) (node (lf 35738222026781) (lf 963886874261880872) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 1004423674323501094) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 7748479264659274694668) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 123154966773776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 131953878499386) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 1062972119954849848) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 8560136008302017871892) (lf 3211569) (lf 3211569)))) (node (node (node (lf 83572548509830) (lf 3211625) (lf 6936804527508742930474) (lf 83572548509830)) (node (lf 11745452171) (lf 8265096191712208519192) (lf 11745452171) (lf 11745452171)) (node (lf 102158438002440724053245970) (lf 8265123246295321624660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731804368) (lf 6567671468958578475016) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 720655664502898824) (lf 113254932480035) (lf 8117414170323392626744) (lf 720655664502898824)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 8120885273) (lf 1062954524816015372) (lf 8120885273) (lf 8120885273)) (node (lf 16980599003) (lf 7453367386077380771848) (lf 16980599003) (lf 16980599003))) (node (node (lf 88520954912905) (lf 7822104113566684741648) (lf 8707908145663846449220) (lf 88520954912905)) (node (lf 139101174472861) (lf 7084369475098456277038) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 1004411579963850794) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 8707809035685718540300) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237135) (lf 8855401004873196158992) (lf 1237135) (lf 1237135)) (node (lf 15638077577) (lf 138551351017536) (lf 15638077577) (lf 15638077577)) (node (lf 7315742795) (lf 105015977869372) (lf 7315742795) (lf 7315742795)) (node (lf 3309885) (lf 8707773011286746021908) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286727) (lf 3195211) (lf 765703203903062054) (lf 286727)) (node (lf 15100813469) (lf 864774695634141208) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 123159127523406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868452) (lf 107759924928580) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 15944059559947) (lf 3252619) (lf 1044928579823796266) (lf 15944059559947)) (node (lf 96218744414351) (lf 954848888546983964) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433491) (lf 122605479125012) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 6567788562548890320904) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 13087801408) (lf 8707854095871248138296) (lf 12013756563)) (node (lf 66524816023607) (lf 1080963973643681832) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139035) (lf 891794096455729172) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224653533) (lf 6936642381429482881036) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 1008885487810969616) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545760) (lf 9298086850338686091310) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990891) (lf 1004410480989077554) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 7674611227969055965204) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3342675) (lf 828753598686363686) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 7084369463003828371480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 131956025983066) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 1044957722653294666) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 13087408144) (lf 7674728338052042227762) (lf 5301985295)) (node (lf 7583834129) (lf 8264979100320919928860) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045589) (lf 1004411577682149384) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 765686711228645384) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 1080977173353726030) (lf 891816088097570876) (lf 14295408787)) (node (lf 1116998273120780440) (lf 1080969471201902632) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725987057693) (lf 1004396186532397094) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 7231925394598193938444) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 9297996761853464100880) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 9298023804341949300790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 891817741928415288) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 6936804515414115024916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 8707809049979369701414) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 117657945423896) (lf 3825541129) (lf 3825541129)) (node (lf 123709085573265) (lf 9150548944137946316878) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279995991999184976) (lf 122610311397468) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44531361882121) (lf 1116999920173121560) (lf 936846586813218866) (lf 44531361882121)) (node (lf 16308920467) (lf 123155772080156) (lf 16308920467) (lf 16308920467)) (node (lf 7986667591) (lf 860290892316508172) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315186360) (lf 8117396129536604045320) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159239) (lf 1117015865977405536) (lf 8707755023276515573828) (lf 12282159239)) (node (lf 1423205656265465914) (lf 1135023662652096552) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1135030266232520860) (lf 1062972118746890278) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 7453367388276404027404) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615890572) (lf 7896134284241535614992) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503777927) (lf 8265105217603160948794) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040680) (lf 882808887433527356) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195187) (lf 7453367392674450538516) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2885787659) (lf 3342697) (lf 7748479281151949111338) (lf 2885787659)) (node (lf 15771984011) (lf 8265105198911463276568) (lf 15771984011) (lf 15771984011)) (node (lf 118211795902611) (lf 9150593983432754987092) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255348851) (lf 7305541231908302716936) (lf 8255348851) (lf 8255348851))) (node (node (lf 936836693155233928) (lf 123151745089571) (lf 7748515317645549535288) (lf 936836693155233928)) (node (lf 65424767508519) (lf 9298275991627431346204) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967193) (lf 122604942688268) (lf 8120967193) (lf 8120967193)) (node (lf 16846250203) (lf 882780301540491272) (lf 16846250203) (lf 16846250203))) (node (node (lf 6789122479188201341064) (lf 9150269686876188377104) (lf 1044943972986585158) (lf 6789122479188201341064)) (node (lf 16980091037) (lf 7822257252446690033710) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 990896932791222314) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260675) (lf 8707908114877520871436) (lf 3260675) (lf 3260675))) (node (node (lf 1826959) (lf 8855446040869469945872) (lf 1826959) (lf 1826959)) (node (lf 127556637982856) (lf 8855392024062220468288) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040960235) (lf 1004411581708681284) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 8560226080294565445652) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 7674647266661679644710) (lf 1204359)) (node (lf 12953329809) (lf 963853888912687128) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 117661971955796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573168874) (lf 945864779774967878) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1206980094371930122) (lf 3375485) (lf 828760195756130354) (lf 1206980094371930122)) (node (lf 1071961176664260750) (lf 1134992876326158364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 122608834625599) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 8560036922513145774088) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 14362001443) (lf 1062950674914705464) (lf 1220629)) (node (lf 35737953443865) (lf 12482723880) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 1004418175557320724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 7748299120674179547148) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618171440365453450) (lf 7084333429808762830864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1004417078058942514) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 8707628896098669903892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 8560136018197622521894) (lf 4764852231)) (node (lf 127005338427527) (lf 7084387477402337886232) (lf 127005338427527) (lf 127005338427527)) (node (lf 53331750412305) (lf 136354475212896) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 1004423677142073424) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 8707746006181656166450) (lf 13892722831)) (node (lf 1369155863667130384) (lf 105563585773596) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 117112149942421) (lf 1062924286098661384) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7305712368694143107080) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 1008922877850550356) (lf 8117504244514963456060) (lf 14295474325)) (node (lf 67623924949035) (lf 14227767336) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1004403883113906214) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 6936804511016068513804) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230797) (lf 8265006115321614434320) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687948871) (lf 7600923351756606799930) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 945860937456959544) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 8560117993903508357140) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 8707908129171172032550) (lf 9740061023700435124228)) (node (lf 10920940896786378440712) (lf 138548666662936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1080987069898670224) (lf 9298140911126400680014) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419347177) (lf 127556167565416) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 82209907356971112272592904) (lf 13087506460) (lf 8560280139982768406578) (lf 82209907356971112272592904)) (node (lf 12416606357) (lf 9150512887853136592924) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951382) (lf 1004410478438940684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200363192) (lf 7305757404690416893960) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1253401) (lf 1135039060579942512) (lf 909834884653596740) (lf 1253401)) (node (lf 1548475) (lf 1008926169741606952) (lf 1548475) (lf 1548475)) (node (lf 794719) (lf 1004400584847409194) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 8707745985290935238668) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 7896161305839299887120) (lf 1319063) (lf 1319063)) (node (lf 15637995717) (lf 9298239979323086733370) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803303) (lf 1004417078730031164) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326259) (lf 8560172037099036901396) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033517067) (lf 3260781) (lf 7674728333653995716650) (lf 5033517067)) (node (lf 1941675) (lf 9150566928849641881624) (lf 1941675) (lf 1941675)) (node (lf 133605361377491) (lf 8265123247394833252438) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896947) (lf 630578722407284744) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 878304194132918326) (lf 8117459206319666413624) (lf 3422724115)) (node (lf 101717107957911) (lf 11677319208) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956256280) (lf 1004396185324437524) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2072701) (lf 909801899304763400) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278472) (lf 85771570872336) (lf 8560280156475442823248) (lf 828750302635278472)) (node (lf 516151) (lf 7822284274044454305838) (lf 516151) (lf 516151)) (node (lf 1153045214564843680) (lf 1062972119015325738) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178761) (lf 6789149498030877360148) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 9298239956233342550032) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 8855401031261475225664) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 1004417079266902084) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 8560235087493820203028) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 6936804525309719674918) (lf 1597587)) (node (lf 319523) (lf 1134990677302902808) (lf 319523) (lf 319523)) (node (lf 131405666967755) (lf 136353669906516) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960527) (lf 1044957722384859206) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537246859) (lf 3359103) (lf 7674692309255023198258) (lf 10537246859)) (node (lf 3154452497) (lf 7600842270470639566876) (lf 3154452497) (lf 3154452497)) (node (lf 6241820741) (lf 1004384089891045384) (lf 6241820741) (lf 6241820741)) (node (lf 7986798647) (lf 6936741458422261956616) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046451145187346) (lf 15033983072) (lf 8117450201319434911804) (lf 10182981046451145187346)) (node (lf 12953526455) (lf 1080966172666970152) (lf 12953526455) (lf 12953526455)) (node (lf 53332555817045) (lf 1062954525352886292) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 666609718449569804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143888187405) (lf 8264925050528321617936) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 8855446057362144362542) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1062954527366152242) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 7305712375291212873748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 8560172046994641551398) (lf 10134560903)) (node (lf 126455515504774) (lf 105563317338136) (lf 126455515504774) (lf 126455515504774)) (node (lf 1513262256791076880) (lf 138555109113976) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584211053) (lf 1044950569250971730) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706439) (lf 878304192119652376) (lf 8707755013380910923826) (lf 13892706439)) (node (lf 11289920815357227327522) (lf 8265006121918684200988) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 120960574963860) (lf 1004384090159480844) (lf 120960574963860) (lf 120960574963860)) (node (lf 66528306077753) (lf 8560090965708674318344) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 8560235109484052758588) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 16643981352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 1004411579695415334) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 828739305035202572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 113259361976336) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 9150449853951027707962) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 1044940129259290680) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 7453331363877431509012) (lf 3260715) (lf 3260715)))) (node (node (node (lf 84122371432583) (lf 3260771) (lf 7231925411090868355114) (lf 84122371432583)) (node (lf 10994736881380318601250) (lf 8265069170114444247064) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026216531) (lf 8043744303011894837332) (lf 63228026216531) (lf 63228026216531)) (node (lf 9445818464107210014928) (lf 129750157590623) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88520417976457) (lf 1116999920441557020) (lf 1044932977870307378) (lf 88520417976457)) (node (lf 1548473) (lf 9298113862040845713436) (lf 1548473) (lf 1548473)) (node (lf 8120885333) (lf 945832893937762316) (lf 8120885333) (lf 8120885333)) (node (lf 8255332443) (lf 8117414143935113560072) (lf 8255332443) (lf 8255332443))) (node (node (lf 2214797321) (lf 684626310882066448) (lf 8117513256112264724548) (lf 2214797321)) (node (lf 12953559197) (lf 1117024657037197352) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 882798990016897066) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 8560226075896518934540) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 9150539902853831098384) (lf 1269911) (lf 1269911)) (node (lf 15637995657) (lf 117660629778496) (lf 15637995657) (lf 15637995657)) (node (lf 136355549880550) (lf 1004423675799896124) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522875) (lf 8707754996888236507156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13624254603) (lf 3457393) (lf 8707755008982864412714) (lf 13624254603)) (node (lf 1941693) (lf 9298167903037351002136) (lf 1941693) (lf 1941693)) (node (lf 8929206034056162730178) (lf 9298167937122211463254) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 6936642379230459625480) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 1080971125167358006) (lf 8117504242315940200504) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 981880382318559272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 1004403881905946644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926889558077) (lf 8560280116893024223240) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107144219) (lf 9297861653864642740240) (lf 1062963869054238800) (lf 6107144219)) (node (lf 1564855) (lf 9150449847353957941294) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 860288695843356722) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 8560036929110215540756) (lf 3293449) (lf 3293449))) (node (node (lf 4362346521) (lf 85772107743256) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 9150593972437638709312) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 990899676537126980) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 8707854076080038838292) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p35832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22443ec5303a39a0b02980d2f50d2d4bfe3168660a5fb099419e52fb842203ba97cc69725ef0ebc97ac7fd11154bce07b92c8a5e308341c852ef84260e42976c79d11154bae02292e5047d47660c991d8a5d3010402683eea5cf01342e083d2a5cb02f405c8020875f0e5c1d752e386fe1aa40a38302a5c315042ba52df891e12a42528fd2a5bb1b9c29f871689070e9424152db895212947bd52d9870202d48ed52d782924afa96ac193016207c2969c1fb10ae06bc3d3c7f30f4d4b46032821102dd1ba6374833ea59b13a426f8b5094df13b427484df14dd189e31486270b2928be1bf814705fd283651792cd141e0c3c50652cd86360c545844a2f863a0c4c18c8a2e9d0f02840e64e71a59a39c40d481ab1cc539c674381a51ce14b3e2db85dea59b39fc73581a71dbd4b2e7ed849122c14b261cb802d024249941d74b1196622a541a38b2089071a142414a35962228d2963c3a5073e1302962c187013e0712961d0391f06069479452c18eae185438a52bf8ac61abc1e584d8a57b158c8d292a90d5e136295dc21502e5120e0898482a5730e8c2ff8594a56f163400c824086830df41a052b58082019a959c48508fe053426c4e79842a15d25d6c5e900de161c13088630f871fac3e14b11975a0c5c1868b10975b2cc41888bac9ccb3a4c73c81a51cc928d651a8a1d06162922958c01900cd4abe95292a8a55b04e4955c01700cd4aa60208240a54f15842b1847ea54b16fc2dd873ea547099419f42c184460b02950c2a716fd4a7e1d2810909054a765f28ad3068e2f2294dc5e9044247fa94cc75b071d4a5e1d28482a52b184c2ca52938b4e00cc2e88059252321b43bfc8490efd4a3e821802b1e514a362db823ca5170dec1098361071d0d0e1be8342a5130df43748342a50f082c05080ec85330e0414c528586f608341c552838b36174212ec22100de0972940c29524ff18d4318859487570e5c1d5527d844201bc131457788a21d8c2bb527b87e60fbc21183d287271d9c1c952798b360eba93bd1c10f0539a606880d51cd149d66178c3d0a4230d2939c7450e1149c60a484d6a4df00ac1d8526d83aa077c0b8526b844201dc13143b18b3e0ec23fec8490ff949a60ea81df02ed1e76424879ca4cf0c7434b52658ffe1e7e3f5879ea4c716242c586f4a34b17048d2526186f61d9c10d838ea4bf1d9c10d8390a4bb02d4076525b86ce49663ad8390a4af1d241c352558aae1d3c21d856ca4a7085c1c8471d8142027c38e8045004149461cb859f0759493e2ce87030c19493633984a901ee0484160924b81e21e52924c6e50eaa1cfa923c3a10aca158c1e941798ece05e2922c6c90d961cfa921c15b09520482920c07704c11f361338269081903c644987cc81d703c40ec80ea932f0a84155899682f3157c10d857682eb05d40eb8178a47f04d4262523d8226121a91dc027075a015491cc7790fed48de26e84e5149948d601383aca4670e8402380c107a548c617a91a4a45f00848d482d1060548b603f8408a45710ec21a89be835b155c2b681ad109a1e8e44d87a28dcb1b943718594a453085c05a80eea44f01fc20552258bf6101c3758594a4470dec1c9522182fe140a216c565018210b290fc07f0819487637584710a2d486e1b7871aa4331fbc429c85510a5485e1b28714a42b176c3665213816a073e10b80e6839b07340ea81cea3ff161c8ff860ca42312c407b8122a41f0c5c1888ba8a41b16bc01d83c2a41708440bb4779912a1de2904c62d0cc91b5e22c84ba8da71b5c39186d2a40f1c0430652058046033c04a52038ed61fd2900c58723ff21c44498858a3fb1c042578698a3f7179c30451f98bd218228fbc7030c1547d61048172a3e70eb48f8c60d23df1fe443ac88f10e947ae38186988f7347ac3dc47718ee2222434c51ed8d66054c181480d901a47ae44987f4a3d3069c04c51e782ce058c0f851e58b4200b425883b0a3c7127407c8122a3c31acc0a984d68f3721f43cd51df834e026a8eec62b0cc9476e3168298a3b31b9c28b51d78abe15da8e9c3a323a519a617c860f80920902305c60f0af6182a331c6630e4a19a28eac5e70c19474e2ff8089081547467e582df1f71473e378833e8207041408181f0a39b1f344498882885b18dc21651cb870218dc14c51c987020a5a8c9c5650c6e10c238ec1b30372027c0f8810323251c6e38d87210e39464e0518021036606e48c951c7809600828dac009000646d28e2c565085920264248808a36346c43dc4801912620323b5c76b1001470e00380010b5208ba8dbc007000a46da8e0c8930f7146fe00380030bd209828dec14903e146ee2f485e720e920ae3b8882aa373169c1e048678ba21db63b68866a36f0ccc33982c28fa71dc43e948038eda200a8dac5e707f546ce35e85d0a363224c43847b3912a1eca149c38105251ec644987b0a35f1f443dec88f0f7946b62d485d08f2321444408790a35705340a88020a353053c0a58020a34f05140a1802087230dec1c851a5809a090244bc7db1142225a8d1c4eb09d2137453951a193be276c27189d6a33f19343259112a33b075c0ef81caa337295461b84e5185146663948727036a06ec0f8519783b207840e551958c9619348a35193809207c28c8c2a5055e268a7fac48d093e3fd28c7c397094e0eaa8c6c207070d) (ReplayFast.packedGroup 6 0x4ed63c687fea7671db43fb53b1a32e072c074806127314ebe9708020a75b4b8403353ab83c203ba9d4c2190aed4e9e0c5853903954e9605880eca74720f442653a18ec6475a9cfc1d923ad4dee3ab861524114de69bd8265072207540ec9378a73b1cb49ae539b8eca494a99ac75926694dce0be9372a73306140c38020a72f052426c537386964dca92cc21724b14e56104813324da07129c9c72306094e4604c938f8c1a4e363c6887aa7171aac39f467f8cfe1cfa9c4c20d270f1d941c853858e4a0a629c1c02b01314e063788342a6ff09949ae81e12511188e0fb937d0696188a14dc233060a1ccc14d537d8a5e1d1c2b6537b84ca1c84392834303c24d729bcd35d26ef1cb41a1537582fa4dce36e833aa37b158c8de53718eca199a9b7c1270041205e40b8860a6db14dc2ba536ba3520c129b4c0af08314d9e379851aa6cb0274010469f8a36146423585528c471b740be83750a5e1d1c0fd8557109621343ed87a311120cec19c81af03621c2c384923500de17a433980f70c1221c48e080f110b20984160869f0c46217a9b1c21101cd4d860a38302a6bf02d49aec26523914d6e3d187aaa6b31c2c9abc7a711394d560c18502a6a702d4943535183b2079c0b8534f828e0c129a6c3c70b294d2e020823ea6334c642b653498b6e08fa9a3c20f23ad4d160c58518a687078407453418db6140a99fc2090266071a99ec3c508554cee08c81aea6731ccc26c5337816a472299ac54526494cce05a9322a43348642b65331828e05ca997c6e70a314cb63b487f4a65708642ba532988a64c9e10c91d6a64b083c2ba53238c5a4722990c63723911ebe3cf87aea63f20ac3fd531d8db6140298dc1e702ed4c66385888910994c5e219856c87270dec1c953158ffa1eb23e1c7c30f5d4bf61069222a5c300f401f81f0a5ab1dcc3d652cb8b6a177a959c21324454a8e0e98860a503005403352798b424be292bc3c509b1224e36d8892a49b00b497c524388aa198a920c62d052948ee3ef8856a46b1c242ce870a975b08845d6522f874a4aca912c37f245d47ce1cb91f2a4430e049405215844649320d6c1fb035948461cb923aa40f019490551fda5be4b2a8efc025248546e601491dea31f16748fe518d8b3a481a51ac37d25f928362af92e0932f158496a48a9804e49e2453c381254522965068a3491470ab44cb48a186e6495a1d8c3970761226e1cb9234913317b492048958eca19923e6c3a30f99224e2ac9220911f0e648dc48818746489242ac02d242121263529214857b088c15e425f8442097a131c22104c5098611082608adb155c2b643bd87320ef21e1c39907850bce1bb82f28463087c118422f843e08ba1fdc39b07f50b0e11182c2857f088c15f484186e646321c3c373070d0eb61cb83ac8fe700b48c743a9872e0ea2233c39d08cd0efe1cc83be87830e641e04463873a118a232c39d08c9140e2ac8502882f157420b44ff8ab213fa3d4c7f30f511fc63f987f08fbf1fcc3ef41d390aa074a3d2c8550f49205e42a88168fd72154420479390aa1e4a009c7eb00251fa63f587e88f971fac3e5478d8fd61e323c0c7eb0f011f5e3f587d68ee721243b94839909220e2410c84910411e2e424878a905b2124416487f910221fa40ac8811029222644d8898907b226c41e485f9142217a3bac8a10ee9204e45088128fb722843ed487d90fa2222423c87d108d20de43e88368fcb21f43f24845911e211240fc88f103d204644788108fc7223c3f147c9911e1f223c3c88f0f0d20ce44a8832903b225440e47c7912a1f1a42cc89310b11da64498768904b224c412471f914a1c7a44fc8a90e3d218e451871e90c3229c38f485f913e1c7a2c3c85f0b0d217642e858690b7216c2c3485990b2161a3d7c8630b0d1eb6430858683a71eb40e947a98f5e074a3bac7a903a5004e3ba80128ee71dcc009476f8ede004a3b4c76900254c4e25c931086730dd419c433b86ea0cea280c5590a01106e2ae841a8833157420c43f987360fe21fec39b07f911a61ce84689feb129c7fa51d98ac24762374c37d0dd115de2af8576a5330dec94c439384360e4a73cc55f1cf149c62b19270a5170c9c94552318b8248c292ac20524a949ae2f6926aa4bb085c92e522d874648b291ec6852479487e1d1921ea3cb0e5c8f252278746489a906c399241948762b0921ca3b70e048ed51cf86fa473a14ac38105290a6e1c0829a8863159421843b387460eca289c5610a254c461cf83b2881f0e8c207440987461022203c3a3080d10ae2b2842a88531594214442f8aca10ba180c37f06010c161bf8304860f0dfc183447f874a11fa19fc37d067d0cf61be833c890f0e942434481874a120226dc56309b513662b184d889af158c26b42ff86fe0bfa181c37f06050f4e1d083d288170e8c205440d87461032242c3a50909134e2b184d289ab158c26a438d86f60e321c7c37b071d0e2e1bd838a8aeb157c2ba451b8ac2146a28bc5610a2d14562b085148a33158428c45738abe15ca2b8c55f0ae14b9e1d092e6a5c70c9497152a7874a4a9a92dc20d24b547862b191e0a3db0dfc8f6530f81ee0b049258122a61b220c34b4297847609042dd8296a617469412085b707dd4c2614980bd016a019a3d5c7ab03a54c1e01683aea60b048c448d265075d1ede44887b68fb3)) (q (ReplayFast.packedGroup 6 0x2ddaa3ec87d0d2d51ee282847ea8f312c4979547780660162a3ac0cd00ad51ce2c485a3244e10441e0547180de0252a37c37d070251b62ff808904e151ae32285cea8d317a442c54059b5e3094a028a4ea8bb36bc527945b89de3092a2cc0d1139136fe2f683fa9b5f131c8cd84e309ce294212dc19f1a7207a41be872906fe1cdc1c0837b262250c4a2d83e109b2517411d823d1cae00bc00a80170b12162c2d186d504e20b4c4528d591afe36bc6df8ca528d236dca2c867b04b551a625b8cfd1b9250f607b8d4d14774bb48ef425b873212241e1880b100e20ac12d8cfd096e50f46db425b84420df41c0802501ee056c0098a3b04b6289aa33c4ef18ed35362cc8d4ca8cb03dc09054638786119ca30c82b100d517e2728c82a8bb07a40ed813502e1516e69c837f07024a341f854599b5e13246db545789ce13bc4f2545593d225bc27289f0a8a70dfc1c0928c9caf1ca41bf873706f6395aa28c77d24cf1e6c0904e578d9a0cba6a8c15b00b135363398b809a730dfc1c082438b8201341214d359a6a1b1c3608e569a6b36fc35e8dc89a6317743664d2d8be6487a678c4892621330600a80a2994310748e94c938b4e0ef25e0c505243d2e9e3ce815d02412e0635e84a90d2d2b161be837f1553044c34282d2954f17cc30b437190fa1b0434b433790ea181a176c003000a098c8d782c2833f1cc41be872907020dec0cf8275050209f46968d4d1a720bb469a82d51aa21c54698870306662c8c5b9829d17810bb60cf827d050234e41c28d4d0e621cec394838106f6354438a870317022ccc14f82a1049e26f46028ca101c219920cfccc1174e33c40148aa91a6a2b1469c836b05b209fc13983691a6235446a68d2d0b3a067c254867301ee0bac16087d501e21e74441812106361a5a175c30f061a513a146d2ed0241067e2ce80f7198200a4649837d06e20dfc1c0837b154e066c0cf84a906222c545848af516660cdc17582ed051a0a2c37e92a2862319cc07b831105821f54078879d1106499c090431186220c4ca27c12125da1a5a553c02906fe0deca248a8b154e1e24188944d8f36046a562cd3519e233040f481db03c60dfc1bd8345034a0e140e28a8b154e0c440b989fc95532e9c6788cc10e620df40ed81e307020dec16f82d51a7207146a88d31034a51345458aa915360ccc1508d2d158209dc9608ac51a99513669c837d0702513413b8d2d06662a2414e8a98a89b354469c87310e520e046a687150e062a9414e8a96958b1c0c5624ba785c634e416e8d3105c234d41be872906fe1cdc1bd8385289a513c13b8d2d06662e9c18986d1177d513e69c8d351aa21cc4394837f0e6e0dec6a687150e062ebc18986d1180d51361718d3905ba34c46a8873106fa1ca41bd8b15066634b413b8d4d0e2a1c0c599544b8c8a1822a24c06f0131511e199927d8bd249f2a22c5a7288700cc1e154418b4e4a0aa1fc67b287b0404233543b8e521cdc36854398ce61a5aa1bc7290e6e1b32a1ac32b286704d40b9543186fe0e04a17c04104754e8622693a08d0711ec26d467f8d0619fa385c6dd0e154efe01092e5277d50b639184d8a8571c948eb542983b247122c3c82b0b0d509e0a48170a84b115c1f954238e461ccc330542184260e2a8e3c1f1021a471aa0fc7550da150763af86d0a83702c40598020a64b1d7c992541980be008219cc17d0dba0ce2a0bc35b25114fde358830686c70d8c1c842f38d4205041794635842e02d431a93f7239118d613a8634a82b085c909541386521d8491153c382fa0d2c9e1535986964d629e1d3c326e950461ae939aa81f46a401082c706054fde39293f6a81b0b2c1a05403a35613629fcc315027a1a741794635842e18d4909c35d07151d9e3b391130d82462a3b3c6bd0d8e445a31ad40324ba484c9fc8761016a1c9414c80410ece1c9c39182170c6a0c7c1f192b7234a0c9c1bd826700420b8408684d3098230dca058a6f14cd502e27384ed18c150260a984da941314845045403a4ba484c9fc8761016a1c9414c80410ece1c9c39182170c6a4fcc1bd835d04ce0e2c193831f07c64adc8d282e1004204342699403280f06140e25403a806468c526940589de466a086c111021a07c2a01c4c1098a5006239854ea7ff11ac26953fd825e00829fdc13703890b6e9b0814705b605ca9fcc21727ef0d741c853f5986e29442768c1a8c6b472414987250c6a488c18f92a8a7e70d8492c435983120d640e253f1841e150c2b953ef86fa06240f853ed8dda1bc42ca49df988e10dc4ef53eb826605c262ec435182527564ea8c8b13ea10dc62e49d593aa10ec21c8c5a93ab27c421a89d4a7d318dc060842ea6ab1b849aa53c3a78606c29f3c0bd04660a62095c12b00414f9623584d6a7a318dc9e853e383ce0c1a9f0c7670ae94f7e36d870aa7bb4f0c0d753db986e14bc56953d9902a21429ebc15309b14c663a39318a7ab4b9414c53d3874a0e8c28a53d181820a629e7c7a910314f360a086a125454f2e0c781f0a7931c8439293c78a324f160f091c497a31b7436d8bd0a7871e943ee535982fa1b749ac81b0a6b74d6c0d753c18b360eb29dfc26723914eee0a4925686770cec9dd8502a77b0dd43ed8775067204ec15d8302a7771fac3ee53b983c214629bcc79d0f810d561aa9378a643030499053b7812a) (q (ReplayFast.packedGroup 6 0x77424e92d102e2132470f83d914fe3812968c55f0ac21bdc2a74c9b8abe159464d51f1a6223812056c43514a502ae05580ad0ed1370643e86909937297c2718a60989b023c393855f0e6a1b346d74a7f8ac6158401685a123ca1ffc3fd879f10fa048434c80f301f219ac2438e4094f3158c2b094f2940f0b7c38b4a018242275e9768698939f07740f2856114ee148c28f8a0714d60db448cc1370391245e2908a568f6f28043db8a750a5e29e23dbc5230a5229fa047c563011e293a3c7c5610aca48b4203840929d633942f08589002a394c9238e1f0732167c8f8926e811f1e3c0f581dd011e50ca3c7c55f0ac61edc3c78c251c92158c2b0851f1845213e2b185652a06273c6269501086e279a3c7c7b7011e07aca7f878f109e381471c950726264b42427c84f1c0a1e3e3c785610abe152c6e087270ac607740e08de1071e0e145ef484f83d607741f181768f6f158c60b478faa12347212bd265023906b641987f681fb158c2b28c41012310dc4eb408faa0a1ce4393808f08aa199a047c55f0ac630942b28563181653fca8682050aca541c64d87270ac6155439a856101522464611891704ae32d43c781170f6e305c0998acb0a4605fc72484b9096a1b3470283ef1c8230a4973874b1a9615b40d6884b011e1dd407e8091075600c499647b78e4e158c39a84e90d9a30a23c7c1eb03ba05c212bc5610ac653fc611950d01520814a838e3903ba0794028816b07c60f7468e8b391c0a387c3f984a70fea1fec3b58837241a13d43a582570f1e213c06b856d011a147429181c71595095e18487b704ad54362b189c2aa0f158c4e185630aca541c21b8c0aaa0f157c2b18c24aa0b157c2b185652a0a541c22b8e392456312c21c89e4aa0f541c2b085631845541e2af8563184a54142b185652a0e542e21a8c0aaa0f53fc0f581dd00ca541c0b855098962396aa83d4ff2a0a1d3c2b195072a12147c2918c1702662b2aa84c08d022e158c72481bf159605fc0d65507a9fe01940f781dd01cd54162b18c26aa0307bc0ee84332a01273e0f7856303ba159421a843b2a02273aa81c1ef0abe158c0ee8565189631ec21c89e52a03019407454ff8ac6293aa7dc289045d53b6244848d29f233828d6d4fb19ca166c67784a50d7a53fc97c94ed235a3342a7fc5630ac219ac3388ce129ef042424351ad8b3653dc16e8ccd1992094433991ad0d2e53f643e886aa9f733942cd8cbf005a129c1d787fb0fee21f43b68cef0d7a46b41288ccd1a9a0b5466454f98ac615840848480a9ef0b8416a8cbf19de332401684b119d719cc07b83af0fea1ffc3fd80f10f3e33aaa7acce1199253ce1d2923ca9e30b9c16054ef99b64b9c66154ed805a0b8c65f54eb8ac21594a74c5f3080d51062af85610e2215228d6c59b0ac61594a208cdb25ce46b466154e78de606541a14a37869a0d2c51b54ab8bce167ca5546798cf21b7416154e584260cb49114a09889210ba500ca011412280aa71c75d0da9538607b86730242492e92582c2a7674ecc2e754df8b365376363824b0ba151ae129946aa68707549a15457a8ae5152a6dc5991701536601d822ea93701c4a4d54d78f361e22a6ac8250f29534e41687d4a9a31d7436687330cbd533e233800d0785533635e84f0a99706948f154c98be6102aa63ca4d09de306aa62c6bd0b95530e2c4823ea98317fc20654bf80d6074aa5ec0cf013552ee0388094a97315240c58552a96f062c28d54b58bce52ce3218608a96301c42f383faa95b52b43ea54afa3d60694445879d23c552b63ce91dea9470bd412054098f3e477a6f3c5a70ba1378e3cf81209bb31acca044db787a6010c1f94d7584d6064419e4d6b845e0ad43e487b499d721f4673c2c310aa33761a58698999f040433d846897a700441614ab597a62f542918ab4998b21f443b407381e21f8201ad2f70d31004e10f8073006a004a65ec0f7005a048492582c0974f1da43ca4ac5848a528a175ccc505ba52b456282d905aa339c1758dab19fa36dc6d4802d09624bdc8f542eb99ce0b6466282dd295a2b141758cd31b9a09d4a4f8d6085d70bac65e8d0304ea527c67a42eb8e52180c398871519ba0bac07c84b1005a2e9c66742eb833e0dec13a82eb1ab61c0c122838516650bae07c8671096200b40cf838106f609141448ceb05d62bd2675c37f07022bc25d3d1eb174e222a66eccdd1bb209d4a4f8d6a99cf0b5416c8ceb1bce372413a949f1af133166628ce705aa370c16c8de304ea35d4a4fc385033e09141c0837b293d33161408cc505aa332a662c2d904ee33140cf838106f6333c1228289070a2bd2a56d4ad0b42167466982811c0d52b6706859f19d60a0472e54ab875e52a68f78608a94f146c2a754a58bd218341a5926aa3d7127433891eaa9470a241c282b0a943129c1d7549f85122bd2a4ec5e92319526e27d83fca92b169ca4a549980ae525e94885cea92b19342e742ed86660bb264ecc9d004e008c6694c9d995200ac64e54938b4e173a4e9c66701da193406889d2a9230ccc58f425b854e0abc510419f833e0dfc1c0928d04b5523e0b09476a91b48e41d74d39804e0ebc91c805684b7096c69c819ea91720243d6548985c205c2a43c771100d1f0e2f687c324d534e6a188d3907dd52163dc83aca907162430b54818b1e185aa3fc2af054e) (ReplayFast.packedGroup 6 0x11841fb89d90fe903f624780fc990b088c16e8d9a989b158c2b285a90b4e29fe6a392e71c352766400839b07f61da442c802f077229fa3c7c0e708ad19e62af85610a4e313207ece3700e20e6c2b185650f1e03f433c8e1a81fb38dc04681ef0ac607742b0856525ce0f646a380e91962087c018824d01fa008c067805713b21ddc23087688f1f38dc04681ef0abe158c0ee8c610992386c1ec80e90f1e32c2626c52d18592b963b685ca94ff168c9238e1a908715842b2922c905320a42af856318c6139463748298abe158c408c4ef28151e3e06789da8cf313242098c40898700ec2d783c0892b13bc627449389024a9c00b858b248d09e606789be811f124c047855f0ac609e2249c08f02ae1c9c2af85630e6a1b348cd427989ce516a009c6730f3e16841cb885501ee1a6434b81f502fe19e416182c10a5214041a5813d107e210c3ec87df0f524fe400993748257157c2b1856109ce519a047c78f1c5e09e42f384951c0a023c724812b1c8213ec24984c31cb619c42348011000a0ff440683b08987179c414882b10221fec1fe8003076104ae0478e4904f2125470285630ac20e9491e8d9d0256347401684ad01ee378c1d8412baa1a3132047c4c3011e390425a8e391a39023e3c78e2f15ca01c467280690016130c13c84951c0a167c626808f190a347409984c91c3e0e840958043196a29fc0514c8595ca00440018c850ffe1e7c261848902412b9664287f51002130c24482790f1e38bc2f38c4d03d607741fe8de11a3a38e47208ae502e138e624a8e05005a32143ff879f098612242b18561074a48f4a328d9c95cb023c57284c91c720f7470f4de1a5a2130a644c043248d3216261848904f212547028c6b8b3e0ea2572c279092a38142cf808f08c2117c5728cb518d61fd41d44c6b84f21254702859f0f1e38bc2f3839b0ac6159440083fb0826387c97380431a96491c10f85a310b12b9613c84951c0a167c3c78e2f0bce0e6c2b18565004e226c3fa880107f6104c70f92e71a96087c0188768898709e4301872f0e4e157c2b085490a96130c67281c30e29130e2b0855f0a96152413c84951c0a167c3c78e2f0bce180c038802b2721125624a931315c9125664284c31c82396c13c86030f1e38bc39787270ac23924389849509f61c046354c858986390472d82790c061e3c717808f0e5e1c9c2af87350ac21b3457284b91c921c4c27d87011912138c6424ae595ca130e13c8e5b0b3a0e7c3c78e2f0bce0e6c626808f03d6158c0ee8561247a47a46ce8d1d044619cc07b9311091212cc7248171231e0f64441888b1c3e200442c879d076e46d4090427984f2313409a84c28ee31dc43fd44c39cb6130c7248de11c0a168413c84890ac6158468e9505074a48f49798d9caa0b130c7248de1098209e26f0c279262612cc572cde11c81130e3c78e2f189a07ac2af81dd0aca130c7028ae502e20f8c1ec8e391c3e51062b48413181d2b96a8784c38a3a09e462683a7026a381472d84890ac6158468e84c3005a47941d2923d0ffe36743cf946484f3158c2b082791c820e9491e94f909024a9c6ce8d1d01e619ac72d8ae51c9212bc9888e0523e316849644ae58abe15849888ae50a92152c70286f70332168434c92ed10a909e613c8ce50abe158472d867123e2392498885490a96381437b8199037e168424c8d1d005a275c09251f19cb61e3c717808f09f61254a824e5382421e6c3fd83aa84f3394c72d82791c9247c4a2094f91c8219c4626855f0ac24c44702802b0b4212641d787fb10fa1a6437b81310a9954162af856118ce1c9c39a86cd09c631a2a20d1f125a304d462651f19cb6158c2b08d1d00522b946b991f1074a48f42598d9d1c0a03dc6f191e4a3e335cc72084c11bc3313404781eb03ba4b440b84d73811a157c0ee81e50ac2152ca2081c495cb122425891f084f3396c3c78e2f00e2394c5728d732a2209e468e81a701321e243cd950484f354443c78e2f1cb601c4a848e050b4212ac1d787ff0f1a02640d582791bc15446014802b1a3a543ea848e04aa1b04d4a7c55098f1e38bc04791e91c8213ec393855f0e6a15843668c2d0ac2138c61851e9896e53e2572c78f1c5e396c572878f1c5e47a43cc950505c63472572c2590a3a396c046872f0e4e157c0ee81e50ac237841a181cb0e2e06ac3828ab515ca0ccc27d8d9d14f23902a82c029034e12bc09251e98bda01c42b185610f7a1e1c408926b293639041d2923d1b3a0ccc6f082e31a3a00a48f4478f8f1e3904a80c5630ac215942048407003648462c784869bc7378c3ff478f8ac215943c7922d19c929fe06292108f1f313453f8d1d02621e3a5cec2a517391e3e6268a7f1a3a53ac729878f1c92540409a808f0ac254141718de0aa0b1c1c0d58adf08b62b92a80ca7f1a3a53ac3c7872f0e4e53fe17187188f1f29fc68e94eb073a157c2b094ff038254042a586f7091212e43c78e04aa03157c2b0854ea9ff394ca198d730bd23784a8094ff091212e47028e5b24de540e8f7924eaa031cbc3938714a7231bdc7298199272153fe2af85610a9150ce2b08565081f02242ff840ea5a313241ec8e1e94ff29fca758e5294ff29fc01480f9022e0e74626808f03d607740b884c90922387c08e879b07b21fec9378e0494ff396c0d38e490332045c626808f03d6)))) (q (q (ReplayFast.packedGroup 6 0x166c49c8e3b075a03449db4939811e166c038855f0aca24e422b8489018a4edc1d74939811e166c1d687ff0f1a27b22c2c0e901fa023c2c28939091212e47198d731c2124e664f8e328b0b1ce439386030cc2023c2cb80fd01d21eb42c28d9d1c562ecc1ce86710c8a4c446f98499075e24e43fa87f910b221d42f4860b1ad21c0c1398dd49b3b023c64fc5970bce327c3c6887b2895327e038855f0ac202640cc854a92a7157c2b087ff0ff21e3464f4585811e03f407484890972254c2cb857f0b0a179c6f9864524de1af4572cae50fed254e07e80e90972122404785970f5a254c7158df3073a1914a54926e92a71cd439380fd01d21b3425c84890e72180c330808f0f5a0e6c6b985971bfa251c33886bd28961914438895310b135ce32294aa993f21d404c860d191f066437b854c98f316a4018824d045d317e3388703253527b62af85610aca152c22b8199018a026a22dc9dd13da116c4f349d385c61c5240bce2325ce353a3d6c4b529f10fe69da83ac81d303f468980e907f234542098d15011a023c39c81ef0e4e07742b289d28bd7088c42c86731a550fe61fc808f00e217ac35e8d2a8bd73434015808f0b360eb43fb876d0ffe1e3468e855f0aca172c31d845d88ae031404a43f987f207ac0ee83e302e2023c393855f0ac61cd469586cd0d7a466a1fccd150826157c2b185651816303c2648d1709ba12cc60440e9811a07bc0f5855f03ba34441fc8d0d07b2327c1ea81711a2a03a406789652a0e13944e343f981fa344c1fc85650ac634449738cf3043e0e6c0478d1d0b3600ac40b83ad0ffa35cc69185e70f5a19ac9538d1708ba17aa40bc08f1a2200ac2cd85650ac64b9c6798d1d09120ebc3fb876d049246cc69546bb838a153a2f5cd13011e15942b18d1125ce33cc10f8d1d0056166c1d787fd07361eb43fc88750fee1db432286050b961a2469543f99a22023c0f587270abe158c0ee87350ac20fe468683d902e234ac36686bd190631e42728a7687f334ac038802b011e166c1d687f510020fe43fb876d0aca158c68892e719e6347464787270abe155439a85610bd61af43668c9f0b96320c1ee84351a2917ae2cc8031049a008c03883ad0fea1ffc3fb87b110021e043b68231045e0ff41fc80570ba2173c34e80af0c3a17ac06786bb102e106207ec08d03ba079407e8d19038e317a68ec5630aca16a42d38cf325ce344262fcd2b011e1c9c2af87350d9a1af4618846195a6148c61b40fd81fa118462f8d1d23d21c9c39a85610d9a36746e084fb091631a26e0ce470942307a6cec55f0ac630c48cd8c370266148c5694c318ac230c268ec0fd08c2317c8f4808f0d7a157c2b08e4709f630b42b1856109c6308a65dc6bd0d8e372a62fc08f1c6632ec35e8c5e99771c9c39a86cc98bf47a47158c5f0ac60f547098c67899230a262fc55f1c5215a461b4bb38ac615942d485a71a824b9c7094417a79e105a56bc5830afe533a4ecc2dd05c236024a3c5630aca16a42d386d79a7a4b9c6f7446181fa023c39387350d9a1b5c6f98e1109421af423089d91a7a2b5c69e81eb0abe158c39a856118d231e464189470976139491e8a771b1e0c1c0b58bb305d236b256bc5a9043e1af42508599073613ec6fe94f9196a2b5c3358a7493b3384435e84a10b320e6c2b185610aca4b9c6f785a713b213ec6fe83a5247a53e465a8d8f15ae19ac1118a7590b24c324ecc1eb0abe158c39a856118d231e464189470976139491e8cb514ee162c0b58303255111860478e1109421cd439386cd0ac61594656802308c234f497383ee88c3384435e85990b52093401885d110da21ac3bf887d00b220a423084ba8daf1cd439386cd01fa023c4ec86bd19ca1b5a4ecc08f13b216a42d38c9a93b3023c015859b093e0ebc3fa88011c6627643fb876d0ffe1e043b583970e6a1c9c36687390ac6158436b86c71b96317c0848cb50b16319c1d2923d076a369c111885914ea354c97483ef277e4d2a53ac3b50abe158490684c309c6139c1fb8a7502d60fba633c7b1011e158c2b28c9b1c4e36dc92383dd005e32ec12685cf00ae0a9c1174c5f8abe158c2b084bb1c8e13ec63384e318bd3396015859b0abe15842c085a90b4e326c67284ab09760ebc6348c6f0ff614846e04ce5805653e424492f89937158c2b28d5325ce389a36bc02b0b360e5c2b185610dae38cc24f83af0fea20044ec8ce5074a48f4a7c8da7044621646188ad78abe158c2b283f718b6313c29184e515ae04cc64d4ce58ac212ec72384fb18d132d62b1856129ed27662b185610b0619aca4d94f71c8d1b5e015859b0abe158425583af0ff621f436b84bb18d231bc290869a8daf12ac2cd84618ac6158408484870cd61a5a07ec08f0ac615847168e4f00e2166407e848913b2118470086d71c7a0e9491e8d9b0ce61af497c46d79c5a01c407e808f1c9e276436b8461811e393c2cc87270e6a47a471e86cd0d7a31341cd855f0ac615842b28c850992386c97383d91a8e32c410f8031049a1744432886d0ed21dfc230945f00b132162b18c2893b312246268001000a00ac0118e01196247a41ec8e3d1c3619c4264946281fb393c716808f29f238f44ec802b0046380465883e301f9276672794f91c7a19c404785991c5a01c464293111c0212642b185610aca305c60c8c09075e) (ReplayFast.packedGroup 6 0x160434b888301e2168c0ad86911272251c1ec8d3f1b264aa407b94f092731af42bc85812499227e3bc879690bb0cdc3fc485b837e152a405c5a70b52326c2e284a900111e3e2e2878f00111e9e6c992e71a651e3e0f581dd022e05cc2d385a90c82057439a85c50e4e1b54363855f0ac636bc539428d851a2e02389c5630aca35149738e188d23158c2b28caf25ce328a320c5630aca36c49738d368bd7158c2b294ee8b9b1ec43bb45c784420a2444c45858f02202a230d1ad19ad03f62b484448013002407e84610502348a230c603001234ac2c2808f0e4e1cd436686bd05be11822d2cd1729e633ea2c2c08f001203f439387350d9e34ac67f86bf050209f4230cd231a561cbc3938d070e2a1c0c61f43758d2e53f42e6400981fa0a0400480fd037e1cbc393855f0ac2274c2a741c18e2a153a07ec009000e32fc8d6931319ad03a6110859728d100263978727001203f4a7f80fd001203a40e08e611c9e1c1c5d941c183821c043828cdc8383393438182e31bbd03a607e8009000e023c39c872f0e4e07740f28661038203a46718e4d04fa09d432283911bbe35c41a18c0517ae0e1419989d883831ce40f7872703ba1584643864519d209f413a839123922e745fd40e98ac615841ba864519d203a413e8275108637946bb8e31038208841cd83a5247a47a465a8da31c1619ac199859b0f850dd62af856124e9070671884fb1c8903f668c80091a46001c65f808f0e721cbc393855f0ac209f438c86610c8a49d2004c00700120a0465f400985c6023c397872703ba079439a82dd05c20d041c786cf050233440e58cef199a1afc94e4007800e53ac07e8009000e023c39787270e6a34ac36686bd038234643898701187d070669586bd286633dc2f482211a3a165c1d181c109120dd42598d17073a19c453a43758912158c2b08d0d09820e5c937923d0fea17ac67d41c1a86633dc2cb93111a1a00ac2e384a5075d03f604780090b2e001ca1985610aca03f423087ad0f1e07046b289471bfa08842f4839d10b62eb440182870812101c00a8589248e37bc264920d047e34f20e0c08f000e002407e84610f1e1eb4a198375038212346b641c1a86635f42cb802b075a1fec43e94330abe158435e86910e061bdc6ae81c10a9d0dd604780090b2e00ac00380fd08c20eb43fc88750ffe1e343fa91c1072e1e3c28e87270aaa1cd42b0822100de17a42c2927d012a47cca24860910b21b341ba833117a205f41a581f70c7a19042d281af0f4e227a3c7c7ad0b061e3c42e86710cf60b746d3485d8b2e00aca198d6d00de205e8f986f7193d1e3e3d689391bf9171e2f4806f0056254a230c0fd011e50cc2e3878f1aca00ac6b88597093e0eb43fd887d08c235f4380869088c319ac65a8d6d0ce211823c7c0fd011e50cc40b866b196a1e3c23048178b8e03f404785970e5e1c9c39a87130d9a217440b8ce51899205e1cb85e90442205c42c8e4f0fea1294937485d8bd208842cb89471c023844380895923fd205e01583970bd2088442e885923fe1e1c3fa94490a6249ba3c7c5e90442165c40b83970f1e313471e84990ce24c5493748178bd208842cb8dfd128e205c70045c781fa171a40bc39d0e0219c48ff45c7811e1af42e3478f872e12aca4e91ef24dd171e047943308c116162f482210b2e0e5c1d687f50ff2216443a85c70c1111862cb8e111afa00ac1d685e90ff221d4a2540fd811a023c3938735262212e4366858501fa393c2af856303ca30c48cd933f08c11616988808d011e03f439a87270d9a1cbc25c8713011e1ce433081ef0abe07742b2858507c61e3a2c2c1ef0abe07742b280ed13aa38dc3808645191903f61708cba8013001c046808f1a4600242cd80fd1c15002604780071a46540472294331aee03a404685610aca101c2f080fd1c1600ac00487f5075e126473040098442002207ed433262603f222dc2891ad503f67268d770e5e1c9c2af81dd03ca1584730871305c60b741a18de50396368c1998705156903a62b185650b52169c40b4009873a21643388e60800f03f407487ad011a023c2c28007001200ac01189ed262637cc6fe8947195a35cc22d84891c22166433886bd04ee35942f68a7488b71eb49898dfd011e1c9c2af87350aca116c22b86cd1c22019435e848f105229aa22dc08d03de07746fb80ed0c9a034422d49ed811e00ac3d68dd513da4c4c6fe49eda626165c0158009000e37cc4a385e7289621c442c89398ce2384222dc5630ac2116a2c2c0fd01d21eb4047858513da24e47228671091e36746ead3131c15367635e859925f133761718de4927303f40749313011e27b42cc87ad1b3a24e46f98dfd128e0e6c33882e31ba209dc6b282210f860ccc16e8d8e96d704041614939811e166439c872f03de1c9c0ee81e505c609dc1c891c90686337425283af16d61ffc6ea878d127202540688dd69b83104c2614b6b811e16643d683af0ffe1fec3c6887d012a2dac06886711c5624e471a4cdd80e201bc6b44b6b812a026466e8699069a2ef41538b6a9b3b03f4074808d1ae7157c0ee81e50ac20b8c30a854927f6153a4f6c0e901fa023c39c872713da19849898e331c2201c42cd8615193f157c2b085490a9e12240cc83af276a02624f6c0fd01d227b47194bb385c637a24f6c9ed262638424f6c071011e)) (q (ReplayFast.packedGroup 6 0x47ca4e9c6ab13a532b601583ac99471674a574c9f804652f264dc597296532462cb946a85b70c8416d4c8da8624aba643c4a513bd1e3e537878e990b166c9834c4d8b52537a618c02929952fee01583ae97a3167c8ea4bb38b2e52d25cec765244528263158a088d071aac341433986960ce25c0c20f274d2c460fd937c95af1d645064ab5872e49ba454c39711512266110889890831d4c4204a7d8eb64a2a53bc00f1a9529d68418289208d29ce0ea81e101d9299659a8437167527b603785e904c1277e2d083ae93b3141420649d38b2646ac01083cd09b1273e10593b092b31acc9eb49538b6216cc39f4363841a0d8a20cc56d27b210624a3c01b01c606f40514917841e15ca464c20927d52316399872d0d0e189a023c04703e1106e05786250835213e191823c845f16a411748178aca02dc0f8480b919216523d3c6b728b91e3e8d18a7d2346138463e47138c5e165236fc21b27c11436043850d08191b3e3aa86cc8d8715849e546918ec2539233ac32b02e51906219884e8c3f104c60845879c6650cc6be44fd8ce60b02249c82508cd1176264943e882b2d1c2718b488073055c95a400f8ac615842e2861f1a7a166c2498489001e0e9491e8d330c820ebc3fd887d0d2100de0ab8066801f124c244861f1a7a166c05585eb1a8a132400788271056200c3fd83c300020eba007c0ab1a8a132424984890b8a161c6a0800f1986001c07c846708ca19d436f84fd0156161c6a085eb0c3e34f42cd85c5000e00a41d687f50ed60ef420a83c3006e00e43fb876d0ffe1e3403883b507d232442af856508ba157c2b18c250bd6155431d84550b96270c3618205254519060168008801f02ac1da85c50c3e0fa41f780e10992124c2448d3d0b36161c6a08c91073217ac2af85630aaa15941d487f50fee1dac400876d07860ef456b800f001600e401b841510b20ff433a86df09fa115c4e18c250c7608142e581d30d862182249c6410926330a348c6910011190630f8d3d0b3602ac2e285630ac2001c01483ad08be1fec43e86411a8a0e9491e8d330d2335346a946418992305a249c61f1a7a166c05583b50b8a0fbc1f485eb0abe159407084570c76002422f802d075e1fdc3b684930b95187e05587270e6a171430f8d470d9a124c32093108c3f161c6a080ab0e4e1cd42e2861f0d2247a46a286cd09261324642469183d607740b887270abe158c39a85c50d9a124c8cd464189661904642458781560e642f585c5286634bc11088431986001c22f869129d6353c2cb85e90d9e4c442598d531a8a03e426486710b0e119a367d4331a5e53ac6a785e91086330c03780070052205c69e46918b8a210c66180071a8e50cc697845f0d2234f42cd802d075e210c3ff8cc30f1a069ca244691822e351c0f5855f03ba07944218cc3038e069c3488d4307c6328c0b8815b13fd1a462b48ace8c8313246a2461f8abe15941f194411a85133607b867326063532249c6bd1aa5117e6788417894e12a4708428d86060e3c45240ab8156166464d40ab882e0e7c64d86cf015612242e280090f4e1904348802502b60a3220bc6d70156122432086910b8a00243d3815b259102ae98880ab0b8a19041f740ab8b8a002448b84930e260e7432086910bd64c4436b88a90fea1ffc3cf839d0f4e1a4401281170f1e07ac2af856303ba15542b0856502e2056c5318a6714b22994462811d08be1334055885907e605fc0fd83f70c3e10cc20b44938ac6158424946d78ac6159436b47a781f203dc40587130d0a1e9a48bc4a91935202e2b1856101e603e424387128c83202c2c685630aca171464d85990c824b9c1ec8d3d0d7a245a49cc1170011245e64d84a50d9e4934004473d8abe15944148c6f14d601944ef46cf8ac6158433886730e2648f43d346419a7e010464d86cf0c82171400482d50f4e03dc33989171a9a220c44380f110ea0b0c4a383331acd1b3e2e28009022e34fc64d85990e4e1cd418486bf0d9e1cf41728a790e260e74338849d0d2e220c443887512711cf639e81ef03d61cd416c827306060a5a49cc6bf0b8a002408b85eb03ba07946e989471ace24e407481c50502388a4a3d43304ee384c71185e7249d24e66e981dd06121c9c1c7872f03ca0d0c1288b10901717146448d3f0082202c3d38a7912721c4c320800925524d2c1438c9b0d7e19c416382c9128e166424e86971bde220c1cf91c10042165403482670bc209846b349478ce2166c016849b25f1202e6448d3f008207ac39a82bb10160c0c120480b991234fc95489d31936166469f8673101603c44418b80927332244ec47a78ac615943d3491785be374a405c2e705ea364c07b82c08f1f158c2b28c9725ce32422f5c5a70b5217144058c9b0bd6251c49c80088bd7171400489530b4e16a464d86bd0e6a171439386cd10161e3c2d181170bd6256448b84b314d5245e2b08a770abe29f462689cf122d25660f581dd02e20c841ec92a91a7d17ae4ac839f12a6169c2d48c9b0d7a202c2bc85810d2e222c3ce85a30e721cbc39a87130d0e03e409080290bd6165413a8281108618024acc2d50f1d254e39a85c50e4e1b34405878f0b4e16a42d1882912b2274c08b815b12a6130434883d913b334fc02094a293a7171400449598ac615842e283a5247a00244a9c5a70b52326c35e880b0af2) (q (ReplayFast.packedGroup 6 0x537e39287330da1518e01684b124f14f66342951aa71f17a4037938f01292ba657494de97774f642258bba9c53148c60c4a419c52518c52054dfaa0a537a503c72d0e4a281aa9cc72d0e661a1a520ca4509d22902537c1df0115299e0ad8fae94c7318c2728a6a902320445378a6314cd2f561d0839f07dd2ba6a8281ff03f2280a557cae906920d345574ae997aa0d1c574553782261302a9ac36b04ca0b34374550f82121a1a91dc72d0e4a1c5262ecb1124764dca5ecc18f2a1d2bbe62e8c3a95672bbc1a4834d15652bbe577834717b154ce2388552a3e716e48f953b1a5f24ec2a98c973137930060ef81e70116469a20fc5f7083e101a138c73b0e7217e41388c01010207c279cc4e325413b2e79c80cd1d954ef601d8230a6774ef442549a7826e07324bac531267525ce4b989750696269a44bc89726e554be2dc8638aa5b11442b8552b8c064d624b9c349069a25caa3fd47f17de0a8c5c9552993662774152899aaa4f17bc30b552586ae0d0aa91c4ef115954863968725050209f438a47918f2215b2a8fc72d29c954763259358aa37044c24244198e8e106290bc72d0e4a485a950d51d2a3626724cfd2a1133d5476a8e82a705462fda950d2a1055e547aa8ecb79055e2e624cfc99f13dd546e4da82a513cd4a865fe82a3173d4646a8d919118060a8c5d15191a3224a82a8dd51b13e9096ea8e825b12c60a944b0551f854e2deaa8eca4712da0a8c515499f933e0a944db551ba32226ea5cdc4e5173551962779464a8af055ca2b5519821212eaa89c2c90d0d2dae3398b6aa9df0da409681c4a7b702749f54e9186ae0b146ba4c8b843202dc22780ec98030214a7c4bbb8742544a55fcabf17760d2c6004aab86922aaa640d3db187d2fe60848138972f3a445cb8c8114f52e5e27784e718f52a065fc8a81172e53bc640c4e314e12a065fc8c8b19022a025fccbf9172e53bc2718a43054a289a5cbc4ef09ce2e5a5fccc8b150213945fc55178b720f4aa8ad13b0c8a44e2a87d50f0a35544e1d193d92a2302dc215550f8a3211cc2a9550d8c96187aa84c46f09ad541610381fb040227f2a7fc5530a9e12cc28d54f98bf209c2a78c20b0142039a6bbc1d71aed2a06a788a80a9ef3014560834b177953c652482a5145953be53d8a45054a28a2a72c36b2581500e9c4940285a316541689364a7f3075c9fc54df948a07d455f54b5850203aa5fccb9b054a2fe25cbd4b5172d49ee93d85b907dd5366142834104e1533e2948c2ca997167c43f40af815e10629ecc58d27b152f62fb840a9917322c5ff82a5174152d663d82a517e952ce39d8739295f01ec03c81f0a95352a44cf4a6594ca26220b7d1a702de0082a54c4e31339528e97d81e72415298e2718a62a93b138c51353ab83aa4eaaa4dc3a5073e12eaa35d375098131ce1d28c72a8cf006c09c546389de518a9f5c1d727d5225e44b870aa8cb139c5cb546389da2fb2a2fc36124bd5176a2e8dd9074249faa2ec3a524fd516e6db83e8a8971c943998d30a883135c237941a82df04a40b7530d86424c32a15c4770d0d01ce0398350a8170c0c180814f047d4fe60f380eea7d7079c07653e188da135a9eec13102e94f662c88638a7af0f1426953cf8b62177a9e5c339069605f49ee47138c661c4a9d9c2cd06814ec69c48594a74f1cb4399939188da1a1a67dc2df19f54e261d283a109a54df60a9830723c24dd61d286850b294ce60eb9338a6af0c849b0533f85920c0a98ac32b0da14c361649360a60f11dc2a5530385761a1a97cc46d24e14bce23684d2a5ab1654969c46d23c14b4610a8576a55f115403280eaa433136490c84d28e131b6c0bf870926ae06ba953c4ef167d4a2e2778b8aa4eb1144331526f938e13bc4b2421b843615da926c153060d48f61af938894cb159c5325239864e4aca4c7d2d30ad907f610081fd131d48ce2728b548b0b00cca22858500ad48660a684848ea71d4c90c8840a45f35cca495225820605528f9c3c50c7147a608781f094eb29d43259057051242328e1c7070e06444242fc6f910bd46d625283b0a35b054c18247918f22035a8d1c5af29b122860fc834d1141466e41e87eca31f114c10c942aa20703dc8ef4ed1a5ce48cc1494e9199162a04640c4e51901396e03288a49c93467c8818645220139067208ed104923a42720c253048e40aa71cca1b16be139c5a94e2f94362d2c2758b5898e711bc0104a6994d22a0463984eb191538a65248bff09d62fc270fc0f725a9384e026823e9c0b13bc4b64c6d92c213bc4cf4a6998da29ec2748a6898db13bc2768c6c9bcb3794326864b200537967f886451fdd378e39287330da937861ee84d89baf1a7409e92a29bab4ba41204dd3a34a0faa6d7c2b10f8e1eea5d6c289175935f610a91d69a73035469c4d7783ce039a6b9d29100ad35ae10b92229acf150c22b4d5d8e4a1ccc366409b883e474a04bc09b0006025a43fc02700ae48e444d4851816a0a4a327c85110fe193a5d3cba7024531e60ea81e101cd1736013803118f2173402b4d4f841607126a5c41f244d351e01684b11a7f19cc93c4d378b52173c432886d0f621ff48e183ac9a3b03c41614d178ce603dc1614cffa7660eb267dc2d5068133a610580e699cb03dc27e4cdd830a04523e1c39b0f853346953922e996b164c9124caf8b3e) (ReplayFast.packedGroup 6 0x27ac1a489aaab4f1a943518594a5fb1d8419492fca83b1aa4192941cab4b15042b855a3878a495cad0c1e7085d567e58b82ab178d56762ed86e4ab370f149f455998c164e3404b55298d4e136202ec47d0a35016e02e800100b52c0e4c08b0313220a8c597547fa8fe54a2acbc5bd0e7d2606acb82af054a2602acbcaf5054e261aacac75f0ae9564e01092e500820a628c2cb3113260abc5af44fba2ea462427d9184ab2307640f080a129de506aac7c5470e35563639687210cc1562e2ec86e4ab131c8439586ccab0f0dac38d55858e5a1c8433255838bae1b92092c75f23ad047e0928005023d55ce2c485f1248a177a917c0330c8a165c129922e95272a1454982a515155036128824920412a261a48a8897d70d7492f4aed85560a74ab98aec976f0224a36940d00412ae655c8bb706962faa7a9ca8b16660d2c58a4aed95622afe1a48aec955f2abc55f4b7b85223d4a580cb7b160156061228251206d55f61228251208d55be58282a51661528601294a0aac3167c65651eb8b3a47aa651c029194506461358190aa7706fca9d53e18d564f8299fc6ad267d4bce35592f2941b085450653698c4a4da2643c027190d4c363af9328a5f31ab4986527b8d564be28d6c6b32359384e2e08e129a9717dc6a54683829a1a0a8e3c3a1238d2f565ea927a976355845d8956f17c92ec61858319176155be1898ba8aac700b4a554a6b862e0c64535555385560a9457b441f8e4a107c396836b0e295536abf8c3a9b6f55346db957d17c936de18c831d147d281e30286e9a3de0ea22d8c81d10e5107e374872d0e4a0dac38b828104ee281c06e83dd083e18540328db726124ca42d894df2aa62a0220fc73309a6136420f94029b6f1ba4392872d0e7236dc646441f83be022c282841e9b6f281c225872d0e4a0dac38b86150b62537c9e785ef1b6d281e392932904ee0a04396836b0e2e185437485b129be4f3c03080652aa61ccc9f58a07261255bc1ec9562aadf18549e785ef07d247cc5404a078e5a1ce43928c8d140e55bc1d083e8aaff30d42778a52aafb0c5c52a555f81c2198a2d8c5b10c2a557a531ca6318dd16c62d8955eaaf355e4546557b97c62f1c1a38ad0aaf32c5c1a38b24aaef17dc203554f86665382a9ad53524fd544e0b281f08b634fcc2d8530796b62d442738a188b631ba4392932900ca1ccc14085b10c6e112c9f59257260e2decab6945d85560a7451584e517314c1eaa78b00940f0e7cab595128b631ba413b80650bde1cb439c87250e66281c646832f10a21b3c2d88638940f281c2f78323279e36de39986cf0e4a4ca437480651b6e4b7e4ac94049b6f0f641ee85b90742018439293291b6e18e41649353260d36de2dc83dd1b6e517431c51fda3fa4b7c253848d1ff5557614e8b889ea70104aa24b6f893a3d4a550cb6f16ee0d1c55041918322549297bc5a1005a12c497b869aaab3557459e4b93853a0aac5c946e9aa3e1ba2a97c45501d5463e40e87848dd3463c374552185aa0c1a5ddc45301d52c6e0bf817d16351ba61b5872d0e4a1c54a9086e917765484374832b279e17bc10894892a5e281c108952126265562ab9c34716e1522605a80e68dd30dac39687250dd21c5251ec5bb04791ba6374836b27e6548439687250c321ccc30185ef29121c5c28e80eb18f235dc219844b29be0c2436785c50b620f6c31c84d9016a039ca7881f32aea55cc39687250e2e14741558c350ea628f42728c26aaeb0994a924a3d940a0d1c51e557397c2193c52384e517ed55b651f84e517bd29c626e8a70a91317bc9f995210e6603ac6bb94890846558aa44d5211aee5224ab94b7b96f60a741558b9ea913548463c80eb089635dc2f7836b27e60b845038d4f2ad91ba637482112a4235dca448bba8dd30dac39687250e2a1ba4a908d7701d6537c2f787332aea108cab855758dd254846bb94df2ae74f3c5ea956f04ee1ccc42891a52ae31364a02556f8e664cfc18285bb25291ba61b593f32a42186439983092abe0b541708a070c0617bc13b86e90a3a03ac63c8d770866112c6a78ae92ada1b3c2e28b3b0c9e2cbca828752aadb0b543968733279e0cbc5ea83070b7618e42ca82330d0e4c1c1f7956b89664c42580cb01165955a650d8a0f054a282a587cb0915e20a945875233a46628742718a16a46713bc9194bbb8422039c05880b3016a2eec0b7556789c22d42327c74f0c9e15b2ab2d505165d558e26c8a8096172844592830d1615558659f8b25061e2c2aaafc72d0e4a0b7c38a555d967610d459a44238b72108c31c555b842255666bb8170aaaf2cb4586830f16b534fe35e8d3e9b7f01dc6df55558922128c8c051d9a3b25322aa9c21706c24a622e6c2890b99554657d8b29054a2d2aaa7cb3909ca28426e9c3231ba555365088b3f06362c92aa5cfb11f7212647d9554981f2126c964552f87e60fbc225952eaa8f21f43df55138e5a1ccc2dd82412a8a544c93f53078e5a1ccc31b927f2a2e1a1c9d39306aa8b16ec11f5543804e49e22e6c24d0b995506aa084b10936442aaa0d0f5093a43baa9fc6710ce63aea742d53f1d023a1424c8e8caa7f54fc258849b1df954fe777849d1dd154f600692c8aa7712d45fc551b8ce21a62a88c2a114412dee5fe82a116f5541658f834715252c065ac82a5160118be317921f2a21))))) (q (q (q (ReplayFast.packedGroup 6 0x6042ad84330e4a15c429b8535189d06b62ad855718920ef42198c49030210f40d681d119be10a4215873303ce495c66c41d1835a312421e855b0aae10cc231851707420f141e483c718c21bbc25d84c114ba147429d853d022e31fc57081d108024ff20e8c55b0aae074462b91c5179e1ccc38993032795145e23184331892155c2ad851688c706b4624843d0aaa156c2ab8433074a118c1f58d0b18c211cc2388713085210bc200851103b207b49d744639892156c2ab83bd878a30920d6cc49087a156c2ab8433073e33c40d683bd078a0f24630847308e200843898401017647121dec39f0ab6155c6858c6108e611c42598713196e10bc2008834835b156c2ab8433189206b421e8cf103020ef423183d70a2f30346124463873e156c2ab83f1196638fc65c83c507920f1c68d8c610dde12e464985170802314a1dec55d0ab60f641f293e91c3a38fc231882710060ef490685a326963522685c4771845337e25284a1091e37fc2828dfa98ef0cac0ba4c558eaa4c520c9c19318a7063c0104c498aba155c6074c4388d64bcc9ff84d50e561abc0ef91ab0b2a101428d4c238e2610a421783ff03ce56e42ca4a5d83c2109c28d443d8aba15642ad8557086610f452e8c7718a6463c606c4d509a6079c399842e94bb308c2ae8559181a297421e93d694bb10f4219872323ae075c26a83c50aba297221ec43d184715642ad8c228c671d64ad2443d8aba10cc0c08cdf0c6610f41e28a5d8ab2303221ec43d14ba15cc2bb81250966177c1f44a5d8aba15640eb81d909b21ccc685443d8aba156421e81d703b2085426c95290e6610bc6218c5509da297221ec12523ae1c8c392875909b2568421e46338c66475c392855d0ab2312495f83cb03ce342e2178c0c9893162c2c4855d0ab2156c6248487078e006c20684288c6715742ac855b03ae076495f8c49078e18cc217443d8aba156421e8c4299bf155c2ac8c2c99b3156c2ab8c24996f10a4215872d2771324e28985150e5a4f1262bc19526cd313e6148c2b0d1e305a21ec55d0ab210f2377c6eb0dde165260ac62b238920c605b842e900b51841df4087810e1032342c0b7250d16c62d986ab0b29110e60a868f182510f662a868f18ad095603f80a2835b06040d686430b3215742ab86bd087a2074410887310da172c2bf8608835b06b412a84432622060424485b10966397c418882508c60a0466f45b1830212242d883d9073e15742ac84330d7a397c41888330ed634844428c93096e33646878d4d1b22044c3428cb7100a313a65bc713085210bc03f8835817e00822d8c489073e060421986bd1cbe20c441284630b6212fc66f8d21106a342c65b83c9078e1654375921d0a2604140438020996f313c91385130a2a1cac0ef84d68b6306042448e5f10621dac64986bd073e171421984b70b6232dc66c45b1873e0fc441a847308e211ac62783c90e2616c40104c4f8aba156c2ab8c4f189634b63af8570906b15742ac8d2d231e15c4392875f28523152221c1ad262212240c08e5f088620d2690c76b104a324c2318e169a1717c42f98512996f15742ac855b0aae12fc65b8c251816308c2b883c708e24f242f98594996f15742ac83c5100b11ac6064255900a392c0d681810ab6155c35e84a109e220c43b58c931c4209541ec8cb684ab06042ad8557100a392c25086bd09e220cc44281ad106220942318e4310764c4425b8d211a9a36843c0815b19aa095416a8dc499ab035402d4805835a06042ad85572626348435e84a909e220c44128e25262106b60d68804903720cc44241ad830216640d648059c120a0466a881b1bda324c4028443903e15742ab864d01a2110a40dc28119aa06042ae85570c9a0344221827704fe363440d8d631b9e342c8e080f11a75463e2ae85590ab6155c63b83c518a53636014855d0aae09dc13f8d631b9e1934068806f034a110c8c780929a7734ec16e8d8c9a7719ccae48333057e34ec12e82e7050e090a407c81d101d397e2ad85572999389624484b308c6390a0d6c55b0aae129435e83a9035a13c2231c5590ab619c42314e0f80fe008265cc55b0aae056c24884f32b9e209441845b180f201fc8e24181aba632e40c08e590b62206c3b58c931c4a094c2ae855b166a0f1459c45b18302397c72c4181aba632e42ae85570302201440f80d5087d0606ae98cb90302383c2ae855b0b61574e0c08e0f2ba6575440d876b0302383c64983d91c49324e2ae855b192557560c08e0f1cbe574e1f28e58aba3031403355cf8ab2156c07c84648b630f5c2d84e5f8aba155c326843c9af704240104ced8ec615c22d8ce2500660efa0c0c18119da15742ab8275050235ec72f85e90c96167c30485b108790606068802b0aba155c21f8823103a1e343fb92511cbe09dca388d7a80eb470403a826303021da2ae6c67b0581572e3ad838cab930ccc144825cab8f142424284810d564e5aae2c05f24150ff62f383fc9cf31d7c73c55c38e0616743034753840e1d4aae0c37f0d521cfaadfc6110b29530604494c0a85350a42b955bd842a15caaddc5d70b2956e635784d8817b02f412055b7802a02e412091daab6b474cad7840aab671a0433e873eab631aac39f868109b556be05c91c8ab5b16dc12055ab83ea07dc4b255a9903e1fe24f5c673020213f4a6984669357) (ReplayFast.packedGroup 6 0x573266fc5f30819336691281f089f723944938915124224a448e85c90d1e13ea669ccd3164a2dd41508be299a7554caae8b3c9973167c2cd85a1231532dea778020996732a430b4cb187f2025a655d4c10509100665584011852138452a440189be1002655ca4d182e139c60f4ca98b12177a64ec58d0bbd324ea0d80ec98ff164430b4c57a3c24692624c9591c2646b2611c3810ec618b439f4c0986fe052c8f48bfb8d520c0a489c2c705fd1c669cc81c48d1b189c330422d92260bac6c58cd3045a1a346b087191c0e1cc41be8729070209f46e683331c1a1c543818b72922708b438c819f011a0a14489824505be36aa489c22d1ac21c64703868d13da1f043bf808d033e244c6548c9d006251d2489c22d1ac21c64703868d13da1eec3d9819f234637ac3e383df1c06191448982b49753033404a422d8e32381c3988729070208b45d482731b9a383438a8703160d2ea6116827519a61c64703819f0e621ca40ed81e3070209146d5827305c2373468481c5034a383438a8703154908b60cf837f06f608b414e8b65844e2ea2576c029034a0262116c7191c0e09d466982731b9a2bb41168d8a95db0df41bf8aa905ba37e47068ca31a1108b657682731b9a0e041be946d1be21c6470385e70736067c10f87310e520dfc70687150ce61c0c8ff822d16252bb638c8e070b3a3832503c34b17691c6638c834503b6078c1c0837b04ee0a046b0868d19a6281c6c582dd1a1207140d28a9b070a0b546d54a0799a60d140cf837d03b6078c1bf838106662d941748dab05c234240e281a51531244e06883dd1be91c6613f8dcc8d1b067c1448d608d170c849a74689a52a1c52302c5e90c190dc65648c210a5e306a13cc5830b0209e42e586890d16281a13cc58310da21a43fe887507521a34302424b8b520ba412585d110ca1ec40788231001a0b020e3c27912720024047837108661ce40f7872703ba0794333864d0e320a04076827f19c6071c6ef80d1034a25ea38cc37104f2023c32687390e4e10cc33389390e5e07bc0ee81e5122609d413e91c91bbe1c641a18391039253dc576950492270dc413c808f0c9a1ce439384330cce07bc0ee8ce301da516213cc9131c9a09e4700837118460a0467180d10056312453fd3b50755244e13c8e0106e2167c4898ce30c9629fc3fc887504ea47e46b84a7f84f238042cf8c230751244e046860306e210cc39c81ef0e4e0774489427986e210cc39c81ef0e4e077413c884329d6338c726891381da1994068864b139109e671682791c9a0f5c70d837108661ce439385650cca543213cc28107ae386c1b88413086607bc0ee856519c603b41f2827919610dc671b837114fe308c70043719c6e29fc7008371011e166c004802d075a1fd43ff878d0ff221d45fd8e2d0bd624e41cb8c571ae2393c60482771c9a179c42c84c51225315e53f8e0106e2023c2f5859b072e08842f688591812393a5fdd1c114fe38041b88009005a023c2cd9433108653ac6b88ce31c9a27b4a3882a723f12f3e110806f0ed10dc653f8e0118ae308c1b88e2d2866210c6b88ce329d639342cf8ab50bd22f3c3fc8d1910ea0b8c3068e4f0e06377a1b8ca7f1c02308c62b8c7f19c62f3c68c82e11c9e36f42d08c0917f60dc43fd4bcf98462f3c72785a1181247943fa87ff0ff603c43cf887d0242048c34b81a51bbe0b6416f8d9b1b7a0c5427e4c7f98ae09f453f8e011c9e377c2d084a5050239342f39503075d315e53f8e01004e0f9c6584c538d2e33143044a7f83d607740f283e307c232c4004893902e2056c53f8ce3038e314c72689ff034a09fc6ef4c5387c229fc67183e319620024012808f07aa386c628c0cd245d29fe1f0800907c632c40ad931109121ce4393855f0aca29fc22b82810cc129fe0128bcf14fe0314a288054989f157c2b280e108ad312604a947100e235c4a198e2c984b21d48fc4c23894a393a606d3b7113529fe2b18565006200cc53f4c0b899251125e7c0f901ee2f3a604c6730ce22f3e6cd8a791c792cd62bf91c104c129763b28660906b075c91146f38d4e134a2abc6270ccd14deac892868a2f0524221c20902e110f610b838a885708642b9440189da293a0cac1950de60d02196c32d04260e3a1ded31107d1074643891f8835b0f1421741818866060421e81ad03a210ac8eb81d908860ef4200933c877b110c0d684330856475c0ed81d903ae10f42b8853503a2155448a83bd0a2e1ccc389847709ad145e377873f238a1aac1ff8594888706b421e8433085615c429a855d181206b4219842b23ae08540eb843d0ae214dc99381d10302157422186a72a521b341ef83d70aba292c4df8b3500a61294655442b886610f40d681d10e46118c215855d181206b421587590ebe06042ae844288c714d49f281d70ae510ae0e8843307a31c9439195a2877b162c1e88c2283a306b42ad81d1077a1d7c61443bd8aba156c60581ad087a10cc2b885350ab6305c0d6843323ae076421e932702f206042ad8cf119be10b48e2862b254107460d6843d030215742ad843303a20ef4347842b0ae2475c29b81d918a210048e2442b83020ef434781ad0ab61d64615440199e2337a1dec55d0ab6302c0e881ad087a10cc1de8535293615c42b993c903aa07641ff921d269a10ba1dec55b182d074635b81ad087a)) (q (ReplayFast.packedGroup 6 0x15a45ca914106522a82703c179261a4ca41978723060d11e61408a7327d60b5417082770742381c23c80212836022c2f987ed1c2e1854716c5530a9e389628284c088f304547128e1709a211ec23c846f0c261532712c6151c3b50042a94e179602517451084e516f1381e140827f07424e6c9f99253042e2a9c39080ed283637ae5ec854e9a6b00ac0689470997b1684a3c49e78b1e37aa4dcc277266d26861d083cb25a9228e45189b913411ae61d083cb24f6165212ec3a117fa2f8469a83cb09de28fc032927b136256fc0d7c2ad17c503d61ee83df00860e8412e81af00ca03d44f3866305164b4430886b9197a0f2cadf899924f634d24ccc2a9053a266269acbe109d22f7265ecbfd05520a74a544bfd97c22df62718bde8d730e8431693bf0252050c0b986b913df076414c49e79c0a26e44d08b7d0552279c39987250c6216e431b951717fa13a46be89ee97fb4ec44ee49e787424efc0948143257605cc4f781d909c60a6465e89e696fb38141d08b7d277e04a40a192bb02e62ff40ec84e3053232f45fb4b7d8e661c9431885b90c6e545c5be8d7d17f92df627493b117dd26e614f829d137126864d082a916f903d612e81af00ca0f7402180f51a6a2c0c702c35d284134d669a87330e4a18c42dc86372a2e38146be8b589c0b13a49d88b4a9a6b0e849df812902864aec0b98b5903b2138c14c8b53197b4694658c2c723d903d607a81af00ca0f741ef8663197a440465882811e7932f633186bd0502441479f8cb181a22622635c02d07591fbe1af92848f0738144f741af8f0606bc12e957e8f0706bc1ee83df0d6e010c331828b0f06019c140827727d629cc30887ed0fde31ac27384ef17ea0a749834c6b8d6e31ac2719307053a2912635ca17053a290a449c0b70162102a3f7d465293a28a23f6c3a107960f142ca86ab08f6135ca0d802108ee1e96a74808a88f70e841e5814d08f51e0e02183a10c5a1e0c00d93be8f070f7c1ee862d0cce1c8c33180430742503c8d2827705291d362d0859b222911ee26b847b0b291b164e384e913811ae61d085c10f064692312cb3b066b13bc50841af808606bc9d48066835f0974312825d066a03d40d783dd0ace0f7c0218067018a1ae42cd86bd07521fdc40e844522091ae688084450502207488987f718d515c6124902688c7444c124902c835f0f743128179183a4fc43198ad114a62f8c61e81f509ce1d3461381af0a3a14a42b88c2f0e46118a0d7c633187a05e45f188a10fda22243f787eb0f4a0d3435c8535185e05fc9ef88932ac606ba35cc5731e7643fc10c94588c4b13b4529428b86ba352207ac6c701e906762cd80d1196103d665e82dd0d820f7c80283df197a1b0416c86b90d8a0cd41ec815d2292381c1ef8e551cb2129c016804307421fcc3fa87ff238220043cf811f024206840ce801101e603d40108e0f00fa45d484785ed07f6098c1308625051532f61ef8cbd0d82437a65ec33507be34d43608e1d200a32f417382e9234a385a65ec0f7094e0574964857d1979387636082e3229134d61ef825d068a0e1470e8d35048a383470bc6c120b134d61ef8d35011e0f7435b80430742389403394210252058c0b386c1130e0084a578e1722f938961ee83df00ca10f45978e250cc60a049f54e25914a383417f4e218e461ccc3334e1d868a0b9219ac3d907be0cd487986c122d10cd61ec86c70d7a43d2145c33504c20a2c9514bd386662f4c1314e1b80860e849cc8d4f0e320824033440388064712706c3a10b8246947098e0904ce09a48d48783a67e165212ec25d07ba1e0c35e86c722091e0e12e83dd07be4404360917c84bb192c1ef87670c9a0f641ef804304ba43cc3c1806514fe36be25291148f07193413b82811b5e41a479e828701a215ee015806f012a1e0c3c691c10ffe09842bd83ac9b5f18ec13f80672842228c5814a7f84ee0a0403390691e7a0314037802b14fe025212ec64d07b20f7c360828104ba09fc16e8e0702ba401212ec3df07b23834360864d04ee0a04704827f04ba41e481f8f55224242d414480d1070a36bcae4425d8502452482c908f0512097470bc0d11ee13836360864d055a0c74150824504ee0a0413f8e071c1240fc12e90369c13384c8d2932123da4b9a12ed0df1ee2423c199802b28e249dc12e4e0785ba40147b891692292129c01681a50756499408f4e03a4fe4efa16dc31f04260b6ca104e018aee1d8c0eb85570cce4f846ffc62b2a2d37ee05a82989bf31a9c26b4df583f6148c2b64df1828e183a125c67304952246448811e9bdb1acc9264deb84d2488262bcc5725cd377e2068dcf298531460118c508a1717ec285840c9b9f530499084088107020c2108408900b090494680452391119601984c9100a11926e6d1450962447a0d8c17d069606c2196c761065926f64de8995055e2cca4dec2ab055a26f26e2c28913d936f625c94669b57158c9c54a4994920aac50e4da1898a27642604d9b8ce203e4a274d91831e11cc28a4a4b86ee04f43d440ad94a202b45254d8d83b607a40b84d8b8d5a0b2418345038ada4e8c2814d71865235226b1c35d07193586194838c9a931d941c64d3b886e2c42690c6ed2765346e1b295ca9a331d946b54d0f863e0e2a15fc67306660afa685d5412a9534264878020918323040104ce38202) (q (ReplayFast.packedGroup 6 0x840c0859b006a16a42e7886d0ffa32b4117807d075234dc14484a5212108be2cd85a90b9e21b43fe83a9094a3dca0c0c1f307ba0f7c331803507b206048ae864d1679089e14485e9045e002c130418183e600d432285970a0616a42e7886910ea21948e083dd07be198c1ec8043076a0e84010806904ba0604707807d2376089c5d9823104f1089e8a985c720ed060632285970b52173c434887510ca47040c08f511b8a41dc04491fb22a5060603486450b2e16a42e7886910ea2ecc0c0808901023d3c1139458830319142cb85a90b9e21a443a8bb310de1f2c43688210f1621943d88181193508c61448260830306042f285e30bd23cac6af80d10c16110404a8445056a0ae404b841b000215ac1a68819102a08c43f8871f05de2102281c59707ba0f6402183a1207a008428185d510d221d45d9903b0112402c2f48c9a8a071af4821446389f2333a13cc0430742383c010807d20e907ce01a83dd07b20f7c0f984630a0629d413c807b13022be63318b3c9303023c4c0864b22ce394424684a7093e460c6f2918714ff479ca9d4a7580860e8401042798cc6089c13c4981a2b612948be450388c60f741ef80350742506c331827984f22cf2231c3a125ca0a4c02183a104ce00820f9c0430742008412e83df07ba06741d080430042198c01a81f3010201f4113827995ee0a9c4c4422781da085c66941f3844e0f7c1ee819d0742010c0108663006a29d413c80652836282c9b2928727d629cc076808b150a07cc10b821907ea2bd4580875109de13945828afd078a1a9c57c86cf27ca10d45838aff0a5e05fc36d850284f3019c5c88980844f06741d08043004200d4113825d17060a9c4e0425da5ca099c149422787be0f741d0804300420194a0d8a15250e4d94a3380ed1bca085c0ae8b291c920a9416f8afb04ce0a120cec3dd07be198c59e8035833a0f641ef822704ba09e401a916720ae091423182e105be0b54801918b228e43740168cea806b0f640ce83df04ba09e411383dd14fe00d45c98c9322fa192c1d487f50ffe1fe4078879f10ea445417082d5200a452486f802d01ee048c304860b0696160c1614c93848a41625c9c2df20b2091488a403587be0f641ee819d044e097453f8279008600d407a8b93048a411c32583a90ff61fe443e88750d2e47dc339903705b240625c9d101233e0ea43fd87f910fa21d434b91f70ce643a416c9094806b0b8416f82d5006a192c1d487f910ea1fdc40e91f71f8e4294016867328f249e40ab84ef00ce03142224035a2723fbc8658703005a19cc01a4a7f84f229fc8ad903f0c96091487982df05aa448485a87030e9b19cc5c9869884f309e42cf859d14fd09e665c916684bb06741ec824904ba165c2cd904084bb0f740ce824919261d341ef83d9044e09e453f825d005a0ebc3ff87f90f1a21d482d904b20722e148fc8f2904ea403a649c64d0c8a412213cc6bd04f12ef6374860a84f309241288279208240b417082d51f02351c80d4279849209e481887030d362e4e662860a84f30ea413c93008e9b0924128819d07ba0f641ef82df05c603d4a0690271eee1d34817902d233e09e4a314b8581a2069404b4227844e12941138b85207e4b6c170940c970b091412490f305c212a47eb4227844e29fe821824922d1089e11384a704bb4164128902f05c23e0a113c24504921aaa0cec3dd07b20f7c113825d04ee09fc140819d048a092435590f305c23f5c25491688d571aac25284a720091aae1708dae833b067481f84a520b10676128819d281a3c84804859b08f300ac1d693b51a69067617092db251e4b0c794819d2085097613b827f050211e41288249207a409c17084a71ef9089e1ee83d907be09dc13f8281044e11e41288249207a409c791802b05aa412c69f9016844f010c13b8a6904fe0f741ef82270d5629fc5c98dff0cce1d8c3ae8b8504ba2f925d5c5050a9d2e1614e8b8b053a2e142718b86972b2e8c14e8c0297270f74021827f04ee29a411386ab19a629fe32681791722019c21e939b06522e5a355c04304ee29a4113864d05020f741ec86ab0c22334c60e8b9308de04bc26046ab87960a0413b83dd00860e842ca86ab08f62e4c3f68a7e9727010c1d08b9100ce085c6494b91864e38123f6d3eb14e61fb253fc04300ce1ae44cd4a6987420a54990829313ce1ccca8b847b25c911e68ad8f5f208e44e4841824522020b8416a8fef22fa432c0d295c926f22152113c27f0086089c23c8e05087a019a23cc22701ea0f741ec83df00860e8453486d3172218447008a7f00ce1ae423c89a305522dfa53fc611050209dc1ee83d907be010c03293eb14e61fb453f8dff114a4e4c3334b9184fe228c0328a7f048a40dc1c28be494ff29fc8794a698da629a25bbcb9316ee0a845f74a69972a0a745f84227844e0194193832b11461844534899b93360a7c14e89b293372ddc154899a94d3228c96886b908f226645ba4479853e0a744da89b709c626ea113c27f05020b8470d82d504ee0f741ec83df00860e8403393eb14e60cf470384790542089c9cd92530652085c5cb872314d251040764227853a0a84113832f1b164fdc6f695bf1501089e1918aa1177a2eac113900d206e0ccc80c4aa18eba2896a25866688f30b5413f8277050229cc19e82e108f213145128b9109de) (ReplayFast.packedGroup 6 0x300c01b40af8d7203d4109803500fa2c0c0329569015e17bc8f98819102902be10980350d722c0c1ee8043074202bc10580a1250e29cc0588cb6815f1ae407a8213006a2c0c9868b01102e1d1c032956904020ed4549852f08062cbc57a861d10322cac1e28b27086a02ba201c213006a2c0c032956901ea0f7402183a114160c241868b0f0d520c148d68dff1bf246a420183d294170d34581930d160214bc3a984e5102a0f14aac4817960e2d841528b328d7303d420cc76106ba3582117c5ef0be21cfa07ac213006a03d459e84192752084c1ee822f27d6019401a807d0d72205c50c83a10e3e13b41e58ddf1691205e35c84192752084c1ee822f27d6019401a807d07421c7c4c083cb1bbd1ae61098035167d1066109803501ea2cf41098035167e01f40218067042600d420c86b909c62ce2409cb2505462bda35cc6110d7213a459b4419a5a22cea117c28100f903d6109807d07ba03d4117841910a209ec92e441981ea08bc10b806507ba05e4109803500860e8470383910e4610645ad8a19102e4d9404e881309ce46ac5a8481794322d6c1d093eb01da506c409c4e716a2135c2378c56883303d411782171c0e4964032837b042600d403e83dd076a0e844098b63160a287430e8201050229cc9f580ed102e02945a284350832147429789cf1529204e07a822f042e381c92c806506f6084c01a807d07ba13bc50f828114160ed41d08a7327d603b440b8a13086a4da4409884b162256444fc4e0786ba03d2702ca0b054e257a117c22f01e9380e0eb81e7270a0e4207ac21301ea01f4021827714d1300e03e827710a103d631d8213006a0f7402183a1160655bc032956901ea139c40a8c0328364d94076821909de2c0207ac63b042600d458180652ade0cbc07a4e018c7606bc15789889bff0e842de830527b64daa6fcc301060a0b449f5442d87961acc9be42db95fa0ab4155896284270b6c8d28043074210b4190821305fa503a216c42d2569377e9f095be931b257c273898c9b5f27dc1548c0484270b6c8d2842d07ba0f7c02183a10642084c97180f5281e38845a542db808617048d28e13085a01f41d080b900ce4be45eb421386420b6c1098723244526ce15589b297af49fc2ca85f523912dee1b481cc930313a45eb46c58d8a272a3f6cb7b143510b6021807d07ba0e847098c9b085a260401093bf04ce18dc3f692e69abf1c84343498180fa384c4dc8e1300fa326c3998637130110b68d28e1300860e849b2814b085934fe38684c49a6f1c3c2624ceb8eaa1b5264dc5ef0bea4cda649ca1916b6315e2768b4897af28542778b4c885b010c2e09247003602d41c083dd01be1b0c0868ddf085a315a558d4f7157e2ac41a68bd6957f0d1c55f4917837e245a5dbd3d1297a2eda63dc2ab055227220d7c9b1035e2c92601cded022647825f7c1d90e4a47225dbd1d305292e4e3af9346970713ac63d4b7b92da0aa45234afd92be283c1578a1a949305346fc49dda8da0d5c5db44038176100a3b3c21901d901f63b3807d07ba0f7c3318043074203d44ee8b5f006a384c8d28e0d058e0b24701476780fa2bf4a0a83df07ba01f43b386d31c922bf40328a4902ba379417182dd04620e145988e0d00692d4e27292a08ecf392436387670d82192c8be4b4ba30a2d2c15682ab13752d2e4fa82a918052bf603e83dd07be198c02183a101ea08bc03389dd2322461401a85c1234a38346f8933f058e380a4eec3df00fa1b4a281c1d902e508be021850280fb010c03e8067045e0c848d247cd93ba2bf45a546858d0a3eec2528fca8d0b129c2549124845f1a1413a804314d208ba342c04300fa019c0b2816d02d608bc1ee83df074229d416f826704ca1c6401086850f9a00d45a94b55a7a2474a5a9c6632af208c459e4aff8532472c39992712a2d1f361c085c1051e491c08686c318ae1f342164afd85522fba53fc2ad055e2ca2342c04300fa140e5c8806680fb08bc03e85c10cd2140c3428a7585be0a12342c07d16f608bc8d282fb00860e8413493bf0d0a260623d92e68d0b08bc021807d16f60e849df923107ba1704334850314e609a421686850b2a11f43e6468585c20452281c0430b82491c05a83810742037ca5781f10042044462b8275264108c68ca951480fb08bc05a804300fa0a648e587330c6211eca8b422f87ba0f7c33183d900860e84709803500fa006c17082d505be140c03286852ad208bc40a8819065e46a49fb830704620f4a40cd30d09ca2c0240acb5315fa0a94595422f8cc655a40a68ded1c0e0cbc5808df908de38bc275822e8d0b0f740bc83290d091c7e91993068d0b019415a450380ce0c9c581441b960a0a9c4c942ef89d213745aa42b5967609e69538a1084bb053426b42318e461cac38a873300ca4ca405b868524a6471458095691c5a13142759550845f2ca41528afa83e743bc24790f4833b3f6c2508fd48303129c252900680fb07cc03e8645033901f61d08043004207cc0c0859b006a0f7411790490b5209742e8886510da47043fe807d0461097635e917e8463166c6568f6080fb383c03e91730b8e4212117c3a1008600840f981810b3600d41ef864d045e29dc12e85d510da1ff46568f2700f601e4118425d8d7a416a118c19f07521fcc246849f1f02413c53f9054845f07cc32683a10086)))) (q (q (ReplayFast.packedGroup 6 0x1dd48774373873e0e9417191fc82f705ec5f6891a82f705ec601891a82f72454493801f0032007427688c0827f1d3c21a861b11c102a61cf83a118ae0fba053c0a9014e13ea09dc7ab116e249c28e930d117a111c45d813f119a150c2a085351252235c49088af2b56247448887450db605fc28080a902f60dcc1bc813a916f007c00c801d09ce23023d5c39f07424ea422887aa8d230e849c483a3074a13540ef872b0a36066445b86910a9d238643088531be91a465f6801f00320074460869103ea0e849c4873307460e9426a81e70862077c395851b06ee075c3918c03124e247448889290ab205fc3a186db0aee4ca449088af0a0202a46eb48b797da007c00c801d11b6150446088b71229236e5f6801f003200744608c0311b52376582893691b7247c2778926919f13a446741d3873e0e840e948d5803e006400e891f09ca2302469c8d3126e139446348d389ba138446548d189be2452466c4e1122922761cf83a51139074e22981d291870e7c1d0848d091e13248a848bf873e0e841d2911d0992446245ec39f07421eae95883ea83a701941f5417b8ab2074c3d58861107a05ea45dc01f00320074460469187420e9434848b7980613b449348b583ca1cfa459c101115b0ccc16191af24d520362098cad101a52c244ec135098106260c4833c8fbf22640e8d1c103a11ea609a84bc8f431d849294775868a0e14684870b8ec20e322aec59f113504ee09d88f48a03187430d84fb91ea358448844cb8e561c8436843618b5e4ef21afc72b0e2905ee26585008283107c4dc413b827618d4487413b921e04ec0a082e7003216340bd821b247a236c12091db06be076445c832717390d7e0ab839f074213bc95888df0bba0fba0bdc8af02f61574457835f25fa055c17380190b1a0e841d2925f25e21c8c1208e0309b623941b084ef12a90d8615688ed09c623ca0bdc8af02f60d8446682ad1175050609d890f115e05041d083a509f6376418f8a130e1623744a092fd09ce2552385c2ad0fde234a2aec8d3055a237227dc8d5041a0d7c47082ad270e23fa0a0c90f0276050446a88bd06c30d7c19392848283243c09d814102f72e4445c414189f6243a09ec2fb048104ee4878361115e1474456813b027a0e841d28beb028224044a88dd909ca25120a0cd61028223ec50988e9055a24ba0a0c14117d60d740bd88fd142623c4156894882f70d2c36e81f7086e02bc5888c5d0c06213412c87a3050a02340d8414186aa23dc50988e3055a242a09ec13b06aa22bc0fb851d1ac200642c683a3074a0b9c1bb813d06ba2fac0a0870b120a24242ae80a9086e2c44425877502f605fc483851b0e421cb41c8824113dd1c2e28e8d610e1624b427784e51262300c495470b869605f409e837705ce07dc00c858d0aba02a4525877503a622743d087dd03624dcc0468259050a180c120870b24821d143a3894882830d740fb8933121a25442ae80a902fa292c42b925509de255c6b8895a827722bc6b0813b01522e44461413b9ac205041aa88af03ee147409d8b9111a222f445f86dd069605f41ae8beb14260c7c1c688cb119a1c8c99d9254827735840a08355027605f45c888be82830e841d2855b0aba230c5a2892a8277358409d88571722230c4688beb1a76232a09dc37705ce0d540fb8593003216442c683a1074a1f7c3d4813b028209044598b91117e202c9b984db04b21ccc14a48b391a22fb44a248ad921e1d6c1b28d1b0722076445691db063e4ada456c90f06c229f41aa945f115e14746b081f7003e006400e83a1074a2484488891f120623042ae80a924aa05f427288571236292c348cdd911f113ee106835f1a1d0d86487836109f61b7c45a8691115a13aca4d88b089f722dc36f88b509c622cc5f6952286c3243c27d836091cb253c46584e7127d13ee27d88ab873e0e9409b84bc86cf08341b3929889f70d8c3b0925b247a2c3c1d183a5193a13ea1b0c90f003a028c1b043958e420e421b0c3950c06358448888d706c231fc49483550436240c48f86dd069610dc057436191ae239400f8019003a0e7c1d28a7d06c24ac446080531ce212ec09c43959ac2244446b8395124210e41aa8dff120624a445586df123d22ae2b3852f1bf10e5645583950c76086c3b29209123e10cc1aa89031bfe188c4944dff86ca1c6a6fcc34b08ae0d7489b4ddf88a2482229cc539161d342600f8019003a34226b0c63707420e8c0608430996f077c0eb81c898af05ac3694c038d4e4e225f6c3a1074a2d160a484d4964f1d8ca964b0f83164f4a582c4ef09ca2c1449d86a712692c16272938912692bfe060919295fb082409881c895430b145fd4a69830a04b40e44a1f841a0d7c0e44325864a4cc2509c35d063e3522505d1a527a1276e5f682a913b526664e382a917c1225e2988ace88d34c7c23448199c022cf240bc70f0e1a1cfa40ac34b112d204ead484408d7326645ba829f136119d63b29238880756cc24242139026262207ac2c5060d02be29781fb263101f628386f4806f08640924035806a0f7407a83df154100d607a807d07be00d430986cf0742569a01ac213015e010c534821301ea00d40578c030d7200dc57e804307be0e8413391a7004219d409484028ceb0e040218aff0532044439c8de302da07c2201c1d90ce900de0218213015e) (ReplayFast.packedGroup 6 0x157c2b085298a4630e46168529159d148e2918ad50a422b32291c5230a5e30ca33cc5610cf2247e48f852d1c51247e566851f159124761f38df6923719c433989159bfa29e46c746798abe2b3c2af867918351b8e24286e30e2d244e51b89fb069227f2488c8c311e9243e00a808500ce05b4a89490d8eae1854a8f86649217324c4c08b4d09d62872484c37b0eca56ca483ce1312b1241624a8a6109c6296a24ac4e50929240e339859d0e0617a434c8883120347040788bd291ff03e424d84668763168425587010ee20ec247dc87d094a1a62450c5af11f5218e294817e8f1f22c40b8404b90221e3c53140478096011a41ec5db0b2902fe05f802082ff05fc98e919b11411b6e01980d51ae652522d5c6db07860efc2d5841310c620f49a048fd8002003409048fba9160f02245c04f0041065e24586ef032d23e66f1866090df0dbc0e645d58c9a035402d878110de174e2ea85790ba5057e0128d5081a7034c0af805a8b7316e4acb40198032277247bc01917ad23d600c93d491e700644f348f1803235ea476c0191c1d1a2600c86888ddf006437748eb8032310a2d8c0190b611a3600c868c832700640c9471980321c622abc0190aad23a600c959291cb00649cc48e380325642470c0192b39237e00c958291bb0064ad348db80324daa46cc0192b15235e00c95be91ab0064600416f803205ba168c01905a11c4e00c8712918b006446248d38032273a468c0192831233e00c93be919b0064a0d48cb8032503a463c01926dd230e00c927e918300649f648bf80324eba45ec01926c922ee00c92ea8c4f006431348b98032488245bc01925291c7600c871c916b006492446e580321b92459c019235122c600c91a6915f00648d54021803200822cac0190b2922ae8e98dcf2aee56ba451ca73011522763408507090d21ee380860a8f1346e438087890f1a21f443d86990b064632447c397195a00ac99648358e5a199a40cc1e3116920362cf880c86b70d6c9bf480b86462a823f6c765241105160a295c48f9b157c611418f8296244a02ec18f00b9156600c92e48027156400947c383f6263a3c8c2050f211eae2c5946a8c5f18bc41847a983ea25d23c9c2210f851dd63568cb48e130614a7746a1a6423b42348c4a71121164e05b91c48b231d8c6be42ff86020bfc3918834872b0cf40ea8395067d017e00c82110b22017ca0c93652749164600c80eb25f602cc9b2458d803254d229ccb5510a114de00c85368a6318dca5e451395de30da280c5b7255112f600c872b2b3a1b3a249c1bf04a9124601985af048e116a20ad2cd0829095e0168257075d122e00c86ed0de256ea1d2d53f1d8619ec77e43a391462c0a1d0c51b0a2a1b9c2a9439f8f9a29fc4d9898a835f06bc63d881885b70b6c3f64373a6ba078451a432d8eba34c2192c7611ac5080e396871683a71cac38b41c3883e19920bdcff309323f4209cc41f1bf504ce3ac8a0c82331664a43888e81af082c0509488803f124c441401d867a0cfc0ea8721071d00661cf83a5003200745f6801f01ae12ec45e40d7803e00745f68c03117d007e1d083a5003a13540eb801927121c8c2ba8bed18060e7c465894f09da12ec46e401d81ae006400e801f1cf2247a00fc01f003a22741b940d780320e941cf84bb116e007e00e8019073e0e9400f87a91269007e00f88d9003a00641d183a501ae24fc36f82150aea3424aca87410e421d640fc89430a26251449e834d0a621a3caaa870881af007c46c8019073e0e9429680d722be12948c040d7803e23642968019073e1234247916481533fd47ea849122bd007e00e801f026224541cf83a523f9007e00c839f074a04cc25e401d8032164c2c8858d01520074405893f003e4c94455894309da24d200fc019073e0e9425d801d11b216442c685931016006400f839f074a24d409c8119014f3fd47ea848b1fa5007600c949b119a22ea00cc019123e05ec48d84dd003a029a054c6911235029e00c817b11aa246a00cc01925a21eaa00cc17b1236156c054808d003224842808775038606fc2a18539266a2e4c466891d125210cc45d86db0e8a0c9419688f91a124c3463b83770d4222bc02888610406029c3c980d6803b227448a40199162249c0bd891b0152139c00f8019003a028c0e988c0916305ec48d854306e72344493417b81520e7c1d28373037e236c2a1817a8eeb02a400e930d01450c960df81bd064907ce0f984a5091a442a27dc67b116504ee10481c503be05ca054c0a9113a13ec09d869189ca22ea27dc91b074a0e8426a81df180604ec3ba84ef09f6075c05493fb0d22237a3bac3a1074a13545f684fb03ae077c05493fb0d2222e2054c13b015222c43ba8bed117a22fe27588ce917b2c1446348b189ba138c49d4775926a13a44a140a98276300c05485670b2616442c688d3126a13ac40540a989f60cb4684813b0eea02a42ee88b1116f137448a48b1980623b415589408eeb300c1cf83a50eea47f449a477598ee019427d832d1a1204ec26e88eb055222c23a7c3e70da513ee1cf83a505c64b1c0bdd1fd122904ee0bd891f0276150c48d83738d22235a09dc89d027505ee48f891502f6137c493817b02760dcc252848d073e0e94195941d221647f495b82dd11f2414417490d486e705ec1b9839f074a22fc8fe88c305c2)) (q (ReplayFast.packedGroup 6 0x77461484e900ca305c4e18b39026a05cc19382a917bd12561a687528773158c1dc8c17077702441d389b28773122449387270e6a1b4436683230a020f9c0488e3b1a861684906920307510ede1b681c703d6157c0ee87350ac250d462a85488123249c1b681c70e4e158c39a809107b20edc98883e50966023c36683b91c76125470a43b981220ee41db81ef03ba0eec07643b98e4e1cd4048892707ca1b34047855f0aca541c1dc86bd07ef304c4e58437186d0ee61b681c70122249c98884b307b20ee471343bb850202441db892707b21c9c2b1873507ca023c36683bb1c7638541fb84959c6a1af463343f781220db4ab581c68777024449383e50e4e1cd43668739076e197c047855f0aca0eec3218e610d7a144a1ddc091124e0f9439387350d9a1ce41db865f011e0f642af85630aca2e5c61d86bd1c4e187c71988432a0219041dcc4c91c8d0ede1f1892682ff03444df40919366384448d892707720edc0ab8063012237bc4a8808f0b321af434b881b09ed02461dd83b702ae0ee44d98e1112361c9c39a83f709ee20ec419879f110a1a5498a8157012226cc1b681eb0abe158c0ee856118fa320c09a84c91a1a05cc1848327023e05fc5ff43f7812226cc70889270d821af46d6808f02d60f9c2608df708b2104c48a8df3286653ac6b28e0b120620421ddc927076e01941dc809103d6157c0ee856513a22d0c09a8173064e0aa45f443b787721c9c2af85630e6a15941db8c4b14be139c62d86d1065a0ca462c8b4305562fa21dbc3b91366384448d89270e4e157c39a85610aca0eec6fb83e707ba023c3668def0b321af44a583b7190617841fb84071be50eee1dc89b31c22246c49387270abe15841dd86d71bde087c644804312a2168c424808f0b321af44a686971906220c44288590eda0fdc4a28df30c8653ac70543bb8772104c6f9943329d6359470585630abe384448d89b3044216742f487a7076f0e6434b88831116216441c83b709e10ee64d98e111236249c393873507721adc36683df07ce37bc6fb83bb086a104c6f9943329d63594705859d0bd2314a1ddc9270e4e1cd436683df1bde1b4435b89b31c22246c0f781dd03ca0c8c19485011a7a130c403887d0d2e167470582e105be0a040e280ed13710ee64d989270aca0ee41ef83e7130237bc6fb856b092a01941dd950709c6304a1ddce11123632541b685630aaa158421a8437082637cca1994eb108635947058cd7044216742f4860910e221e443b91c10ed621643c5887d24fa16b41dd83b7012e1a640be85ab13c512566fb87390e4e157c2b18495086a104c5cb8df329d6199224ac5630aca24121dcc9b31c22246c2b18565011e17ac2cc86bd0d2e22143b689450ba20ee448e849514c12476708891b1366023c35e85990d2e222c3c589270abe158c21a8df7055a51540708cd704a2002449b8029012636b40d2881185be37421dcce110b321af448d89b30d2e22143b689450c76249c2af856500ca275422b8df6812326cc708891b124e1c9c2af85630e6a024404786cd0b321af40258697110a01943b691a112420ab44a24091924e247449383df1bde26044d98e111236157c2b189fb082637cca1994eb1aca382c11085e90b3a0ee4048804b10220c8c34b8501110634f439ec5af10b10ee64d98e11124e1c9c39a8dad0da21b0439e40919c2237bc4d989fb082637cca758e0b0b3a210c66b94331aca01bc2f48221124e157c2b1816b1a1a019401483b9012231821dccdef1302384448d84c9076e0ee470f891493f7249c393855f0ac61cd42b28c41188a13942718a59262a1cf249bc07100de24da4f7c0130255279e96583ea93bb13244f549cf82b632f22d2c5630ac216924e2cddb14f236224d9c36d038e105c4a18e111a5612343d68e469287105c1b681c7094a123c68687ad1bf9249e39a89270e4e1b442b1855f12865012146c1eb0e4e077439a82dd05c60a32433c8671109250e49381eb03ba05da074c67101d1249e4a182e103d607740b8892692870b7c0f282e103de07741948943038a039c4d989b986da071c39c872f03de157c2b0827723920e8ca72854e93670b7c19482e112860db40e3856103ba07940e2855f0e4e1cbc0e049438e5e1c9c140871503de0db40e3855f0ac2153ca788735065a250a4c7ca791aad26061cb83991bdd1b6e12986da92d729e46d3496992d625a4271896e9243157c2b18921082a0bbe1778b5a92eb47943fa80f101ee19cc67285a123ca47c43fd831528f9256e13e82e492a3158c2b2895092af00b4729415d82ba4b224aac2471a7125462da83d2929f132449e9461287d2526a798e18928b17aca6249438e7207bc1d1894184ea472249fc02d112124f6264920c9277033c60649379be650cc6b249358ac615846ca94f31c5524ce2b185611b4653cc72249318d32160c927492f85121f7a496c0f71b4d24ae6f494391b1124862af8563082a2d3248ccadb15b2138c56e46799b2a365c2098d928a4b138c63a451f9b3213246c9436d86da0dac1b4892086db0db428e81dd03ca147c48c89208a3f1cbc393871686db19e41b6851e8a43273429089c48a3f157c2b0851f185a30e42928c1a925348dc52784eb182d249e2af856328090db628e872f0e4e0db438b451f924e14ac28f8c32924f30842908c189243) (q (ReplayFast.packedGroup 6 0x66c048802d02ba49443fa808f1c66391c055896a83370244016800f02ba49443ff878d011e0fd442185871a6a33ba0aec08f06f2023c0488e4714f2369c05587f50fe502ae07b800f011e249c01c83df1c4e104c3b580f1100237040958d5301560b02095c5830b02066a055c2e70a01023e0ae808f0122168401684b1075e1fd4400876b0aca249c01c83df022e003c2b0812b043e24cc6c994e9126a0d846e080ab1a6617d42db85950cd6518c35b81e4825720043b58565124e00e41ef800f0ac6158415d94f312663864a74893506c237040558d450bea14042db82c90b29023e04885a1005a12c41d787f51002249c01c83df0ac61584047815d0256087c1b0884329e90d8600784330ac6158449a8dbf0cf2104c4a4421f8122168401684b1075e1fec43e87f501e21ffc3398cbd01ee13f4a31837713dd04ae04780910b4200b425883af0ff621f43ff879f0fea03c41b6812b0ce632f407b885505861a640fa93c28257057404885a1005a12c41d787fb10fa1fd4400876b124e00e41ef800f015650cc49a85e7043e1a642c0812b0826066e1fd800b0781023e04783b903360d8410fc15d043d0d8604882f18b4200b425883af0ff621f434c8583195d087e1b681c70abe158437b8703138a0da42a7419b843e02442d0802d09620ebc3fd887d0ffe1e7c3fa80f106c215543398cbd01ee13f442a82f105861a640fa83770452066c9b9888f297e1f720aec0910b4200b425883af0fea2094338954902ba23fa1dcc08f07710eee2c18698877302442d0802d09620ebc3fd887d0ffe1e7c3fa80f1124e00e41ef800f077204ac406856b0a020b9c6728935286602ae4c78d6c811f02442d0802d09620ebc3fc88750ffe1e341b0806f23f20ab404a4039807253ac1fa800f012200b404793c10ff221d42cd80ab1cc2161c32191f88157023c1dd86bd007253ac0078091005a023c9e087f70eda166c2f585cb28c6190c33989328073003c048802d011e4f043fb876d0b3617ac20b80391c62190c2e586bd1c6500e60078091005a023c9e087f7103a1ffc3cf87f50ed617ac1b089270c9a09240558a7708be104c1e0844111fa031401c4417801e0244016808f27821ffc3c683a7082e0a04230807101a2025220bc091005a023c9e087ff0f1a003c04883a7050209dc2308d351ad10de62b085651cc253a4719436186c21fcc04843618ffe1e7c1b083790d6e02440168117074e07ac2af856303ba105c38f815702e6048416a892c86f31fdc3b6809106f2023c2f5928286f32cfc2ee8565001e157caac43618ff621f43ff879f001e02442af85650b4215341dc836106f21774aac4379822e003c219873903de1c9c0ee8379050209dc13f80ed23920e440f285d90745079639785df29ca07921bcc0910abe158c499871f02ae32f20f2c36d038e157c0ee81e50ac20a0413f86ba86c3153404885a10ff221d41b0857f0b46160430494630c761adc2ef4361812216843fc8875001e0d842c1864b0c110d8630180910b421ffc3cf87fb10fa15341dc87f70eda133c09584b10fea1ec43b5836d0abe15542b094630d321adc3a186f9086a179c2f185e90b5615ac8d18361241a0de434e88610fd613fc2718b568b57003c21987390e4e1994967456b9a8250cc69744358ff221d43fa800f01220e5c2af85650c122164473843511dd15363fb876d099e04ac04885a1001e525404744cf812216844938c89008625442d191b3011d04ae64b8091096216843fd887d0ffe1e7c3fa80f1005a0ee470c8a791b2619cc65e80130256518a1ddc0910932166c64287ff0ff61e7c43e83b9812212c40168117074e0db40e3855f0ac211648f1951b0982323a007c927001e0f9c1dd83b9099238d41dd83b901220db40e387ad14f238ec6cb8d150ce632f40aec4e728c504fe30a8660801f023c1dd83b9099e132404883a70012105c64287ff0ff61fdc3cf887d0eda003c2a68091074e002420b802d1272023c2cd87270e6a1b3409f8e4714f2369c07b812102ba048c273856b1b9504fe04883a7082e00b42cd855f0aaa15842b286bd28c635344a2866f0cd616ac2608c991052311c6378c69027e22422d5c091074e105c01685630ac229e424380f302ba048c6c0856b834a0b7c495454d99c229e46778d4d1991003e04883a70012105c04783bb190a1fdc3b689390b3617ac1da892703d607742b581730a9a0fa4a6e80e1256a003a2a6c091074e105c1dd8c850fee1db41dc8db50a9a1bdc65d92f71b9515ae04883a70012105c04783bb190a1fdc3b683b9076a1cbc393828105be1c541f4854d81220e9c20b802d0b3617ac493836d038e157c2b08c4f0a9e18ec0cc85cb09ce22421ddc091124e1534047859b0ad616ac70a83bb19b6313c004863b005a0ebc3fb876d128a389a2d5c035124d15ae2a6808f015602442cd89270056001c1dd83af0ff61fdc43e876d189a15ac1ee8db505aa38ec6a68d968ad7023c05580910b3600ac1dd83af0fee1db46268db10ff621f40038e271a9a0b546c9454d924e0f7c70a83e7124d144e2b1813518c513c602093488773157c2b183b9280a0244493836d038e07ac2af856303ba15842788c7d00ca27945a8851302e61eb409a813118c215342468a7d1b720c645fa45138abe158c19382a917e913c649381eb0ac6) (ReplayFast.packedGroup 6 0xc1a50bc6010b29284ea26877c88df11bc26a468393a611ec3414a0f941e13945954a0daa66153a4feca2928ca2e824fdc1350155136e26d804a86030c0445249ef898247f452649e3921e40024eec3790981275e3af932a93ab16d4adc49d18e6e07a426c49c596d6534ca1f49b98e5626e24dfc8dd0d9926e630086ac936b237419649b3808e0f4a4c7c379252d23e63ae88f89303076c0f680e6906b1c8441a41f183e20fba055c41501550126024823a92d7038c06d812a92771ab40ae40459aba0e0414a91c9008a24ea4b4c0450481207600a881c925324a460d4691805a1a424a9d1a507dd25466f58020929b1d541b0494b8702057414c86ad0b7e09024a4c62d07021d7446e815c928b2a3462e8b16928746941f44941806a0fa249dc1dd048124e625680a6926f36ac3578594926b0f2c2e14933886e2f6a047c08f09d613845fa492f87de0fcc22492e6925b4cdc3928d6a9257033402d49278dde50aa24dc49b09623da2490c10d252d24767888f1f09323c5a48ac915123612b425790f4923743c42589110922b47447d884ab1f69243e25384a909464592356c6b10d5a1652484c8b102552416a2b896891ff1bbc0c9851891df17ec0ae48e788fa0082004c5a70011230608a85588e5f094c39748bf8dca20a245ac2cf05c922460ed81ed01dd223e04080c28d7f1afc36386c12291219e10481c490b71ca439d866090ab275c09146bfa1da1af4874424b8d7e092a424cc791a9d20ee41d8f4490871d5c46c8714907703440668eda827b16fc09e48398eae48ec330483394ce3b1217ec225033e087c17e822f0b2920a63aa8714903b005c474481783c207640e44811846e0082403c1bd036e04aa3f9c77d0f36047a3f5d32108ad1a3e4e589c10d1e27323eec76525dd1eb610491bc8ac7321c35e85630fed1d0e46e817e8e7f10c422b47399b160cba39acb9f09de28aa397c59b19fd1c9e0b6816507551c7610b80ec84870bd412146d7806216a4a4c46bb91820d0a333c75d1bc6199a34ec8dd29c51a5e16580208cff22c48fa467b8c820c1233cc41f02fd19be0ed81ed01d9197e04580208c831c8c39986648c3f1cb434388c28bd717ac7d984b31f6917ae25c84b7220d174616a82df29b1065e00b80150bae065a2dcc385175d16ae03881a700520264a6b811e8b4b0a7c1548b788b0f0434010456b831a00822b2c8850ac71db42e9454d82c6059c1d5854d014606cc0f24561829604522afc1290ab115562d894028a9b0eac46380a28a3f1d649b64049809201140954513804e24ea125c599049513fe258885524ca277a267c29129f1001e0038908808f001c0234461800e4eb222fc0070b7110d6003890e845f001c1174403800e100a20bc007102d0fee0038cd88773001c60443b7800e56c21d5c007295d0de600395b286db001cab94361800e5702177c00723cd0a360038952843f001c33f41f1800e471a0f7c00727dd0436003810c83d7001c45f41e5800e4b820eec0072549071e0038c8c8383001c38e419b800e49120bfc0071169040e003810282bb001c39f412b800e07c2055c2ef1699024614e829f1369023e52284dd148500e601c808f169213945a3408f89d6559a01cca15142e137450c400f91ba1b42002c011000a0252004c59910ce1a5a003c9270072002400383df012200ac1d3836d038e003c68887ad05c20b7470c8db11366389c6c9867b0255003e04883a7011e26cc007408f82ba0244004802b011e49443fa876b124e00e400383df06da071c055893d241a16943d682dd0a3d003e0ae8091001200ac047800f24a21fd441291c1101a0db40e3845d02fe1eb41718e2b1bb650cca238d6c82ff088c04880090056023c00792510fea20342cf8039072e344c6798d2b286616bc339946919ed057649380390012001c0478603011a003c21981ef03ba01042d583b701da019a055c03919e60b74699408f924e00e4004800707be02441b681c70e4e1cd404787ad01563914711848d09920b846e386d11cc20a343608512815715942b0836d038e53a404787ad124e00e4004800707be0244015800f08660e9c17082dd015619e40bf84131c32389c6d8867b02b905fe048800900560e9c7198db30ce605764a1812b8d8249e2055c00903de07740078433011a03b42b2817e811f159449380390012001c1ef800f011a10cc0f781dd0ac2344469194e901da344c209817e801300e4048808f001253b465f4009801202ac42180391a26003c048828104ea04ac6918cf702ba167c325892e81570db40e385610abe122442d400980720022047c08f012202ac2cf85a105023982055c039001202ac095c92709e21ce40f789408157249c1ef803902ba04ac0558d1082bb00e40558cf2825700e42d7828104ea09f409580ab1a56348c67b8d0712061692095c27d04ea0a0401c8091072e02ac6918cf71a56317c68340ab86da071c0df872f0e4e157c2b0828104fa0702047c039124e0db40e381eb0e6a32fc3d68ce112720b841ef8ccd05ba336c67783031992140466182e913b900e6048802d015603e424d803907561ffc3cf812102ae1e343fa884307ea023c1cb89270b0e33bc5e7806f012a00bcae84039811e249c01c83df1c66389c04880ab093600b41d587f5104a20043b5800f0992104c09588fe8157)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51e4a28b3a80bf4ea402f410fa41e0c2a02fc10f0386017c3ae8a60821f177402fc10f03860dfc1db814705ee070c1db805f0d76184433346bb876e070c02f864126ad0ede0e1805f076e1aec08748d1999e534c67148c797ce14bc55b48a391660c0a354c8c710cd115628d85190966154a087c455021e18440e1805f0ccf1ab49ab410f88aa070c087805f28464d5a22ac10f00be070c921827726660ede4839404832f2884a328b7e82df008446688a2821f54bc22a92af021e199c30893eb00be070c9a9816e821f199c30893eb00be070c087816f89e22872087c6670cae19441ef86110c2a4fac1f281c306fe4f9c96c80b5046a252c2ca86810dde0edc2a784bb0095017e49c88d102de017c0e1837f0d52028406d809d1166038c095810f117a298c3ae8655032e057249cc05f0eba05bc0e18b510cc920ce662860685ef25ac070832124d1017e22a81c305ee0b1c02f4497892e24e48b042f788aa23440e182c7117a00bc0b782d505ee0b1468c80a1121a0b7413a827d1b6e2fa40b780c50c7643ac7d790ed1d8a419c012859d23f221e43bf883300a919ee25f931085ef0274459837f01c20bdc33d48d188aa0b540b781c327d603ac3208663060a13c4020933304ce232a1e7cb4d16520c6c50a416f82de070c30886ad058e0b2445e88d70c4e08e42ec83cf0b851a7632886570b6e299a17bc0df01b20104550812a82df070c17b8211028e1844356861506fe4be419082c7058a235c313934f00be08e432d815d0dea265c468816e85ef070c30882f718661a746164c338c221ab41bf86510cae196410f93eb11ae16dc1824c2d88aa070c16488d705ee184435693eb060a170496f81c298473b7c129914085ef070c17a82f70c221ab456e4bed8aa6153c28484c09543043c45e4a3186f2135a512c36b10510a0ea1d874283870a0c30a81c285070a0c51886bb84ea4cca141cbed0506289468c8aa10caa308c35d8283154219543998bed1462027461646bb94620a0c550865104fa19545128c330d752a865508455144a34645f68c2398662292550c4551542308c3208bed146202741418c2d944a30b44589206985b30b49fc8c418e3e242ca0184d7079a31ca550c455184619943948a31013a28946208211028a22c490580d9154131066118c410d770a0c2ec8641146209d49468bed013a02845128d19188e31149d586bb17d1311604e8c44988f3024622c3df1887500ca024c4184fa28c2619c065294530b61ef94030e3d30a6043812a98470a045184c19821e04aa60bc245033d304e0cf8247194930267628247203d28c6518952e928b25145a04a3994a228e452b8c5d13fd300e7678247205128c61418bed14621154333d2af0ccd2c4ea5d938d23f528c630882830cb219bc32893eb0cae289400783df16264abca02430b947e0c2c5184c01a2b23fb4258917897db17741414bd784e219925d7cc17183e138c60d466787be19049f595708507490c5eb866717da0a0c13d8455106a2eba141d55f01c20a0c13d8835067e0d0c0878bff80c222f25facecf04a644325f6c667248609dc22a883514e654925ebc3570ccf199c9214bcfa1d2094c76246678502199a22dc0310b52116a333d2432a5e09fc13b8bd70ccd2a960a48bcf272d199e999942f0cce289468c8e5b17d92a665528a9897db11549f58e21255e2fb438f803509b12fb69578d1917be2fa6557929d09de244a5efd01f049243a22b8c57122012f3e39b8b1295132f3c5444bd788aa14da333ca250ccd2a9614e834d068e2dca54cc29d15320d245524bcf9ea60d341a38b2295132a5c5448a8a975f4eac1a14ba185960cf2166c2cd067d070e22a81c2973f0b843c74a4f8dde1a1a287c50f0a9d17f62c785fd149e05725cec8af09ad244e4898a56942f189c50b4ad9840228fa295c51d0a4636442954a25944a084422a806527f22b6402f452b8ace14aa5c9c10d1179227644e84c4944b2894a08832e8a0f154c28384c08a5b1d745ab452b86e214ac2968ad496c7238ca784b579aba1982366c75d1aba1b3433086a30d4a235a5a8c2c90c4d2d2607280dd025524de49b815c968f1cac35681c68d9f237436740eda7d603b418380b1058e0082333c4550bba199a512c75d08aa17745124b43826a4c42374c59f0dd21822599c225047a07760cf81dc920f241c6f64b0589662c1228ac1930a292cae0ef808b11650fee47283fa923f0dfc45980210256043c18340878326021a293c91f185a306c2938ace96270edcadc8594926b4734a1c446f829a11ba357c6af12692c3e59f8a1109ce2ce2582c2c70ac12c0e8909149214a351c7e34aef9dca3b5473f8d471d650c3e54a8a87061e2a2a56ed52106092b6e081810d0981204ea638c1e8daf22cc458832e849b093436b480f90264942220c4130882203c6df4ad9825205c2566c15b29c12a864588021020605ca53fcf9720c641ec65e909094f300cc018903294ef00c402a4a6786fe1654356821f2815298e19188f894c31aa419186d482a71acc0a9830505aa37b252fd14b22463f2465e90a694b71304282923e94b32c4c599830f16c5227644e84c0949f16cc35a416f842205ba525c7570e29070e3ab81c2948b525c02d4a438d5a0c0a51bc6ad26c1140e0f38502946b00d44ac850094534f8c8ed4a1d8d5a) (ReplayFast.packedGroup 6 0x184c3674955955a2b7c1a48aba8f07076c0e240ed81da09fc4aa92530e464fcc13b8beb0f06037444983dd154e501426c8a6f2805084e15082128f0703b413f895524a61c8c5f593eb006a55c239ac41b0e6a1c7a20dc783083526964f182a1055a26924f1c9f7053e2e923c1c78305420ab44d1478397460a7c4fa47358e6a0a841568c6c8e6b1e0c14f873493a70ab45cb441b88362d7a4d8c8c30531255613b89549337115c9e8894a93172cf44c4843b167525560768893256a2fac984894b856a246e48d8965139613bc4e3491b853e0ab45c4466f99a617d664d9337083e185a29ad3e7119d10ae549829d15450b1654982a1153503d616283410e5603d20f7d26303b9044695a930881db224c07683e70222177c9f589d50cde177c2d993cf1966501420b842a8223224c07685df0b6e4f3c95588f502c503b60768933112609dc0f740ed926603b41f1811107b225640309405046b4ca43b387230162232a076c933112609dc07681ef82962144669414ba8620104a1780b5052d03b6499811101da46b40a540ed81da50148f08c49193602120b7c2350b29052e07694048223224c088832f0bbe16dc1bf836d085a16cc1f393cf1966105c0f7842b280903b610c80612652114c3918767016a0fa470980ec8223246c197893305c2224c0a5811107c64c44553861700c229cc21585f5160a05ba0a5c21906fe1d6456b841f2656100435984168223322c1bf889305aa185c2c4858f1936241c2008535098204440a58b4928b525165688c3d069a2f8a499c893035d14d620084c5098214d42434863987a2f8c4318c2e92370cbca02803512b1245e1178616922b384c2e086a0921f0f6496f49018bce1ba247fd2df065d224e00383e711261d745ab88930eba001c1f38611137d22762cd8ae5075d224e449805f000e0f9c9408067002e2274a11805f000e4a041ee940308a2501244ec4510ca62274a0248a189ce2dfa44ec6af13a6235a449c05f25691fb61ae832e8fbf227402547cd83ae07123d7c03112a9175612985d48f571c8c5a344ff805a13fa376c58f0f551ae660b8c12859b1bb4166468b8be6224a02ec6eb00b9077611281dc8cff16fc0ae40138fae004a2adc55b2799199e0138c0c893b12746cd4075844201d22f7c59f0fbd10b621689588a070444ae3436d8bde0db2177c9b112662f82167ca65167500660de81b708c1001e00c8611136a001a0b3cb7516ca2c92003c1670032184402f928100ce0b8402181ef02f2001c7108c42800f1d941bd86510bb20f9446b89dd000e47f44f78c1b09de307a0f7c32f0d5a07ba138c3e90086019a109cb8d153a0d2c5b641ef865e4a0495a86d715b9059e145805f003209dc95a930902c71ae41094087863a26ea042d1ed046a4dd2040c1d72ae1006648686630bb21904ac2801905ba0b8c043806302ce058c0949357004256dc0c8894b050a02040428271128a0bba043c66300320f7c2ee864100be019c00a9403010e07bc9568917009507be02f81370145021e33185dd00320b8c16e864100be019c95a803d23b60f7c00a9403007e0a141678087255a06ec8cc81ef17ad021e25a8086859f33b4a024087918a266a00cc6630bb256143f692d100c61ebc00c827504fa021c16a816d02ca0b3c4a5802114d2017c4a580a288fb127c33342cf8aa6027c47280210a920454282847d142d021e00c87af0c82198c16787ed17220f7c9cb83e500be09f44f140198f5e190433182cf09e21fb43458b9125a20f942ee805f00320a141a282df06d2154c0e18bb1122900663d786410cc60b3c27887ed0d162e441ef939700c64b441f285d92b0a017c139850302da1c642a981c323fa006447f848119a2006c088858f0ba100662ff808700310676487819c8a074b4433185d90bba017c2818a090cfe154c8e981c311fe2ec4293891b1f6919fe10492c50cfd1ebe3208663059e13c43f6868b07be4e5c03192d107ca1764ac287cd04fa09d44c582d5098248fc3d78a1708ea283404f80208f5f130491f848902ae18ec476807f14b62f0471680f3081217840cc841105db0bb4374839714be29fc11087af1f023eac8038fdf0ce6168401d88a08f5f4b2408f857d0b421e5448090e085db0bb43d78a15023e3e747ed89031f1128563ca87990ed621d4ae19043098645423d7d06b20623eec88c9099224a088408f83990b5e19cc2ce87ae85db448c7ec916b20f642dc33982ed2a9d1f363208663059e13c43f6868b00c64b441f285d9247e130450a82850f9a05b438c8e1d004209bc5068594942b198c1f284c10fda48fc96885d92b0a09cc1b48a15141a285a50ace2d247d278e172848323fa070a4cdc6650ec650124c5c4c105ca2aa4a7394f28fdb198c167805f00ce19041ef8015280617743f68beb0d722c3a3f6c66300be019c32083df002a500c2ee94048f9b09cc1728aa904da4dd2167c66307ca0f7c2ec85dd0c82561402f87cd0c5a20743f688cf00ce006c0a1939713161404479924123b6165413a827304ca07840ec82cf280e045423a8baf0d0a265e94e84e9155d262e19088ca929752cc1d589458e52199249cc76525651aee5fe8be4886b020421a4667894a278a1dbc55f0a050c2e38f8197920a0aa414f81968387266c0e142f78982131429e848683872ca44c582a315f5)) (q (ReplayFast.packedGroup 6 0x37c0338111006e037c033806107ca042e26281bd19810366030803707ca02a456d8bff00ce118406c81b31981036601b806107ca02a456d8bff00ce00662628019198102a60f080d908c1018601b80610216037ca098061021602a402f8d5d0505042e01b8067021601843b083631981042e0308d5d0d9a27da054c0370082019c06f80d9117a018405483b9029502a601b804100ce052c1918061806e24ec06f8061242600dc49d806101520f641f1810b0a720274391940302f25012085c31f00c300dc49d80d901be018405483e307b208c445e82f90216017c24bc38119a5042e01b80df01b2040c085895a85f3017c04e832f12b2247c3918733264e37ec54042319276018411882f9121e50ba17cc03701be0364a1886b0846300dc05483d912760f8c06c805f00c222f406f9431065e0be4081810d021615840c689590502028416f931104ea125c30f8a810c6614fc71c8a89046114fe29f82a1055622845bc453f972a139c29f414b84ea052a358c8bd021602743ba88a30e661ac49a58043266d24ee01b8067198202a41f1893b02f24a041ec83630e46310a49dc03700ce00f402080a907c6001c1d18275052524ce39989b8815300dc05480e11281243e01b8275121d1ce601693048c3f55a449d8a2b053a291a29fcbf7053a2e6224bc53f266e04f430f410b82163062138c275266d02a601b8067198202a45f5827100ce00fc91e83630e4637844994271806e019c0548cc100ce001c5f583630e4a1ce2088ccc1036606e423040a9806e019c01e8041007e09c4140827502220a4c22894231bc20c2a053c0a9014e12bc24b493b85565442158c7c9056124ce48289d30e3d20c64188406921f052c42848ef898213146d0850524210ffe6d084c10b1e0ffc24345fb8bee17ec0cd8ca890c74a04431840a91b7381450d48939c4a1312431c03527d20e8a418c5f711dd10e641884388f1312bc3c44831a456272421b8c108fdb041ca9b47ab941a13023b3c0431c25039618f80e48e7320744a545438a86269a353cb15054a2bca29fc6350e7226c229cc32f0fda494a29bc7550e2d14664e8893689c30dfc49d445980364a5a215c8dd19d5103e5db871c864b064c28c808b12a10bfe50593e8858b184c3568212846b10ac16282ab1525084e20f841682df1314025414d8a7e0732072c8db05fe1c8c16c838c811f12c44ba404384d205ba01bc043006e0f94369804307c6039404740ed8e0e06acacc408f9126010c1f2803701da06bc04788a51c92334c530954c81cb010c1ec8037072650141ae838d087a1c8c9409402811f018402183e3006e08d44874043806e010c1928893006e010c01a839306ba0e3421e92b50e461c9494092ab280623d439a40439126010c01b808f07ce037401a8de319a65014aa682b511860aac9798a4081bb114c0d7408f808600dc1f386d31126010c4fb8cd3266e09a4133881d006a06bc2298dfb004250143d5814d09b1010e449803700862504040d4df279d010e0478043006e0e4c44983df06ba0c942ef838b0b660202021c03707d2010ca0a8066811f224c499803527d601841f4803719a602d46fd88cf0ece140451a82c717f6501201cc2e305ba103c142403785c2084c194803701ba0f946ae889313ee00d41f1930d0d4e12240478039055603945388a7a81cb13845c140dd806e47f406e82130646140407684590912224c194830907ce24cc986853714e60a0c396841f0aa6067466985390302146429388630c96300206ec213065203b444982df01ba0a1201bc21305be0b5407283e51aba562407682131052224c19489f7050a00d41f2830907c614dc01b8a7327d61a9c41880610682334c8e988cf08aa045422c886304622abcabc899b855655b22e8cb772aa1039616a82df1126084c1948035064603b414280dd0d921404072930d07ce176c29b86a7050622fc39685f9107a1a1c50684c5125103961098893065206ba06ec0351aba27dc1f4806101ca03746698381119e17440868a488873271c607843918691a9e353952928064fac940486390c62b424a1c5011285103e207946c8e3b53040ca946c84270b7c01a821307c61c7492f899b144250124cdc0ed050a224c03392b52502497c4a5803d24be09a440e89b10e661a0ca02471d81da0b7c170828505aa084c38e832e885710ac560471d87c6224c0d7931119a6018453993eb04d2099c356802115ba158423a816e84270b7c0768893050a0b84109871d24be224c15a899b0c6a55341508a5b97162e1c2778a2293374ad44cd471d806a0cbc1bf89590ba306bc669806101ca037422982670042043426091fd1251084e16f80ed05aa0a1452d925f1126298c31a925914e61c7429b925301621c842e8834119520ad4aa682130461298e92f80351126019c4a5881d279e0fa252dca5b065d298605a876694b700d444981af19a64fac13486ad15ba4b3c1f44a21a7d650b4929440f832a103a50ac58b0bbd1d3e1a48b1c8cdf2c645948349169d0a0e6fd8cd2821f043c58540ed81da19bc50a80ed0cde1d3c076803507d2176c449866f064a537c0d78283107a326c6694a1587ca1b4a141c58f0506185a4fbd281255623a41d149ef986a0aac5f0466f81da0ca444982770cde044608883a284d7107ca93411382262aa4135802093c7) (q (ReplayFast.packedGroup 6 0xfbc1e384568f5b26541a589848eeb2d3c1a58b188de70cac003436d86da185a352c72b0e661cdc49b469f8642001a210c38108ae2bfc2f9842118511496632852518e1122e24586088a371bbc28d449b923a126c5b78f588d2f225c61c46339d8a033479b45b1805a009c73f45279076034406a8e6a86371ab49a74087810e0c6a26ec1ab15a9132e8e191170e0a443a246c6a50c6507460e88dc481bf037c4db440f8112103a245d1ef075911de0f38b2a880b2a5418a8a868807087c17241fb840a07ec4ae43cf8b3e2174928403980720f3c02f82772482058a1e7c27f1a91064640993f509d613a452a418f97ca2f842778a3e8213064434b833e8073042401c83ef125e4ba470991a50c5a32c44674109831e00e4a11934f1272538c5d880391c82198c228818f02ea508ca7189fb031e05d401c942324e20424934885b0c1e1eb41f783cd1c82198c228893929c6563431d81350042064417194e5029243b487490e30ac63b120c7c03924ea00e4a1194e3031e0ad212ec2d3155209720c7d4e300be390414588a5031e46b4081830a8757150438d43a18756028a1bcc6e529c900e601c845100721d8c904805f0726058a1b0cac917ba0d1c5e1431993aa16542d88a30862f0f3c5358a4d063a2fc2187c37908fd021e1878317010d0c3e4b1831912dd01864c68992807301842db8039099619541b040398a4e05d409a9311007107ce8d084dd13ca137c4f841038c5a14d201cc52700c224e4307805f00722ec497c840302c500e6293817502060b7403085b70d2a1bcc09a8df102ee082430792690c760e8497c93610c4e4a7c20187230c8207cc22480390aa60c3a201c04326450e862938175026a04a403085b71be205dc10486950c1e49a431d91a5047a0fac504862d264619744c791d30ec20c3e1d0848c80c31774030426d84da54920f9c7330e56017c35687cd014501862938175026a4c440304149932e042a030c52702ea04c409a8129022e24e402f81490e661cb432a862b2a3e4d3c03080ab07d649c41e68627004211dc0c88a8903e60c3caab8a590a5e2c6c3a38a650f8507ce171840280c3149c0a48733269e547c3968175026204d430791db127249a416e82e306822ec40308c088293149c0ba8131026a04a430789390d2a49a416e82e3145e07cc055810302921c8432e834115122ec4201d0e5203e3b1487190eb00620354a6541f38a4e05d416e8a2f05c604c409a81291272040c5d8860f23b624e49348c0903e61c841a0806182162abc2748a9900c107ce34a860f24d205244c7855303e60dc460141498292199420183db1689100e2ec866506f2100c1ed85950dde1a7c202848a8a4f177429344cb8eba190436843618eba132c368836111ba1dd411e47df825a07023e6c07f04de1802379c151077218b43e6872309a21bca3e6c151116a10a2293c527051636da359c6b30d8b18b49f387de8a4f149c1458a411216017c15486c48a4f0ad435c87cd0cba19541ed85d90a4e5014379c6f312b205443bac2690af9149e3e6865d0caa0f6c1f087750a4e501435c84890bb218ec37985e10dd11f363e68641119617641eb94050853256421448cb8c820fac70988b5a34a013431687df9196006c46747cd856a1f7c0978863051619042ec87cd07ae12dc26994048f9b0b743ba95850c821f3429348638c5a23d23e6c48900be18ec37485e10f9a16523efc7df056911b623684c08fbf218c313862d0bb21f7c1eb88a1a5e65012431c5d910c6490447a88f304e622d42ca48638516201602f81628fbf1dd4ac286410a4e0a2c244805f0c761ba42f085950dda1f36343846d06151dd676982472059149e76382472041137627484dd13d1123634a8175025204d42018527221e43c476790fb220e009c24694aa8ec3152c4c783a08de716542d8837909a51b3655980608d63284459f84ed166d1a6e0a489592b72090234ac1db03d205da319c72b0d46285a307c1d92635164e7348eca860b1ab4182431b92be264c18d89868afb16dc402453f8fbe4ba45ea815c89ab23f402a4497804e0152240c59b0b3e444a23ec8290e56507a214c60f09b1100634d857d0d290f66389844b0b250ee68f091a509a613542df860e82a3312411d8e13047a0544adc42f98e2610a2141cae712fa10ec575411195122ac408885c900c301845df834b180d08c6748856b067906e6383833683675624512418b88fa06720a5c1a91e3504965e58be7068e2b52085c10b12aa2fcc1a58bb882232a2455885c91565042e4aa834d068e2f32081c8d906d6292a06fc9f3069226b206ccbe1178a0d2461c40a9986a1394a858c2680cf187430d8a9e80c32acc561403f835606947ea401983be1f32003c06107ce001c00c837b092d00de1c0837b0745006601b801901be019c0d980370032037c03392ab00c20f7c06c81d72a520f9c00383e50216052c8fe929709021a042c78cc101be08340de88632689006603083e5006e02a400c8bff020604348fe80d907be1bcc56d83e70249006601b8067022201841ef80d9006e019c01f952908c24aac1f3800707ca0064660818b090247f497e839e824b0494494401980c200dc03383e5003106ce0dc8cc082970e7c1068cc081b3036401b806107ce001c654814b07be1554200414b813a4a0206cc03701b2) (ReplayFast.packedGroup 6 0x4ce21a888f0b0d042605d842e80cf019ca41804509760a0413b827f0c2e0b8400385f117220c8416a816d00c60424120871905310376a338bf91739019e033832b0a11019e033945f093e03741f44067808a12ec033849f07d2115c31b850914fa0e8a033c04509761084a2f8759093e184c284816b02da04cc552851f00ce0e7c18791fc8a13001c022406787021cc428c80668843127c1f480450976001c0b2816d14fa018c21083a289770194003449f806a011223fc545232d11669af826526ed10ee170955a86db26945838b61054e26520b7c4bb0876121a053ceff048e414a022c16f014e0db4022930d19650e267dd815b1da905be13f80a724be05bc1b6c0a70eb24ca4053945f035d029e14080a686cb25b4150896082e327f41b2817114590d964fe94651735029e1b2837b014e0db40224365808a029c1b2898106d90d96053816e85330e8c1ec88c10d0a0e241cf416f808a0db41c083a28173157c14c40a7808a029c05c83290eb60d941c881d70c260dec101831914fa0b840b740b9814e1d6c1bd80450e1a0a3419485de814f0a0405c8981008a029c36485db0cf1029e075844b18f235dc4c092cf0bbe4f3c50a85b3257e37ec20b82e1098a029ca6484591195029e997847f014e174221dd519098902e605c836f008a0b841408277123e0734386870f08761ccc2ed86c928a6105c24f8637109d127e22b8dd28877177c9e785b3051a20643c1421d933e3ce48c840b98c26011417080b906fe0c8419186ad259e4f3c0a9841702dd02e613b8281008a184c21d86c9065620f410e849f07d646941d1829305ae02e4341449f8dda0e8a21dd2cf279e109614a83a280bb2d54a3640598fe60162022c04517d60172141ceef019a3d6202ec04506ba017210ac283042a109424f843b09ce2b8224fc4e715c51096501843b1409108e02987b687f7069c0d58fc6871322e423a8559052508be1068718842b25e4273895c82ab308c7388253093d01760228327008a01749f992530e421e8414082e1039e212455388cd1bd613140c8405d808a0c9c1f98045063e0fbc22b83c9083a0f14212805d290201140aa837b06c6083439083fb042a08341bd8921296e15244728a1e82ab0174a41845707de0f14a40804508321ad48d293d1079210941bd82e100961314260854f1c3a1424283815502560e2411743c788fe47f210acadb05ed017602e83f282e3138c2778a2680bb115c0b880450eb60e440ea925b00ba0fbc022875b0c260dec21183c7116e0b844ee405d8eb60dec1f784570c26108c1e2841d078e1f0c45b876100ba152a0b8c045063e50944a993d0808b0a040224067a3224a8426f947e808b0114033827705c208541f98171088e2a9c28f94e88abf157c9a8404584fe011216dce85019a126a022c28100ce2eec1d182db008a23cc30b4045808a22aa118c2192911044622980a2808b0b6c033827705020b8416a8045065e15bc1198231098a2dec088839f08a60fca022c75f06465624022456f85b608940cf8067065e0bec1f9856f122d117e99c91d686b716341ad42db80ce0b6c1f783f30c2624743ac8447137e0cbc1bf86ad08be15d40eb8adc923b0fbc30986cf065e10b413b82d685b7019c1f984470eb24ca41f7861313c6143c1cf8b4b09da0b6a033c27700cd22ae70983ee90df1af434946a9a9721aa42a940678502019a3efc225033e1f7a353c2350d430d1c3509565053a2dc2350c2ab0d4d0b5e48a82d687b32ac454489bd055a25ca16bc8b90b161a8205fc54710dd019e45582d700ce24742e84067915624a413f82e110922ba4075843318f20b5c05f860306121314260851d154e185ca4194810a9e4e0423582d515021adc427892f15122abc55883d900ce193c11a824904a63992497caef16062c041298753141d24a616b88ab133e096c1f983ef08ae0f145a948c1852607840f388c0923f07840ec81c4884b0fcc21283ee923b2c04275861e91570b849a8936326a20c841f791a50e670a4c1d1422f845e0fca2e6d0351dbe447c83885cd2281041e14a88b905261ccc3968559020e543a3f5c559239114fe4669362817f184c36780bf05c20cbc29f955b074514fe48e83f2817f0c8c16a8321017e0b5c483804a85af17d49909424817f0b5417086130d5a34dc69f84c50a7602fc3f583f2817f0dfc0ae84c106424c8446188ab05ae11d429f80be923b4c84376821108ad1fae1bf86ad045f08bc1f746eda9121faa30ed4e71aea103230dcbdb069a2b1a033c61b0c3a2ae4033834d171d143e8d289a125cd10c605d8430817f11dc18340bb817602fa117c22f084605720b4c8c90a9e143c283816902550b5e16b939084071c9410142d785ae1bb246ac6bd0801074e39181d282e323540b847ad8f5a25c2487d3f7065d232e8ec94e88d031a9426b41b5837606d4095445f8e1a105c22f863880fb1c34340807c916b279c1f942c586fe0b12457c08b115d197e22b83c9084a107432f489faa72230a286c50d0255217614685de8f871f0c250c6e50e2d127e7fe81a51ed507be0f7823e8223217444f8111093e12848b4485d90ba04448c484a522c50d266108bdd06922f0a44fc49f0942449244bc32f23c2012a3a7cb5d0e9e2cb2371d2dd0dc521768a284a5223d20ee6e68fc49027227c02a47c387e6)))) (q (q (ReplayFast.packedGroup 6 0x24604885270d9a244c27385a481230d8c04884e712c60a744b0409181222672081c71f121626844ac408587da18441e482770502040c6a4808505ba07bc0a882cd29ce0cfc0c4833d1aea187446b854f0e56077c08288a30bb24afc4528087090e0c9438f890508462fd20a8c3ed0c2209dc081808503de0f240c3815083df0b7409a86950c1e28dc988932300724a3424141879a9236da0a8c3ed0206352413b81510c1e090a0a8c08505ba0fb40818d490c220a0413b83c902a2176432c865111ae164c0c38137025a4c443f580390d3a10c20c3cbe9120a0374202892707f6439a0a8c2dd1a92021c5f4813726220fbc7048038810f1afc3198bcf132502161f681030c220f240ba82e5010a176432b865111ae4dd420181e90d721a0438f408582060b940ba83ed1a9209dc1e48085059a0b2c46b8627058e0c2c0a886ae810b040c172817507da352430882810792021c06e8085114a2aa41dc84d709a600e47208019078a0f5454482cf21c9021e08182e502ea0fb46a48611050209dc1e4845b0032247c9918187010e22941ac86ad05922b7446b86f5122a077432d83f0830f012c38f890506b21ae472085930cb611bc0c3823903dd11be11e8a3d24c619fa22dc3ed0792040c6a481751b6e0c5638f8be9179d090e991816282070fb413b82e102064d4499182058fba058a0fdcaaf0d9a138c102874b0ada215c3f88315053e2de2081c2d507da18441408277079207ec06e8437270e0cbc4ac824308f6040a21bc61101ba07540eb81d9257e495c46b89270f4a1a0a0fdc1fb0792012a0fdc2d505c20fb41e481fb08b610dc23692f325a64e9c1eb9371065d116e0fd82e107da0f2432d86530cb2395c4ee83d5114107ee1f68611050209dc46b85d9086e03741e592bf07e24ffc0fd844929d110de1e49404886315f41978038885b0a8c57843fb8a42271a021c53507f6010a17ec2090f1d061e32d86530892138417e8881030d10162a78a0d149d0fee23a85608383049c0e043ed8792022a1e6ca890a4d0f261bb861113690dde20c81ae86eb10dc30d8c2a86c726ec14e89a286b314f44d343438c261d0a192ceb11d3a3b3427d8ec885a7091c16942278492089a135c05f04d501f62f8807c84db1bc41364013805a004a18bc6e70a0d0c5654c884085f316641ba42db8bf217f2169c64508b50a6e1bb855a84bb56045ef420f804e1cba084c3c9021108361c68bef0715052e738825307f6052c7a54201880a27e20fdc1df03ce22ba0c3c6ad030d02fe6c680be830f11dc181412f96b62c3418a8a18817f49b41f79427136502f610081fa81170a0404580bf035e083417092c5008a0c7c1938b7b2ad62fac1b1925b0e4602f409740bf811602fc10493dd0262018c1408718817f0a0405f9261030e022c10785430e1209dc003825d05ba0a6c3ac854508fe1b8c39f83a2853749844529483196602f411e8e410d610976107870905ca0d645bd82d30a8a52020c3c281017e4984045820f0e1209dc0c382dd04ba184c2a2919d14850976a4082da830f083c3848b8124c24b1448f8cdf074611dc0c3829b004102fe04580bf026e04b4988825d050209dc16e800705f215641f691c90376080a17cc25d01160d9c1d142db87460b1e2ac88c32391097604587ef2902520c05f808b026e04b416e8cb3000e09742ac88f684bb012c8f688a5047a054e72082b4817f022c1728281250a054c05f814d26224f641d1839f085a2294685415381164a140a9421580c61c620e0c225033e0702072c0630041037639186a481171bb430b85f12a4e2a9c13b8281196652040d782db1722001c045804505c20c7c05e80dd086610e44c5858705f24f1c1e2821502aa148c38940dda622185c2f89527154e32cc00380dd07e2106c12e81e10bb61154072425d88361cd41e683250a9e03962af852312362cea06ec43107aa11bc39a408b84ee1bb45538281035e0e2c0ea81d90116520ca4088f70c2e17c41a1838d0e462e44003952719660b6c06e8455093e153c12e82e507e219e470980e484bb4c4425b812f973a1cd206ec2770dda0a040d7838b03aa520430b85f106860e343918b9119660b6c06e82e5000e0c5c3f682c704ba012a06ec6ed035e0e2c1c6872303aa2e440038277050232cc16d8317025e037402546ed835e1d7c68d442d858e0b24216465fa59e285445c43ed820e1bb49678e0907d9120e9748296885b230c29a431787de197c1f942dba4be06ba0a9c2e52a4e054c16385350745054e05e83a2810b31240a9808523c1021e17282812622120c003831705b6021a121c42d12b2090c483475f835e517c0d783270ebe1d6c1c881d709424afca02475f808a55ac0d7875b064e184c1c881d70d02501239fc89f23911cce0fe81fa8e27533c61c467baa6225cc4d7834712fd061e0c3808a8cf32aa433d45db83c2247ca7f458d87c201122c3cdeb017610e205ec6172906520447980bd11ed15be89c86bd22790dce13282cd11860b541b9401b80360454239840c8abf45e435e9176817702ec38991c48a131424a02451f82b6016228cc9bd1b5e2d82284c3d512b110c61ea843108ad08de11b88ce893f0f5439f44258406549a17cd481154e0be421c404580ce0114210c6f3279e4b3c00384bb064e09dc212430f84ce23a214ccb91000d) (ReplayFast.packedGroup 6 0x1260328539065e1c843ad8217039e012416a8a7518f202c4059840f04b233ec0108bd91bd614a4053814680870dcc13482670085005e22982df018a036c071809d002e0c7c9f9817105aa09d41ca83ef234a072c2a9818b0aa60dc42e680a703f9072e2628bed03e1021e043825304923a4a0b8c2df01c6005c22983d5013a0e44391940303950216032805f0e3e05c41508b96802f0b54032832f0466241c13a8065065e027436b896b05de08cc225845307de384c14e82db002e0214477889685df019419784530a1108ce05a80e304ea214499b82fb0e5a08ca021c6ad060e133c02142338466230a176c0572522379a105c7231abd072e0329404828b082c0e5812d02890b6e499830685af03ac02f858c856353ec14482b10f690b3e10c80b7089e03ba165c411087d07161059343038907c60f884c08593017c022426d834a3d5a108c4d10b7a19f435a41b589563fb20a2c8cd03690196032826d028a08440bb8143117a14fa14ecded27ee0f4a136c21100ca09b404e8b9e84df0aac55b426d80ca10ea119c2f504662e4c343424baafa15c2024d48918f20122121c07107f908de2f48196842b439c8519035228a092c8a041fd8eea2a3a0f7c04d004105fe31c817e83d746c44f641bd997206f48b4859d22cd06f62cb859922d5065e2ce860d23de47920b4c497004e52320aad17d210645ec86589032271053e25e8828829716843b841058bf6489a081c59d0f11037e690941704da520c2ca40d98c7a217a05fc73303fa286205ec14b02a902ee58f8af3054e261204fc5dd0a59022ead580bd159d02162888408808f0b8416f8047013e09d406c8151010a022c320832725a217641bc84c505aa10141218594813f0544042804701161904190815705c2130426282df05aa18ec2448a75013e224c03f8bc1017e48b4a018dcf014623bc2f083eb082250bc0cc80f305d9027e0a88a75010a011c04595850bb20de417084c1098a0b5450b84750176082404f81ee81770544ac28a170c824b44202408b86424b442ec83790bba0b8426084c505be0f9c32a865d1b1a27742ca80bb01be09d416d80d9011502ee44980ba81bf36349a884c50c02037c0b4851702860bda023c2e1008e224c16f8151000e02ec1f58cab017f224c26084c500fe48b405191dd078a109c1ff81bd0e52043205dc44923a648b453a4047810a17641bc85dd05c2130426282d502a2001c05f958507d602ec13a8a1708ea0414081923d013e06f40db832f00420dfc02341058c820b845f58763065e47740a741038bb20544ac28a170c82101205dc00707d6190416f82e1050a040c05d923d123e305413741038c822fac3b191dd04dd02ee1bc82e1098213140828e1d0c4e02ec44a826e817f02142ec85dd05c211441ed80be81bf04142a78317142d02fe1bc80bf247a23fa05fc4c50982153c2359404810b0544042866281174b5c23583790a9d021622882e10982131416f815110720a740458321010a09d405f8dd501b2041470e891102c503669ca8209042902fe042827504b2022c0a882e1098a114416f8839053a508c196958d0866147426082d50612162c96b80d917da0d040a386bb017e1d4c4cc40d984121c2417b40bf8c5214745f68e1d06822a2406f823710c50216045832102a2563442d942305be20e4224845105aa0b8453a8085032e13042628475080a082404f81b703d602fa042c08d02a2563419f84c508a20a74a11832d10b610cc28e83090b1618a496b868d0e82040c02883dd00c6170c14b80a50d7602143a989991675021635d80d90f2202144e54103a5ae0fbc16b81628117054417084c508a20b7c41c829d28460cb422482d5000e0cbc1f78103011609be19782e1029e1d9c2ca8add04de1b5a081c00707de054417084c508a20b7c41c829d28460cb4197958d08920b5453a8103029e065e3138595142e1f344498408829f163c236850f07a6053c56e4103800e0fbc228808b8b12022c1e58a29032e040a14ed23d14ba041431342958056398a121ca7504d2058a053c0a704a6092474a4239a64625a414a420582d6001a084c017021107ee1cb8399229907be01080630f1d077e4e384e31385071e77c80cd1ec5062610d855282a309fc03040df83f619ea045c5d90b820fba043cee1048e40da030c3c900c21854045408581be138c4d5406187da01840038277010e02141db9322810f0a0413b8061000e018c1f687dd25a21a7c0b6816b05aa1c6404880870bb20f94ad688d724820414262818b038504163d5855281230cf46ba856a810f01840038063050205ac0b6871905aa059434f827707da1f7496881570c220f24048862d24824c8c99095b50fd6469495e81e1022a38740828943106a0ef422a848902a2021c17782cf07ee0aa41fd8187a2821af48a241518cf61b34557852309c60dd42af4105800e1f7496886030866196c1f181c7098a1b640a4818b0156246429280af13b502460308007040a0fb2043cfc1226e3d142d59130810b0814003406180c20fb4042857703b607640eb84510ec64d1c67692d124be18441e4827705024c8c04385d90ca2235c2018a67262610c2043c557106a0b3499f8b33114a3904544808680c30fb4042925f07924b442bb81d903aa11443b1934704ee0a0416a9323067a10dc04883cd00c1)) (q (ReplayFast.packedGroup 6 0x41e3dc855c817f03ac0a84099875a02643fc401d870a093c0188ac505120ac459a87c4802b02fc00e8ec3002a3cd40959097019a093c4c440bf803a3b0c095909702c204ac00e8ec3212e093c0328a10803b12ec05f90df0256425c36386d3003a0a645a540bf802a3cd409e90e1017e0b8c854801d025612ec1f290b90b3e00ac04095610ff202648328007053204a418783a2817f007400a8f35027a4384095909705ca02fc86f83df097609cc1ae800721820e8c83282870cbe27b497187bb0a021ecc80e8245234502fe09582e5003a04f487080151e6a425c2cb827306ba001c83282510c8a019459791f913220a8c0f5401d8c7604f487080151e6a04ac00e8fad05ca00a405f827320ca17a41f28297217102fe095801d027a425c05f800711f2508c9ab8bb0817f04ac1ae82e4803b0b8c31d813d21c2005479a801d000e0a1409483e52172167c015848b0bce431404480e4803b04ac14590df05c642a409e812b212e23e41c282510d8e2cc200ac0150256425c03280071d86093c13e941521520e145924015827a4384095909704ea09f483290a905ca0e1408b8015203a041c122828915ea0a2c5f587ef1722346c1ca836d01762a1405f87072795005609e90e104ea09f4854812b212e0b946d287df028a3b0c127801d050e028c00a8d75047e4d2411d85bf0606075c1c583a310722a220a2c54d2569007617287df2152425c1c29065049e007406a90cf04aa431444c87c10f761ff43e382b30c8a437c1f0855d217104f609e82811e6904f617b812b212e09fc854838505ca09dc0468da51d860334127801d00ca10f463c8d77067a05145458a890356184c20f90db1486105c46e88a4803b261c3f78d1b003a1eb2095c12b027a437c14082f705ae054409540678162019a09ec2df21520b847d6812b05023cd40d282f71d86094c0a8806518f2353c0ad89f8825704ac76182e105be3eb4854813d1e6a0c941a090b886b31c1c56a434199e2056c0d2811f0f321e1c0668096864b0b847d682df215204f479a81a521c204ac761859f06150c5e28294c08617056c348413d85c23eb40958ec321c204f486f827520ca17a418590cf07c242e42cf831707b6430218bd065061b00cc012815b094e52840b492c90fea1ffc00891c10f02098414f94768617438409e90df04ea41942f4812b1d860b847d6802505be42a406a864b052e42e41eb90c108820c2c862877d07661e6c244815b023e048407c90d5035212cc86d430b804a00cc0ad8054852f167c245413d82563b0c1708fad004a43842e282530b2e191414b90b90616433c33180d50db60934860901d009b013413a899127f2027448a81ef262204f4a84430b804a0f54860815b29264a44a3b4297a1c204ac76182e11f5a0094107c6450b2e083c2bf848a840b2bf400341338e4e4a02095d0e1000e08140ab8fad00c604ac86f83e707ca0b7c86790b92152192c2cf84a7005a52ac49f92c9218a069407988ed1e6904ae003806321c201940b68133203a0c1c14380350d3619142cb90c1040a3eb40b2869f064e0b7c12090a90b1216ec467812b051e0304832828523f221c48e08899244e4312095cda502560a5c086818504ea435479a84c9034a2af44bc82a915210c1e34f823a826700d486085a70c8a165c6d2803b0492524c43291c10ed61ec411383c1127a468c832841121aa0a1c09942f78976054204cc06f0f7a1e1c43a927d01320d2c30240af8dba0d2c0574295a88e0ccc3df87e506a108be1d6889b0529078e338867321a50716016802b1e3d06ee06a89c8829b167c3218bbc824f12b439c40e7824e3372027c04f00c312ec5b1404f86de018200cc30700320284027407d8e460d7a027d25b035d006600c836f0a8e269a00cc30b060e0dbc073814d003212ec030815d07be12ec2ef8a150b660bdc4e08b37055a307200cc36f01ce006422180e7060e0dbc02785b50bbe22fc1ed807c825b078c3c1407d838a0182027c36f01ce00640a68307266a01f49ec82d5009e177c2d984da809f0dbc00c891f039a04b402788e51a9e018423e412d8eaa16dca2988bf0dca1a2403086a3042501f6185830706de04b496785b7117e01f4172412d86de006448f830b060e013c11782e500fa057448785de81cf0dbc18382e1062e48ec1b3812d02ba4b3c0dd84bb01cd06ee47a83a281cf04c418681bb11c6039a18bc131000e2d8c0a8430d86de486c8cb800719d20182185c30d06164c42186c36f0502563c988430b8a8e0dbc1f2871b02a20f84469931303890c1e1b788d925810bde90c83c685df3bb41239040807b118401e890885b7114c030429da8924e3430242338eca4bfa108cec11d661c0c76142078c86122a0f8c6710022000c24c8469075d03a61ce80e88397072c0f8404780be011a0ffc1510cc107f633980f710a907c622383c507a24e7c21741cb888e0f14392845e8323019400380ea81df019400380ee82e30dec1bf88a482bb238441440f58bd2098a071c02b07f24e0a06dcb69061a288a061c0c317c207fc52840c3840e2b62059c0f5065d02c602f815080fb1854022403d807a030a024c4c1009208440ae4049898a01f426040438e02100466291d4802f005c05083691091005e00b8d7718f210cc16f845300920c7c02f8cd314ea0b5403280430321) (q (ReplayFast.packedGroup 6 0x14f443481b92001084e0589007038a40140708e8d041f036c7ed41c5838a080605890071fb60384746863b0381071603f80b101c23a3402f825507c20f5c1d98ff30c821774a0193f101aa0bf448241c18b3e009c24585e9026f09d47cc4099838a0262070c0e105ee401a070c0e1026e3f6a0dfc007053201941d1817f87c6198a09bc1310c060f8c25d812b8532198c0d740e1826240142cd81371fe604ac803864502fe071407082751f3247e443891c10f6246fc11382871f064ad45c8816282ff04c4802812b200e19142cd8d27075a122c3fb87f90afe17842f485e70eda21d42e78f991fd2182c1288249011209cc0038fb91f063f2c458816d00821c1c1839001051e1432095c131200a166c13b82811f323c7c0e283ad0ffe1e340959470826f04c4802859b026e401c13b82811f3211e478f413782624014326859b02fe3c7c0e280d10916203c2f485e7082204da0bfc4330262180c33190050c9a166c13a8f990bd247e41038871238246fc1438007172212ec1d1413187ce3fcc1f28fdb07be3f8417b90070b3e192c09882751f3217a48fc848b10e247048df8287051213c47c141319fe6401c3258fdb0b3e3c7c0e2880d01a2122c7f4880f0bd2104409841379fd204c68e98f98825f0f547ed411184fe09dc10640bb86663aba040c5e905120ccc12f407980f209d413e82e105ba02040d78111071616240eb8a4281030b74170808100f209d4140827d02621fbc92f84191a360e54106838b071a0754390836d0176084c249953b294d02ee20d812f01760c741b28313055a28ca05dc201069602ea097c41b000e1b0420d8ee5049e04bc46d413180f206ba08bd0a70e02428a088c38d041a0b74391940a81b7009c107408185c20b7413e942100f209d406d8129074602043f540db8da6044413e942100f209d414092690c1e0cf41d18b4b0526472435f81c124760f6203cc2e105ba01e4140811728464d8406d854d168600e40e08cc12615045e03c8275026204a408b85b711764c8c6609348822f01e409a82e12622044401c407980f20b8400381370fbe4c4401c407985c209d4140807904aa1d7424686d080f3001c13e82e11a920b7413a8281022e028c12a8cc11aea01e4a3381bf00724c4c25b9587164e1454294821507ae0f840bf86410601085610a80a7814e2a220dfd3231a9208ec9a4954523da20e433087631b6e001c18a41118a9a036e146803701b61ca499440db81b60a340f4873707020dec08884d7037e08765408065043906fe170943a82230a341c0837b2a7601941d140db851a0e041bd83a3037e09d4046811105d6067c398837d0e520e0417082e30e2e036c6e48da91ab235fc382828906662dca06dc275033e0dfc1bd82b305d2036c1448d791ab61c142dc42b39b0a527c6aa40db80ca0dfc1c0837b01b62d9a0dfc2751ade0b841718dbb293e3772088c11100ca06fa088c111037e067c11281e903da076c1bf873706f6001c07783e1286e0cbc4528e41013a31020dfc28d006d044639481db0aea475c0df8dbd02210a3639d8729051a02c4330428d85c21cec39480b10cca0f840cf822507ce00e2109c4cb21da439c38090ea8307060c19d420985aa0052101c58902a2017c30b41d3816a03ba0e4c11f030b4bb4a1c40e58412219ca0380e524d901ee10481c9039a49b403d818501c905be1408065001e12ec1b581d302de1d543ac80eb1aee0f6cab8416f801e0dac101861309421c5c2c587310dce12ec0758d7707c20c640b7417f891240a484985eb129e43da024c5a10d31003e0bf804904261c3c0074213844a067c386870f00be21743648212801f017c309800f259d077613b85f482ff085c388870f009208940cf870d03ba12ec45b828101d635dc22593e125ce0fbc25c841f0805054e0ad849c80931c3438780490c26003c0bf854100ca4fcc25d82811aee0c14452815282ff12ec02f885d05022602024c0490e1e14ec38684bb00be011410b83e10c26017c07588910c5e09ec42e828d10a21b240bf42178c264fcc3878065137e0b141974049856612ec16486d3042e1c44140841f05921b4c38784bb058a09dc075898118f24a241ea8048842f107c388870f042e1c342a08065096a184c16288a505ae390438f42d78d0207a449b42c980be16d404085df28760d0a10bc217071d0ace25d82c907aa52d2136c26d1fb10ac62f4920123f104be18e83090e3e13bc624812e855f4e744534167979e09441278ee0824b0b5c09283470566059c51f8065035d059e16b8167068e049618182af068a0ac409288432af60b945da42af868a0ac40928bb5061e26a441c82ae861f2ed402f82e52af50c0e5da82d70562049430a86a102830544158814102490b5e16b897700be55ec55b82e5855655e216bcab7055e0ace15881250c2a0d1441c82b1024a0d1496082b111b20492157c2af2af5059e0b3929d056204941a282d705ca0eac15942e582ce055c0c742d782a2019400382d7068a0a0416d80ea85af0b5c0b3c2b1024a0d141728829258214dc30988dd283e0c8c0d782130702059c0cf42e5856212f409242d780ca063a159c4ed06c10ac61588aab156d0ac61a68a0682f305e4968832e8547058436385d4847f16dc42792ce83d7146c2a74145894606a408f413d8d3e4aa2095c0c502a1) (ReplayFast.packedGroup 6 0x20342f484111f7e474c7c340fb85c2003c2ce82df01963eec787802b075a1fdc3b682070c8615fca6240cb80ba0b7c1708f0f001e180c1f28fc709760f8c7e086bd0c861bcc33180d113e9031e1cc873c80bb01743018a7480bb0b7c1708f0f1cfe01747dd80c705c2003c16f82d51f36167406680cb1f7e01c433340cb819a19cc01183b11f8a09642ce83f50bfe022408e89d91f860434333405d85c2003c16f82d51f3639fc07f8f0f0046033407d8fbf00ba3f14301871b0e023c3c73f80cd139a032c075405d811217fca3683b323a601746e789d90912104427c8fc311a204041738465234a3ef207dc59d01f503fe17082df0662031c7dd8e7f1e1e008c00782d5019a09942ce871d1f7e03ee589864b0c8a3f041f08fc681970f841ea8fc718a23ef2063c2df05c23c3c73f8023001e0b547cd86731a0234141d383b1018e1a1455a40c78fea1ffc078878d0586004407d800501fe4e0c06380cb26b5060e34c92f5115105be7458ec11e1213fc7764161a9fa172a0acc0230127046c3cc87970f0e1de402a800b0125050e1ea947722dd050607b8673140104e607b8673115904de07c8a3b23d504c607c84c908ce5024417412f80be077208ec6e1030504362d081f081cf050c073404180820c1a083c18d174103b61cd81fa802712c400940e187061a9a069c59910dd03268e7861c812f1134315842f03b24e8203ac4a70b3e54f40b4404f8c2a0544027804500ea05bc9884075809e1854022815100ca4fcc25d8613050203ac22983d50d9e23fa027c0750c2a05449f98cd306d60544032804f27e612ec30a861306b617d4215814104f636dc5e78231056901d60a893f30c2a09ac03a82250b6e4b3c0cf834280eb04e4669406f86e214ac34b405780ae1d443a48c3c80af2f8c3a28be6809b4f442e093e8803b00a457681a500220472007c04d003a401c02b9005001e083a02bc01d200e003c7ed80ed02623a3402b8247049e3e0c7dc823f050e01bc78f8275038a0b547cc80150bd20ccc083825e80df03b40988e8d00ae093c7dc82471f0608fc14392cf0d9616dc070800f1fb60074803859f1a4e03341d686670af61ffc0388f990f1a3fa413992b90522025c7e5815d13ba066c0cc81ab0dde1544800405782623a340078fdb003a401c2cf80571e3e03341004057803a401c0988e8d001e3f6c070859f075a1ffc3c0827d1f961fe443a82751f32181437d85e900de3fcc06987f501e247041cb80ed1a52349459e83db0c9218fc7f0948f006651dc7dc805700ea056416a80c92546005433b8bd2820b12248fe8083978214142c78083090a251c08640e1801e3f6c013804c812b192c0dd406f82623a3400e9007001e3f6c32581c0803b003c076804501c23a340768fb9049e02541408f1f019a09dc13f8f991f9601bc1c2801d1f064b3c3858b24812b03847468fb9049e003c7ed900505023c7c066859b0401003e04a800f026202fe1f094b502a1025605f8309012a003c1f08ff302623a34076900701aa192c4c8820923a20b7c16a80eb275609d47cc833d292102fe00781311d1a3ee40b0809507c23fcc06a805b0ef61f2405f80eb0502401c32582b904fa0e147e540bf801e0f847f981311d1a03547dc816102ea257c04ac00f02623a3404a824f1f71025600783d71fc20f847f981311d1a03b469380951e3e09d41408f99200e091c06a864b1f06110411f8fe92642041204ac00f07c204c40468095017e401a04ac00f07c23fcc098808d01d6192c00783e11fe604c474680cf01da2722007c00f009b0384746400fa00a094c0078f1f0502401c2cb8645009a03547f983d51fc2524c43288690ed621d413a8c0b1f323fec2f4956b0c0e4004383827d1f950136802800f1e3e0a04803864504a603b44c89005001e3c7c14090070c8a165c12980ed009a3fcc1ea84531fc2169ca498a4510ca1daca2284e516b10136802800f1e3e014421983f108660a8c7dc8281200e1914129805101da09d40268f9905a63e0a007d00504a6023401180cd025e401c0078fe900e202543c28779026e0f5402b80331fc1003e802812f200e0334011808d04a603b455385f3026e0f547f08585098e4c4413b827f02a20b6c3679259001e1a2c10e8425239104de02880be825f31447f08645019a023402880ed07aa03ac4e440ed81c23a340589007026e3c7c07690050cc631447f080db025d03b60589007026e3c7c0708e8d019a03b47ed859f0372080643f800b0ccd06e607680e11d1a3f6c123824f1f063ee42db82df1f9604dc78f80b1200e167c0708e8d019a008c31d822f0916199c3fa87ff0ff2160c00880f10f1a1f2c43a80970c160d2c1a682c3056e005414382f5047903b61eb80ed07c23fca076c0e11d1a3f8401981371e3e033401180b1200e18ec21986410372400407681c500ae1dec40f878710ea111464f852f0c15071612791d083733f840708e8d026e3c7c066805f2ad63fec26984c9138504de0708e8d0c7606e47f481c504020f847f980d504263f842208136842707141eb8200838b02c480380e11d1a401410780b1200e40142cb80e11d1a094c331863b04ea0f547cc8fe12926309443441b98162401c0708e8d00be18ec03f81c5200a198c129859704ea028c13e8f991f9617a410983b307aa11247f084092926))))) (q (q (q (ReplayFast.packedGroup 6 0x21d4306860b0bc2178c2f2801b1f1e033c9028c9f0c86191c002806900d601b40d181ab1f2a13f42068f9307ae0a6c475853b1855006e98882df05aa0b8404491d329821c74207804d0c6e04249f4819303de19a400d40958046025c021804105c2003c02e87030b3a0b7c16a8f9d027a3e8c067938f1f0a03ac38e89cd26f6025209ec7030b3a0f549888f9f07c212241cc80331f5204642d384112536474c7c2409780820b84007805d0e06167416a85830b0219cc786860d10e221e443b876b0efe1ff443e809708022ad47ce86bd1f520f941eb8e7d1f3e008c01983c309ce03f60668054812f0b8400782d50ce6122407e93111f39010e02082e1001e0174381859d05aa010c04b85830ce618347868f9d10f200ac3fe91b4812f0b840208043001e0174381859d012e1a6444588870ffa21d430685e71e2a2ad47e7409785c2010c0078097094a3f3a04bc2e10082010c007805d0e06167416a839b0bce183443888790f1603f47888f9d00e2088c04b91ff1d02168c01a813d1f9a031c7bd40fd85c203f20a6cf9d02f63e22021c2e1001e017438180430ce605342f3800f0b3a4c442448699110e21d4306414d85c2003c02e80430ce61c0c2ce931109121a6444388750c1619143258fe507c23f8a07fccf11205010e02082e1001e0174381859d05aa3c347d085e70c1a21e443b88730f1621f43b680431f52191406985812989025e0118ba8808701c41f28e7d240a0f847d1404185c2003c02e870305aa025c02180412ad64c4413a848901fe05347d08fa50bce19c40804041812e0b84007805d0e06167416a827503163e847ce8f8517a221c443c91c10ffa22642e382871eea010444d8e7c83171c0c2ce867302f63e347c48bd111f621da0bdc7030b3a17a4302887101974704078867317a5010e16f86030e36025c170800f00ba1c0c2ce82d501964c44244827501fe05347c28fa11f4e17a4021817b020230f433195850cd6176450b417b87c21af47d4414d8e0619cc48181010bce3e3207fc6450c9603fc4818fa307c23ea207fcf8f07c23e52065c6030e36003c38182751682032c06dc2a105560ab45c68be70c6a2732065c00f0e06180c38d8b41187a017c4e680cb1f3a3e147d0829f0bdd032e00787030c1621dc43e859d0ce61a64244818a812f0b84007805d0e06180c16f807f01964c4413a818d012e1c6c07f80db0c9630f402f80a3102e4c8c02f923d02c5036e0da8fd0812f032c0c680db0a0a02dc16f82e1001e0174381860300fe14146e78bc10b1e51ec91685f70a1602840d68427029a152404b836c829b292c92d83a2816f48b403f80a30a9602dc10c80ee81b70b5416f827500fe142c19f818d01b6032c98882e1001e0174381814d0bd2240c199860302f63fac3258bcb14962f1a0bdc00f0b3a05ec5b5864b03730cdc3e8414da622003c38186031f123e3c7c884991842053452588290e2a3e5432f875b0ba10636170800f01b619cc11182df04ea032c98883f500ba1c0c2ce8309031614740c689030d323e2467a8883072e03c441280831f222dac6718ccf287e13e49aa922d243e20fc20e85e10fb23e2c42c85af05e50636170800f094a0b8416f805d0196062c988822d0209062e988800f0c061c6c0c580ff8e06308206dc2e105aa032c007805d0e06036a07ec4a5001d036e13a8f8526223e74007859d0c0a21e43fe84a526223e74007859d0751032e244805d05c2003c13a80db01fa240c0658cf51f2a18ec32585fb01fe3e3a07ec2e105aa003c02e848904ea036c3818f851f5217a40c695c3020221e443b8671104221f47d284010d6e06e47d186e91f3a0f94ab58e7d1f4e035407e41b980fe0b841f088931b4248b42248ca8831b33e431d864b0bf63e8c07fd21f07c2224a06dc2d504ea1224170800f00ba1c0c32280cb1f0a17a4ae1887710fa2352065c4890e0616743a6405d85c2003c2ce82df05aa3e6c0658e7f01b63efc02e8fc701fe3eec1d9848904a6191435e8565287104062ce88330d3103fe73f82530c8a158a02ec05d05be0b8406d8fbf019639fc00782d51f3619cc2ce82751f0e17a407f8fbb0b620ec47e2810d1f8204041ed8fbc821b192c14b41019a0601fc2858d4b033600cc7dd800f0ce6088c3428c870fea1dac41280c728e611747bc85df1f8615f432e84490a0a0bec41840ff84ea3e1c2f4859d07660f841eb84891f823ef432580d50c1221c443c8825104211742228fc30ad255ac7e240db85c20b7c0658e7f00ba003c16a8f9b0ce616742f382751f0e036c07f8fbb07c23f04325860910e220046df841307ae3ef207fc2df05c2032c2d8800f05aa3e6c339805d1cfe036c13a8f8700ee179c2ae82970fea18ec8e08261050e0a2411f8f7881b73f1c07f80db1f7503fe7e3864504a603fc1ea93111f7a122435e85a705f103fe7e3864504a6180c57c40cb85be0b840658fbf1a06017425d813305aa001c14c80630042028c03d80e72ad63eec342890101f718ec0d740cb85be0b84681805d097604cc16a8007064e018c01080a300f6039c2828dcf02c5017616f82e11e1e032c7dd802b00ba003c16a8f9b0ce603ec1f38fc70d0a367207dc2e1001e167416f80cb1f763c3c01583ad0fea1dac02e869f05aa3e6c33982231f8203ec7e3850107be3de47de80c70986) (ReplayFast.packedGroup 6 0x24002827705020ca4195800700760b84021815100be06444248c7901be04bc16d89e32b12115402e94830a52213c0538fc4801f0024002803b0be62374367832d154d0016004832b000e0c8c01d800505c20b7c16a9003004e012400790030b323a2c7e48fab0d6e094c0118fe700ce0ccc0254023a0063a2c129800f0b321adc01f802280cf400c74582530b3219cc3c9804b9f2e09d4011cf1d0046033404b804b07aa3f7a025c03305d901262d385a91fbe46947c0403f9f923eac13a8f970666003c064814f012a2c8c3828ffe804f0b84007800505aa3eac33980090656001c74586b7007e3f6200bc59900d900261708049000a019c74580171fb2009c01d900300123fc4007859905be3f2416a866304a6379406a86db049a3f7c7c091a51c26264418f80b526a62cbc1579504802f001417080670012005c0248e8b0076400c16f8fc905aa3eac007866304a63794025809504ea0ccc7cb404b85c2001416f8fc9001e3ffc38d870516c10026170800f000a0b540338fab0ce60124745803b2006012c1ea931104a63f7c24486bd0011012e00b82e1009200140338e8b0076400c16f8fc905aa3eac0078fd9004e09d47cb82530666026c7f380c90095026e7cb800f0bda032c3fa818113bd005e170800f000a00ec033900300923a2c68f8f1d04a6033404b80170d7a264a04bc66301d637944c84095a62212242cc956b1ff22dac35e893480db1c14255818280cf054402f80450502064409782df009231e422982e1109200ec02e819107aa114c6bb884900be019c11a806ba4a61c8c26c808480cf06442298065017a0ad202ec05f042e55ac553820303d5012e35e8b2080930124025828107c601360c881508097012401d800505c2003c80180070532019435e817f1695012601d800505c2003c16f82d500923eac7e490031fb206f433986bd030250e493c8883005603c478e91b704ea3e5a024c067007700ec0588421017e010e058804480770b84007800505aa3eac16f8fc900763f7c1eb83df07b63f647458ff10b42060464387f501e2010c17382bf09fa3e5c00882750a263c72021c3db1fe20f7c74583d71fb246943d78f80807700ec2ec82df000a0b847e482d51f56003c0218ff9118a123c22e84c9129e20ac4f589c51f021fec17383330a024a347cb8e8b04d2321c2ca8fd904160f843324043876a0b7c01d88430bba017c00282e11f920b547d5800f00863f6402385a10302012434f850107ce05e47c083a90b421fd43fd876b10fa4834a1c84c709c6012c20a832713b5012600282e11fb2060401d804705be210c00782d51f5619cc7e48e8b07d6321c22887fb10fa01243828fff0a92154c0ca923d0691010e02f83e507c23a2c7f8956b1ffe33b4382856901aa27ca01dc2e1001e001416a8fab0ce60b7c7e4803b0d6e0cac0ae80071d1600fc7ec83e107ae3f7c01980431ff255ac7f88fff1a5a1c142b48c388087123c22e84c9104e20944018883078615e4a1c403f8302550a01dc2e1000a0b5400782df259e32a42ef8f810b4616d47ef80431d160f941f38fd91fe216840c083a91f56253c7fc803b001e19cc7e487f50ff61dac43e8dc1007e0f02021c00505c24b3c7c085df0b6a3f7c01d85a3001e0b547d5867300863f640c08c87004e550c3fa87ff0ed61e041e184e7048e51da021c3e1000a0b847f88f8105be3f2416a8fab001e4c44244894f1ff255ac7ff871b0e0a15a461c93f10ae61b7cade81d503ae02cc092403f8d3210447f38705080e14147ff400585c2003c02e8703012e001401f84a50083167434c92f5156900fe17082d500823c34002800f00ba00fc78584a5120500fe17082d500823c3400283a7012e010c007805d0e060b7ca60803f093612ac2828f18807f13e4007859d0c061a644418887104a21d46678f170a0a3c6438d887b01b62d02002c09700860104170800f00ba1c0c16a80051e223c3407f8f0b007e0f541f191d326223c4c731841107c2122401981191e3500fe00282e100823c44007805d05aa3c3407f804d1e15001602182e1001e017416f82d5000a1a7c035803f1fae1404207814c807f0b8416f860300ba003c3818041000a01ac01f82d51f3a025c02180d31106470441294471f1217fc04489d929823f4c8fe846280d70f941f1809700860b84007805d0e06167498884890d32221c43a801b0c1618147c786431f29001604b82e1001e0174381859d000a3a0403583d526223a0c1f084891d121a6435e85a70c8a0582035c2e1001e017416a8e7d01fe39ec026c01b0085001604b804305c2003c02e87030b3a0b5404a8005009a3f44067814d00d61a6434984ed09d201b48e98823059501b606780230f021e3402a800b240901ae44388750c96182a01fc1cd0e36067401f84c515bd0136116804300ba0b8400782df05aa053404d91d3298232847e6840f18a23f5c2db86ef033611249674005812e0104170800f00ba1c0c2ce860305be03fc00283d526220f842448699110620940268f8b08ba3e44ab581cd0e3613747c9404d85c2003c2ce809700ba1c0c98884890d32220c412804305be0b5404494c10e3a103c27c8ccf009a11c42398811257101367ee8c511fed006e2ff801a800b0b84007805d01fe025c02187030b3a4c4424486991106222c44380f10f16)) (q (ReplayFast.packedGroup 6 0x55ac16a80150112167400280250182036485e86bd02b6094c94940d985aa005409b8004818304dc868404185aa00540448703000a030485a84b101b2010479840d9a16a00543818275046e4182060c2d5002a0224000800501823ad406c8eb5002a1c0c13a82371d35036625887030082399a060c2d5002a1af416a801501121c0c2ce82530c8a174c435886910fa21d434985832b850226028809b08660b5400a80010012001416f90a71b0e42947598d830b3a022484c80c1096200942ce83af0ff620dc43e86fd0d7a056c18594db09ee16043368b11113a03644254089804a55ac04490a08183001400082d505be3acc01280150012429c2ce90a50962060c1d785810fee1db4648405185aa00540008009000a0b7c38d8051214a3acc08b80da80a30b5400280090002005402882df00121c6c16a80150002001406090d91d7a1c0c06dc6bd02b630fc1958a5681830b5400a859905be002438d8001000a0b8425787050352308456a81cd196e232452b82750d7a056c2008ec11d36221c3228c2480a3435c86e8ebf095e056c0a287990f3a21d4028409b85aa00540008009000a0b7c060871b01ca026c073931102021c0c06d90d7219603ee0d4856915aa4fc461c40db85aa005400280010182036c75e90c90d7a056c2ea40db85aa005416f80050012000406080e502021c0c07d80db1d71040638d8015214a427c08b86430d7a30f4a688c3e81f70b7c004871b0c86198c61e40e7802a42cc85a9099215e12bc3828643187a02f60238c208137167404d90d7017a429204dc4b1005a16741d787fb10fa039c84f81170135039e258802d0b3a0ebc3fd887d0e0602f404d90c881cb43748538ec121b2036e38284af0d7a056c20092ed0289030616a80150002002400280c101b642dc86e8ec101bf55ac2cc80250112434a06dc2d5002a16740608001000a0b7c06d9099214a3accab586bd004a054c04840db85aa005400284a905be000406080d30b3a1c0c06d8ebf1d6a190c35e956b08020fc475d83a51106221407c8ca3104a1db473384670b9609d426385a9122a3a3a06dc2d5002a0b7c00280010182034c09b83f3000a056c16a80152ad6434435e85d481a742bc84f8eb92ad604dc86340cba45a01fc16780a281830e9c05fc00107e5026e321809a817b1c0c97b84b118d61fec42381a9127e13bc299403b81e200ec8818d4d1dc102e6254815b004a0502059c071095200cc5d3407380e6345a058c15b039102ae0788d16814f179c038924f271a2bb2021c59909520e2402140a5866601dc07a409b87760f3a01dc4b1007502660d28f651ede04dc7b84097812e06a40d28f6c812f3d340d39142812b3b7c75987010ce60402048d0a1287a3b72044c6bd02a501f685381a51e6501ee8a091890e06461a037c32706424d440e191a5052501b6339930e80d7104c77b406781720cba02ec59f01310146445804a809b0e7c43181c280971c0c2ce8930809344b435e912e8003000425d83e307ca0024095400180120b7c16a82e10002012425d8255000e0a6402581b700f5012e25d8255000e081402580e700c623b2025c007097601fc4ec85050b1e48b46e7804b008e0e8a025c50528f64eec0e5807d0a9101260008049001229d2024c2df05aa001ca6091d301121c74a37816502da14c406086c311d101060208583032d00fe0d2802901ee19cc199924b024500f609c91548077168407b867319cd000625d800905be0b8414c803d0d0a000402282848003002401d800702da00fc11684bb006a00f424482e1033a47f428183e7037a079416f868502ca055c00282d504ea04cc1d08021033203cc254801520fa45a48ab915122d60ccc2d3864524d61f043dd879d10121db408d85cb0002137c1e1403d807e08b4003816d02ca0a64379803b0976002416f82e1009209d41d0804b00f612ec099808d006a001c0b681650866014428e8807036e02941f38451008e112401e942325fe500c3a081f301561e444ed404b87460e7c9908d67247d012601f8299007612ec00482df05c206bc25d822d050a10d4003804904ca18b440e83e701ca1144023883906e2042c354911e809312ec02540438d7a072201fc00702ae0a6425d8009000a0b7c16a82e100860a140248045007d012e02381c2808b01140034049800e1a14022c16304ca099c0728124808700142538275000e05b40b28299007612ec02183a3073e0e04990923f1ace0e82021c2750076001c0ab82990976002400283e7008e06f40e192c90c5a03cc3f5403f805a00fc52f80fb295500fe8998cbd213900ee34f82e100121bcc4a1800700c605b40b2806505320b7c16a803507d200ec14287190046058c0d7826703c21564132826926f61644023811500de3874092855510762eba01dc2e100121bcc01a83e90d3e250c003806302da0a6416f82d504ea024401d92410cbd00ee03283a3121a56142c880470bb2070c50b91fd0d0a052403d92c511ce1522011c16323b606ba007cee51daa13fc7594009801e0b7c17082810076054402f84bb109231e4097804500120f5416d805d1ce2008c11a403b85020132007c00f0085009e0a589de801f014416f828102a206446bb82db07aa04bc0078151025e017c032800502b6187a011cd77001f0ca4035400987c20132002c00f05be) (q (ReplayFast.packedGroup 6 0x10628280b6802b000c381800d0002001427f801504ea3a8400fc33300e5005600187030b3a003433980110002002400282df05c24c44ab5827509121c6c48186991106222c446888700e603c43ce87e910ea339408f835323aa0b9c0ab83831d4a0cbc00a8e87013e146200aca9704aa0aac02f8abe80070044002800d01ee000400482df05c2007c00a8041262255ac13a84891e063abc0d4870706a21f843f391c10f3a03d4001812280833bbc016859f008206640d48f0304ea3abc2f48c6b195e1fd43fc86f7238221d4a528ef70a0a032c5d540419dde167c07b84a70e71007e73b81a5008255ac777805d003e3aba020c71b1e0607341ac401f8b3e049c0718f0300e20c5c77b4015801a0004020401180020b541d2800d000a0b8400880152622122425f801f009616744818699110a221c3b6887500a201ac13a8eab0c8a1af4ae1857f0b9501ae00880011ce619148fb4051805206940fe404b80220054988848900020b541d28005001a03dc783804b1cee00a40d281230f3221d4322860a8097165c002800d01ee000413a8eaf0c8a0ccc2f481b90585007e00880152622122400082d5074a001400680f70dee1c0c7838efd0b2e007c16187d50fa21f3c3ce882d10ea1db422e8ccf287e3bcc27c83d51df2190c0258199034a153c73b8bb301963bda025c4c726221224002800d01ee0004091811f0052139c73b85cb04ea16a448a8e98803f1c0c9888489000a003407b800106660d2c75782751cee00a409187950f32209443a845d199e3bcc27c83d529823be45d98ef6802b000416a83a5000a003407b800905c206f474280150e063bbc01683af0e721fd41a58d1c802b00041708e8505aa0e94002800d01ee00547778efd005a0ebc3fa87f901e2209443a82c3199e0ccc27c8eaf17a2530477b401580020b8474282d5074a003400a80048023000416a83a5001a001417080111d0a012c381801e8097001400680f700023bbc016859f075e1ce43fa81a501e239dc161804184ea02ea00fc59d002b240c34c888b0ffa47947748ea1194609d4736401187ae0f8400a870300210056988848900020b541d28005001a03dc77e8ef91de611744a784c9105e209c74c87d7100616dc16082c305ce0ccc1208eaf005e006c03583be80234c44244800105aa0e9400680050b3a03fc34c8883110e209443a80111946117473782751d4500460008ea723aa006c77a400d8002002400282df05aa0054008800d00823acc108804b26220f5c1f084891d6e0144ab58ebb074a007a028ceb904223acc38d80fb1d79012e00a82f11d6901060028025001a004416a80150002002416f80410096014498883e1091201f4381809b2176034c01990c902b606a40a2851f0f321e5c3f1877906a602f61548054813700543819311091216740ad80d50c96022443c888b0776570a044c0250f3a1dfc26a407d804a426c84f815b0066035432580550efa1dec3cd887523be03e4850956b022e182a03ac1cd15a9014603a804100960b548558033002a003416f90990e060044004800500fa09d482f8089095201440af824705520ab480a85b7259e22fc1948c04811300cc38180250952056c02a80518eee1df43d8887d00a2100480a86b7259d01f638180250b3a3cbc0d28ca3019a0a7405390b10206417c8568317216501d616a8015001a010416f90990e060044004805f108601d479780cd139901d602082d5000a005416f9099001a017c31d8047002200244218703009642ac13a905f0bd2570c43887b100a2405403a86550afa12a40ad832114d901d685780d51399014601985af048e53ea025c041000a056c16a8015000a00441eb84a9001a0b7c84c87030b6a000400483db215e012c26380510bbe210c0238a6d25a21492028c2d5002a003416f90990e060044004832b0bba05743258a8280970f6c02588b50d6e100440d84f48097210c05e4041800a009416a8015001a1674008800100120b7c1d384b1075e1fec41b804b008201442da815b061613d427981990d6e159c2ef8843008e0dc42a990a280a3360c6c384b1004a16741d787fb106e1fd43b583a7213600cc1df94430c4216042d683b1004e1bf437c886102b60c2c279885307d601d40fb93168083001401280408097001401280410096131c16a8015000a12c4012800d0b3a0ebc3ff87810f3e0b7c0ad807511fa057c02880cd1e59014616f82d504ea2454123901280970b5400a8005004a00342ce82df0082426c0258f2d04ea41742f4830c80970014006815b019a01d2020c2d5002a0014258800d0b3a0ebc3fc88750ff621f4025400d800a000400482d51d820b7c8538011002a12a40ad800d216e01041f090d9219a1c140d481450ad21e644228532801b0b5400a85a10019010625483d72ad642fc86981e302610036002800100120b54760815b002a12a416f8c8725920c2c3fa87ff001a066403e91c10f02057c0b48275018a418c051829f00fe2264861401185aa00540008009000a0b7c04d843300a2010486e8ec10b32037c85b84b111521fd43ff87fb23821e7c43e88370d7a056c18591df29b64bdc27b807d015e00442c1827504c6418a020c08900a2026c16a80150002001402093112ad60f5424480c11d760e9475b801f81f247ac264801e8183010404d83d500a2) (ReplayFast.packedGroup 6 0x1bc0788ce523be00943cb8779019a0b9c02d8055045200bcad6903080230014001800d00120b7c0088013287a451a009c0112622122400780050006009400680f70002002416f82d50b3a056c8ef943d242a05043ca87970f3a0b9c380807b104a1de4445956b2872005422e804907aa46942b79037019e29da008c00f000a000c006800905be00442ce83e107ae4c44244802501ee056c8ef805902821e540678701104a449c009913680230f8489d815b019e0162007c003001a002400282df001e0044a1e914707c244ec0ad80d500b1004616f8009001e448c001800d139e0012007c003000a056c008804b07c2003c0cc859d001a0014001802501ee0b7c170806f00ea0f6c0788ce505ce0f8401280f7044601ac034805c80eb03dc35b8685030a0482034c02500d21df4342926680df1e54342812080d732f47a04069818a017c9678a7900a901760518cc100d201fcad680ed14f21da2025c011001e06640028003004a003407b822305be012c7a2805300ba4c441eb80590912449c0628121073200cc051879500d21da202ec00d000a0b7c65e911a80a7000c0ad80048097192c00180d5000a000c0ad82df000a003407b8003001e066400880090096014c2ce802500020b8402c86850282048437b87950f3a03c44458ce528720b9c35b88b5008e05e42a94059804a03dc98883d70912048404487970faa1de4672805505ce00bcad68a7880a700947a4827520e203542f4810d223e0f5c895815b23be00cc409404b8b3a009428e84af0e021c6c0a08b41187a014c02f89cc802300440028003004a003407b800105be0fc401d913902b6477c06a92150f2e0b9c3bc91a5010e016a01dc003001a50f4002401180224c44244859d001a0014001802505be00ec380804382b6050201dc3d526221224a1e9141007603dc89691df0037535422e4015812244fa008c00d000a000c4e782df000a0034001943d2241003e2ce800d000a000c012800f095207f2007c001001e17a400a801107e2167438083f3001a19cc0028003004a03dc11182df26221224987812305ce1e543ce888b2872469400d8859073a35340c3803baad644fa00dc02501ee048c3ce888b0ce64c3c0ad8d4d206e00c4115805880230b7c00785e90b3a003433980050006009407b822300224c441eb848903fa048c38087950f321e7443a888b28721adc00d88590b46177c31d91f880370e641ce912b2ad644a2009d56b08ba44d2008c015001e0964008859d000600340008009000a0b7c170911b01aa004c00d85b50bbe1a1402f804702b601bc4b3401ba23603543259119092240c4967805f1086011c3474015801e09642f480110b3a003433980050006009407b822305be0b8400a83e107b61a1488c8013261e048c1cc82e70f2a216406385a32062177c32a857c802b16740028003004a003407b82df002a4c441ea848903fa048c38087950f3a222ca1c88251a9a061c024956b08ba44fa00ac011001a001400082df05c2010c89040138d6e1a1405840118b3a00141858002801f0014001800f0b3a00140018025001a03dc16f801103fa048c38087950f3a209444580131a9a005413a907120e655ac1eb906f08ba41b200acf491e9655ac1eb8f4708ba3d0a009c2df1e8209d4835401189520012007c59d0615000e00680010012001416f80031e123b8c339800f00223ab41998d170faa03c441687fd1106479477693112ad6122477d845d29b63bc41eb8f0480230b7c004800100063b8c00282d505c200540b79311002612240088f04802b069413a8e748027003c00680090002000c784867305be3b8c002956b04ea3bec73a8c3125da536a008c00f05be002400080031dc6001400680f705aa0b8413a8e7500520694091816f0f2a55ac1eb88251df61174778400f85be002400080031dc63c2400282e10e363c040d48705001e09d403a400f85be00240008ee31e120034002801f1d59000e0068001000a0b7c16a82e100063b942ce800f262212240088edf0e02004c13a8e9f0bd2025432586451db60f8477040139cd639c401481fc8023003c988848900020b7c0018ee50b3a0034002851d2ad63b74008825904ea39ac01480131dc20f8476d801b0a4e192c5898ed88027167433994db0c8a220c44380f1104a21d468b8ccf23f60472008c00305be0004007956b1dba4c44244800d1dca19cc0028e9f00223b8426694db05ce220c41280e908ba16a476b91a51d25004600182df0002003cab58edd26221224772859d001a0b541eb8ed708ba253c26488251d2627ac44185b705ce50e494686b7259e231411c400f80020b7c0018ee50b3a00343398ca70446001416a82e11daa003c5778397005a12c48f28cbd0762009c0cc86b70fea1ffc3fd81571dbe1bdc0788801104a1e7c43e8ce500760b9c19784e7287e3b7400980111d3e17a442c85a30bbe011c0c4401180020b7c0068ee50ce6001476a802d07623b7c13a83171cd6090c76c4003801a0004004800505be0b8400880030ce616743818027002a012c73681a500a20a542578ea11dd60c5c0538ee680971c0cab5871b1ce201d200ac005000600343398703004e00440008015033206a413a804b262255ac24489031d51012e0258eea804f00b42588026809709d41168ea1120604e42448ee70106)))) (q (q (ReplayFast.packedGroup 6 0x53843cb82e700261de48d28f572082005c018915d019e0152008c019001e002c0008705002a00440018005001a03dc00483d702b6007c13a80531eb50066001803300760054008800b000a009400680f7001200641f0815b0952477ca70879700261de407e8f568033000c019800502b6002c00780050006009400680f702361e543cb80f10ef2345c02a8333002a000c00480cd01aa421413a8f6080030054008800b001e00140018025001a03dc004801926220f5c244801b00da048c03982e70f321e5c3ce83330fc61de4445835308020e0c35b832f02ae0004013907e80030064007801b262212240028003004a003407b81230f321f8c1a98383001601b4173879d1116100435b832f00e60cc400082df04ea4e540924027806602f4a3b401b80324c44244801107ae0054005800f0006001400680f700120b7c0d2802704ea025c7ad956b23be006c7b34027800a003c0d48009001a000c0058011002a00641eb801fa622122401280f702b6477ca7087950666209483f908b08ba55ac84440198032002401d8015005e08b4008800b001e003400282df05aa0b840cc826d004e09d4009907b013a345c09c87d122aa1f8c2fd840b01920d3c99080e08033002401d8015005e0044005800f000a000c012800d01ee088c00082df003e09d47ab80cd003203ac22583db23a6453c8aa80ed0165006601e815d00324b3c1778970807b265428c82ef06524b3a017c03b002a0044005800f00060034004800505be0b8402f8027003e09d47ab80cd008e210c25489e0803f007c83d4027833209b413a80a320f601fc01e4015800a0034001800b0b3a003c38180b880230014001800b001a50f4007800b002a1c0c0068673000a009c017800f00160054008800d000a00fc68b87d110ea1f8c3de87030b3a09d41a790790bd2181c152825e807f00bc008800f001a0ccc13a9078805f003c00580150e061674006800500060094988848900850056008800b001e0014001800d001209d400a8333287a423200ac01526221224006800b000a000c0128acc802b002c0068005002a00bc68b87d50ffa4792017c00d001619cc0078005004e0d2c27f4015801200340058003005e0012009c00f001a0024199827520f500460048013000a0034001800f001600440de8015005f50f48b34017800a003c0d2800b0006009400680f70446002401f806d024641ec173879b194246948aa9041073601c4018876e802b00540d280f709621ce200ac673004a03dc7b78f570962005c39c83af004e06843fa86ff26b202aa009c009002206f4006800b0ce6003c00180050e06004c013943d1ea9004e38184a900a10046002800d001600442ce93110912000c012800f0e06010a008c00b000a000c006943d002255ac0078003000a003407b80091ede02640094011a6221224005800f000a000c012800d01ee002416f809700221c140fe85991ede004e0ad8052802350f48c3400b800a000c0ad80150076003c012800d01ee0004170801300224c441eb83e1091204843ca87990f2e47043c38779000a000c0ad800f004a00340008041005e09d40248055001600cc8b692051eb9012606a81c68083056c01283330bd2097c07a800b00b6057a017d08700924202008c15b004a03dc111822d009609d483e833300221e540a2811b024245940cc91fd0082455c1cd80a500ee1f043df87730fa600bc01882bd20860b9cad640418912041402040118bd20ccc8e080f10102097c15e80112085012e0128f59050606940494013807600540099169000a000c0ad800f004a003407b825300963d640d28a131255012e00a803b002645a4322800304a6012c002815b001e0034000800905be0b54170827520fa0ccc02e84512846011c02c832d064e242a02eca1b163e49b419e405988a220e4a11958d008e0cb419f866f164213a43a7404b802a02fc009c0050006056c0078025001a03dc988848902421e643cb87870ef2012c02c80131ee245f40d28c9e8027094c009892b1ec50166002800d01ee000c0129311091204843cb87790eda1e5407891c1001e002416f82d504ea016464880130afe16045e9908680b3423c0aa833301aa03d400580548097001400680f70006056c0129311091204843cb87790f2a470400783d5009609d402c908f22de050c19985e90066097c02dc29f00a901663cb876d0f2a03c402c9081066632442c082c280b31e5c3b685a71921012e1ea8005001a03dc001815b004a4c4424481210f2e1de4007804b034a014e066815880973dc40298f5c802b00ec0028003004a003407b800922d64c440ad848902421e5c3bc804b231600548bf83d522e2014e1299476802b001400680f72622122400180250029012e1eb83e122e245fc024c03301aa015201dc0050006003407b800905c200ec0c0815b12ad00ee2cf8003000a003407b815b094e4b22008c28705ce4a32007c0050006056c16f8009001e452c00891250b3e001400680f705c21a14964401180224c4424482df001e00140018025001a03dc1eb83d5229244f40ad801582421e5c3bc801384a63352008d31109120b7c00780050006009400680f7225e00cc0ad81210f2e1de402a947700220f8406a913c8023094c8a4400f85be0044002800d0006003c4e7802501ee0b84029803b2242) (ReplayFast.packedGroup 6 0x212c42b810f0fb61fc4459801a8047275c0064021801a275c00ec05f0976002405a94f1002a019451f81f517c6007c046800f0026015c1438019002200845da951d00390086004826506ae041c16682c6803f003c02f80130976002405a94f1002a015c032800d050e06441188c791aee10cc0618019002215b442588570fb61fc400d8be3147e00749af872d2ae900762b6884d11121e8c42587db024a2ed436e817d015e317419c81b1246a49cc3d489ed2a8e50e200dc06500be0d341c38309021e2fec40582bb0672567a009c01317cd004600c8015002214bc0094015802a2a3200cc9ef1675004e61e82ab168100464638be0801f003c20f8005001e003400180091bf616dc99b82690e85003e007800d000600240d7862d0bae237c4a4894d04d208e2007c00d0006003c0a89216801f001468d88e10335003659f800f001a017c4e582a917ca000468d400f967e00240088c3f0012272c15682a918762f9410d87650cea0d5491e8c3719022f24569808b0e8e003c21980d12a564822007cad3179230fc49289230c45000e004800f00062cfc61f801313960ab41548c3b17ca18b49b8823304360d5491e84330c0630dc5e480af15a5004e0018b3f0012004602f8c3b055618d45f24003801e004403080130005005e15584eb183900561378ad080274c340084003802201940038015001202d402f8d5d266e09649ae80170322073c21989ef024a004c51c801100ca001c6bb8009016a073c00a800300be139419191a52a52266c613401784e2002200ac011261a00446ae8b4100ca001c00480b529e22a3459d852f00be2cf43a2933726ba096458b81470c962052008c37700121d7431681fe801f003c0088757027d0046007800d06ee0044004401384e6059a008d33704ee06ca007c0090c5a3574006cc3b167e0aac1568be527e6272a004c00f001a017c0048beb138e2cec14f8b86801f002400686750832003c13c84ef0012003433a805f14460a7c4b2400f801a017c4e58b3f053e2e2a006c009001a10645c88beb2a990036006800908322e445f58a5a801b003415382a113110036007800900ca003400884192a9a0a849458b868023003c0048065001a2cec20c92a6801f2fac004400d94a6288c1508a1080174e5c35d4009900a334a001c0010012002c003800f1686002c0048013001a000c88a8fb709520024005803521f20e6481585af0022097400381571e7a069408f879907c61e1c5c2824a802340ac13e827f05b209cc79e8011212a41a42ce86731759000e0068245002a3dfc001827d04fe0b64792905900224064014859d09520c42001c00d048a00547bf800b00120a64003806504ba0f8c0a8824b00260044331864b1e4a04ec0d28002802b002c0048b43000d0026005800d000e019400a8245207e00247bf82e3026a04a4a109059094a0132004c00d00160bdc0088015048a40fc2cf80091e4a00ac1d687ff0f3e1fd48e0800700ca055caa4904d1722018c0b1800b000e055c14388f313da0c6c806811304e6406412e80f7034a046a00ac00d2056002479e800b05ee0044879848100560eb43fa91c11b8a41a43ff878d0f3e1dac01a90f9000e01940ab8b9104e6097403186ab127a058c00e910904ce23c47db4011a226091482b4009801600340038065050201e400a824521e6444c240827520d20a247db90f3005a002400890fc802b0034005800700ca01e47bf903f005a0a0482b859f094e004482294ab0542002413a900c8023129c008400d8016001c0328251049200340008f21001e01e48168f770c8a165c0099021005a129ca559025002301fc0084013800e06fc13a83b705250046032815700c6008407982570332028a006c011001e00341248251001600d4003806502d6508481690230c8a165c2d3902f0da61af42e58b4b10da198c3fe83e32ac24082008c00f001a023412482510016000480f8285000e50840328044801b0034007c2f7001500361248251001600d4000902d204619140068273201100362d38399205e1664110902f05b2404433982b080170034128800a801b003474b824500150036127800b80023902004c59f290a2262002c73700021ca400586d500121cec0ed838106f615d4002808503fe0872002c00b000a4c440f481ed0e52076c1c0837b13a24f841ea855701de0e8a005c005000200240f4872903b61cdc1f283d70d7205dc26c857528761c7a004c00b000200140f4872903b61cdc1c0837b262655aca1d84d702e600240b886b9194a33f438f815b2652475c228825a80170a040094009800a1cec39481db07020dec1f283e30cc2475c10e400580160044002827500120032002cd5b002a0024142800f05ba001200ac37d06f60234175800f01420492002c37d05020012009c00902a10046000819f05120e0400684bb0d722bda006c19f044a07b41bd8022801708b40cf82e3000209f4004827f04e600dc31d82d9001e002c006859f03a1002e0048001198e002c665400f800235540058d58801b347c6e18e5d011e367a005c19f06fe0e041bd824505d22c242168982801312ec4c0400586f60d14096812480072b04154897a8003001400680f70006003c005800100120d2ca568d16801300ec00a800b000a000c012800d01ee002400c8011229e056c25491df242a)) (q (ReplayFast.packedGroup 5 0x2c21c959b0f4d002e0028013000200343f7800906aa346c003922904b2005c0058003147209cc18e90e4802f262c0a3400d800a06bc0c8800d04ea004600186b7000a06bc0058007002600040048851056a4b3c0b3400d800a06bc13e81908017001c000800500120d14008800b035e006c9d5845880170d140088013000200140018009087a572c9428355002e262c21c800d0016566c1a58acb09ce27fa00bc009068a0004106811104ea005a008c433068a001c0098001000a000c35b8009003a180c0a8804f016a10f4a78801b26be00444a282b50032030c30c85c90c9d0076219801d002f0d14003801300020014004828504b2099400d81af2b964a1400b8146803b0d140098001000a000c0048275041a006400e84ef14a60aac51f401d866a000a00dc345001202d421e94f10249004e000800500120e4c0d7821908a6074a007c013001e063a00bc005000655fc156926e801b2f1c15689a8801727341568c3c800b0014000828a800b001400680090c5a000c35b872300162cec312801709c62ce49cb8035234a007430791da802f1c8c19080168017017c00680031332006c154800b003e13bc1908964803f000c00d800b0552017c0068723001218b435b832f003a4e5c0ef401b80be00344cc8723001218b400186b70016006c197801d272e2df200ec035234a019a00dc00b001a000c35b8321031d005e3628008800b017c0a880048017005c005805f001a000c00486b303bd005e00b800b00be00344cc8003001213bc0ef896502a20014307872323b646949cb40178016017c0068003000e00d40ef939702a21c8c002400b80be003400186b70552005c0a880050e46006c00380350015006e02f8151000a1c8c00680030d6e002435d818f272e183c8d291da802f0aa400680030d6e002435986ba801f14bc24a4005800a002431680030d6e198490485d907ce0f8400791db11e600e40f38595043e2874033400f80124824316866107b60f9c2ec8001001e003402f80030d6e1aec3d381df02ea0aa44fd400f8c5a2564214823904d20372006c05f00121d8c0a88dde8007003400185dd001a0ddc0048635001a4c3400b851d00be007c04e808d001e004c00184bb001202d4a78801500ae019400680c3003200742a78553003610cc0108025266e4d7412c93c32b3d008625d93ab013a162c2c786a30dd611c428d8687244e14c417f810905a1005e02f801f013a003c00980030976002405a94f1002a015c032800d0042008c00c8011003610cc9fc80270c6e00940569559002e0aac9f080a8804f0024138801e804b18c441e401b83f20d340328b110ea6) (q (ReplayFast.packedGroup 2 0x1400186b70012004468d8a39028e553427782ad0c6a271a008c01300061adc007c18f00061adc00280132a9a0aac15a400d801610cc003801300020014004932108ae02d4a78892d00220dac00186b71b6e00140098019001e0052005c00100120034005835d0419002e0038009001a48a400980050006) (ReplayFast.packedGroup 1 0xa00040328b91035d0006003801300061adc004800100160d5400740018002001400480d70fde06ba005c00d04b2002c21980130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35832 : (runProg 6 (evenMask 217) (s35832,get4 s35832 0) p35832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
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
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h82 h86 h88 h90 h100 h102 h108 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z7169 u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),Z4916,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,Z5749,Z1912,Z1912⟩,⟨Z2750,Z6556,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7460 u122 122),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5054,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2131,Z5860,Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6738,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4468,Z7670,(R u1 Z426 1)⟩,⟨Z1389,(R Z5218 u84 84),Z1389,Z1389⟩,⟨Z2318,Z6125,Z2318,Z2318⟩,⟨Z3194,Z6879,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),(R Z4769 u84 84),(R Z7839 u122 122),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5463,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6404,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z7066,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3694,Z7333,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4955,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2007,(R (R Z5801 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u63 Z2823 63),Z6595,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3881,Z7582,(R u86 Z287 86)⟩,⟨(R u24 Z1189 24),Z5095,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 Z2148 44),Z5966,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3037 63),Z6783,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4612 u38 38) u102 102),Z7694,(R Z483 u26 26)⟩,⟨(R u90 Z1423 90),(R Z5256 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2351,Z6163,Z2351,Z2351⟩,⟨(R u127 Z3248 127),Z6920,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z683,Z4810,Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5504,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6443,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,Z7099,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7360,(R u65 Z117 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5005,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5817,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2870,Z6664,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4088 u38 38) u102 102),(R Z7604 u122 122),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),Z5145,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6038,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u44 Z3087 44),Z6816,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4684,Z7727,(R u15 Z531 15)⟩,⟨Z1496,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1496,Z1496⟩,⟨Z2386,Z6264,Z2386,Z2386⟩,⟨Z3264,Z6982,Z3264,Z3264⟩⟩,⟨⟨Z716,(R (R Z4869 u38 38) u102 102),Z716,Z716⟩,⟨(R Z1788 u36 36),Z5662,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z6484,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,Z7121,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3773,Z7420,(R u100 Z174 100)⟩,⟨(R Z1046 u22 22),Z5034,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2096,Z5839,Z2096,Z2096⟩,⟨(R Z2907 u88 88),(R Z6712 u122 122),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z392,(R Z4204 u84 84),(R Z7632 u122 122),Z392⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5179,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u44 Z2246 44),Z6080,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3140 63),Z6836,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4736,(R Z7758 u122 122),(R u44 Z585 44)⟩,⟨(R u90 Z1539 90),(R Z5311 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6310,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z7020,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4888,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1856 100),(R (R Z5721 u38 38) u102 102),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2700,Z6524,Z2700,Z2700⟩,⟨Z3598,(R Z7144 u122 122),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7295,(R u1 Z7 1)⟩,⟨(R u79 Z785 79),Z4920,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),(R (R Z5789 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6563,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,Z7477,(R u65 Z239 65)⟩,⟨(R u24 Z1130 24),(R Z5061 u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2136,Z5868,Z2136,Z2136⟩,⟨Z2966,Z6745,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),Z4500,Z7675,(R u65 Z441 65)⟩,⟨Z1394,(R Z5236 u84 84),Z1394,Z1394⟩,⟨Z2328,Z6130,Z2328,Z2328⟩,⟨Z3200,(R Z6883 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z7850 u122 122),(R u79 Z647 79)⟩,⟨Z1651,(R (R Z5478 u38 38) u102 102),Z1651,Z1651⟩,⟨(R u113 Z2530 113),Z6408,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,Z7072,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,Z7339,(R u1 Z40 1)⟩,⟨Z925,Z4962,Z925,Z925⟩,⟨Z2024,(R (R Z5805 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u127 Z2837 127),Z6604,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R Z7587 u122 122),(R u15 Z309 15)⟩,⟨(R u24 Z1199 24),Z5127,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2152 44),Z5990,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3051 127),Z6789,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4620 u38 38) u102 102),Z7699,(R u90 Z488 90)⟩,⟨(R u90 Z1433 90),(R Z5261 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2358,(R Z6167 u122 122),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z6931 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R (R Z4840 u38 38) u102 102),Z690,Z690⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5599 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),Z6450,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7104,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7381,(R u65 Z128 65)⟩,⟨(R u24 Z977 24),Z5010,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z2062 100),Z5823,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u24 Z2874 24),Z6692,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u24 Z359 24),Z4100,Z7614,(R u24 Z359 24)⟩,⟨(R u90 Z1265 90),(R (R Z5158 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2191 44),Z6052,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3106,Z6821,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z545 79),Z4712,(R Z7731 u122 122),(R u79 Z545 79)⟩,⟨Z1504,(R Z5294 u84 84),Z1504,Z1504⟩,⟨(R Z2395 u102 102),Z6283,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3268 63),Z6988,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,(R (R Z4873 u38 38) u102 102),Z720,Z720⟩,⟨(R u100 Z1798 100),(R (R Z5678 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2665,(R Z6490 u122 122),Z2665,Z2665⟩,⟨Z3547,Z7126,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3795,Z7431,Z194⟩,⟨(R u86 Z1053 86),Z5039,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2108,Z5845,Z2108,Z2108⟩,⟨(R Z2911 u88 88),Z6719,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z401,(R Z4224 u84 84),Z7640,Z401⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨(R u44 Z2254 44),Z6096,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3154 127),Z6842,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z603,Z4745,(R Z7767 u122 122),Z603⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5434 u38 38) u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u44 Z2465 44),Z6320,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3317,(R Z7026 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4892,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5728,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u49 Z2707 49),(R Z6532 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3604,(R Z7151 u122 122),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7320,(R u1 Z12 1)⟩,⟨(R u79 Z789 79),(R (R (R Z4928 u38 38) u84 84) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R (R Z5793 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u86 Z2783 86),(R Z6568 u122 122),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z258,Z3861,(R Z7488 u122 122),Z258⟩,⟨Z1168,(R Z5067 u84 84),Z1168,Z1168⟩,⟨(R u44 Z2140 44),Z5890,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,Z6767,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4592 u38 38) u102 102),(R Z7684 u122 122),(R u65 Z450 65)⟩,⟨Z1402,(R Z5245 u84 84),Z1402,Z1402⟩,⟨Z2339,Z6136,Z2339,Z2339⟩,⟨Z3223,Z6891,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z658 79),(R Z4781 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1656 u88 88),Z5490,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2535 113),Z6415,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,Z7076,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,Z7343,(R u1 Z91 1)⟩,⟨Z941,(R (R Z4982 u38 38) u102 102),Z941,Z941⟩,⟨Z2029,(R (R Z5809 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6624,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4024,Z7591,(R u79 Z328 79)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5135,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2156,Z6016,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6806,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4644,Z7705,(R u90 Z497 90)⟩,⟨Z1447,(R Z5266 u84 84),Z1447,Z1447⟩,⟨Z2367,Z6242,Z2367,Z2367⟩,⟨(R u127 Z3256 127),Z6968,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R (R Z4850 u38 38) u102 102),Z695,Z695⟩,⟨(R Z1737 u38 38),(R (R Z5623 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2621 113),Z6460,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z7108,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7387 u122 122),Z141⟩,⟨(R u24 Z988 24),(R (R Z5025 u38 38) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u100 Z2073 100),Z5827,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2886,Z6702,Z2886,Z2886⟩⟩,⟨⟨(R u24 Z369 24),Z4120,Z7620,(R u24 Z369 24)⟩,⟨Z1277,(R (R Z5162 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2229,Z6060,Z2229,Z2229⟩,⟨(R (R Z3120 u108 108) u122 122),Z6826,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4720,(R Z7740 u122 122),(R u79 Z556 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5299 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2399 u102 102),(R Z6290 u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3273 63),Z6994,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4879,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,Z5700,Z1808,Z1808⟩,⟨(R Z2671 u36 36),Z6496,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3557,Z7130,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3810,Z7440,(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),Z5044,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2115,Z5849,Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z6727,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4240 u84 84),Z7648,(R Z405 u88 88)⟩,⟨Z1355,(R Z5209 u84 84),Z1355,Z1355⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6106,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3165 127),Z6854,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4751 u84 84),(R Z7796 u122 122),(R Z613 u108 108)⟩,⟨Z1553,Z5451,Z1553,Z1553⟩,⟨(R Z2501 u108 108),Z6336,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3324,(R Z7035 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),Z4899,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5736,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u113 Z2731 113),Z6538,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,Z7156,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7329,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),(R Z4933 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,(R (R Z5797 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2806,Z6580,Z2806,Z2806⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3874,Z7578,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z5090,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,Z5930,Z2144,Z2144⟩,⟨(R Z2990 u26 26),(R Z6778 u122 122),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,(R (R Z4599 u38 38) u102 102),Z7688,Z472⟩,⟨Z1412,(R Z5251 u84 84),Z1412,Z1412⟩,⟨Z2345,Z6156,Z2345,Z2345⟩,⟨Z3227,Z6897,Z3227,Z3227⟩⟩,⟨⟨Z671,(R (R Z4804 u38 38) u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5496,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6428,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3415,(R Z7081 u122 122),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3730,(R Z7352 u122 122),(R u1 Z103 1)⟩,⟨Z963,(R (R Z4993 u38 38) u102 102),Z963,Z963⟩,⟨Z2040,(R (R Z5813 u38 38) u102 102),Z2040,Z2040⟩,⟨Z2855,Z6644,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z4052,(R Z7596 u122 122),(R u79 Z340 79)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z5140,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2180,(R Z6027 u122 122),Z2180,Z2180⟩,⟨(R u44 Z3081 44),Z6811,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R Z507 u66 66),Z4661,Z7715,(R Z507 u66 66)⟩,⟨Z1470,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1470,Z1470⟩,⟨Z2378,Z6250,Z2378,Z2378⟩,⟨(R u127 Z3260 127),Z6975,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4856,Z708,Z708⟩,⟨Z1783,Z5656,Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z6472,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7117 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3765,(R Z7396 u122 122),(R Z165 u36 36)⟩,⟨Z1023,Z5029,Z1023,Z1023⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨Z2897,(R Z6707 u122 122),Z2897,Z2897⟩⟩,⟨⟨Z380,Z4168,Z7628,Z380⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5172,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2240 u108 108),Z6067,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,Z6831,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z574 44),Z4731,Z7750,(R u44 Z574 44)⟩,⟨(R u90 Z1532 90),(R Z5307 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6302,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7000 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4884,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1848 100),Z5707,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2679 100),Z6510,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3575,Z7135,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3816,Z7450,(R u65 Z221 65)⟩,⟨(R u86 Z1111 86),Z5050,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2122,Z5855,Z2122,Z2122⟩,⟨(R u49 Z2930 49),Z6732,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4436 u38 38) u102 102),Z7657,(R u1 Z415 1)⟩,⟨Z1375,(R Z5214 u84 84),Z1375,Z1375⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨Z3182,(R Z6868 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R Z617 u108 108),Z4762,(R Z7829 u122 122),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5458,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6346 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),(R Z4904 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z5741,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6546,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z7161,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7170,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4917,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1913,Z5750,Z1913,Z1913⟩,⟨Z2753,Z6558,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3842,Z7471,(R u65 Z233 65)⟩,⟨(R u86 Z1122 86),Z5055,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2133,Z5864,Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6739,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4480 u38 38) u102 102),Z7671,(R u65 Z434 65)⟩,⟨Z1390,(R Z5219 u84 84),Z1390,Z1390⟩,⟨Z2319,Z6126,Z2319,Z2319⟩,⟨Z3195,(R Z6880 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R Z4771 u84 84),Z7840,(R u15 Z634 15)⟩,⟨Z1606,(R (R Z5474 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z6405,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z7067 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,Z7334,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4957 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2009,(R (R Z5802 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u63 Z2824 63),Z6596,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3882,Z7584,(R (R Z295 u66 66) u102 102)⟩,⟨(R u24 Z1190 24),Z5099,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2149 44),Z5968,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3045 127),Z6784,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4613 u38 38) u102 102),Z7695,(R Z484 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5257 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2352,Z6164,Z2352,Z2352⟩,⟨(R u127 Z3249 127),Z6925,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z685,Z4811,Z685,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5506,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6444,Z2594,Z2594⟩,⟨Z3452,Z7100,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7361 u122 122),(R u65 Z118 65)⟩,⟨(R Z969 u81 81),Z5006,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2055 u36 36),Z5818,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2871,Z6667,Z2871,Z2871⟩⟩,⟨⟨Z349,Z4092,Z7610,Z349⟩,⟨(R Z1260 u26 26),Z5146,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2187 u122 122),Z6040,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u44 Z3088 44),(R Z6817 u122 122),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4688,Z7728,(R u79 Z539 79)⟩,⟨Z1497,(R Z5288 u84 84),Z1497,Z1497⟩,⟨Z2387,Z6268,Z2387,Z2387⟩,⟨(R u63 Z3265 63),Z6983,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,(R (R Z4870 u38 38) u102 102),Z717,Z717⟩,⟨(R Z1789 u36 36),(R (R Z5673 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z6486,Z2645,Z2645⟩,⟨Z3525,Z7122,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3774,Z7421,(R u100 Z176 100)⟩,⟨(R Z1048 u22 22),Z5036,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2104,Z5841,Z2104,Z2104⟩,⟨(R Z2908 u88 88),Z6713,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z394,(R Z4208 u84 84),Z7633,Z394⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5180,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u44 Z2248 44),Z6088,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3151 127),Z6837,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z593,Z4740,Z7763,Z593⟩,⟨(R u86 Z1540 86),(R Z5312 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6311,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7021 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4889,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1857 100),(R (R Z5722 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2701 49),Z6526,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3601,Z7145,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7297,(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z4922 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R (R Z5790 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6564,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3848,Z7484,Z244⟩,⟨(R u24 Z1132 24),(R Z5062 u84 84),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u44 Z2137 44),Z5869,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2968,Z6746,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),Z4504,(R Z7677 u122 122),(R u65 Z446 65)⟩,⟨Z1399,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1399,Z1399⟩,⟨Z2329,Z6131,Z2329,Z2329⟩,⟨Z3201,Z6886,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R Z4777 u84 84),(R Z7852 u122 122),(R u79 Z648 79)⟩,⟨(R Z1653 u88 88),(R (R Z5479 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2531 113),Z6410,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,Z7073,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,Z7340,(R u1 Z42 1)⟩,⟨Z926,Z4963,Z926,Z926⟩,⟨Z2025,(R (R Z5806 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u127 Z2840 127),Z6608,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z3938 u38 38) u102 102),Z7588,(R u15 Z315 15)⟩,⟨(R u24 Z1200 24),(R (R Z5129 u38 38) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2153,Z5991,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z6790,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z489,Z4628,Z7701,Z489⟩,⟨(R u90 Z1436 90),(R Z5262 u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2360,(R Z6168 u122 122),Z2360,Z2360⟩,⟨(R u127 Z3253 127),Z6936,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,Z4843,Z691,Z691⟩,⟨(R (R Z1734 u36 36) u38 38),Z5605,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2606 49),Z6454,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3462,Z7105,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7382 u122 122),(R u65 Z129 65)⟩,⟨Z979,(R (R Z5021 u38 38) u102 102),Z979,Z979⟩,⟨(R u100 Z2063 100),Z5824,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u24 Z2875 24),Z6695,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z364,Z4108,Z7615,Z364⟩,⟨(R u90 Z1267 90),(R (R Z5159 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2192 44),Z6054,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3115,Z6822,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),Z4713,(R Z7732 u122 122),(R u79 Z550 79)⟩,⟨Z1510,(R Z5295 u84 84),Z1510,Z1510⟩,⟨(R Z2396 u102 102),Z6284,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3270 63),Z6989,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z721,(R (R Z4874 u38 38) u102 102),Z721,Z721⟩,⟨(R u100 Z1799 100),(R (R Z5679 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2668 u36 36),(R Z6492 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3551,(R Z7127 u122 122),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3797,Z7434,(R u1 Z195 1)⟩,⟨(R u86 Z1057 86),Z5040,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2110,Z5846,Z2110,Z2110⟩,⟨Z2912,Z6720,Z2912,Z2912⟩⟩,⟨⟨(R Z402 u88 88),(R Z4228 u84 84),Z7641,(R Z402 u88 88)⟩,⟨Z1344,Z5190,Z1344,Z1344⟩,⟨(R u44 Z2255 44),(R Z6098 u122 122),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3162 127),Z6844,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z605,Z4747,(R Z7768 u122 122),Z605⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5443,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u44 Z2471 44),Z6326,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3318,Z7031,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z4893,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5731,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u49 Z2717 49),Z6534,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3613,Z7152,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z7321,(R u1 Z18 1)⟩,⟨(R u79 Z790 79),(R Z4929 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1978,(R (R Z5794 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u86 Z2788 86),Z6572,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,Z7574,(R Z268 u22 22)⟩,⟨(R Z1176 u88 88),(R Z5070 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,Z5891,Z2141,Z2141⟩,⟨(R Z2987 u26 26),Z6768,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4593 u38 38) u102 102),Z7685,(R u65 Z452 65)⟩,⟨Z1403,(R Z5246 u84 84),Z1403,Z1403⟩,⟨Z2342,Z6140,Z2342,Z2342⟩,⟨(R Z3224 u122 122),Z6892,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4782 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1657 u88 88),Z5491,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2537 113),Z6416,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z7078,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,Z7344,(R u1 Z92 1)⟩,⟨Z960,Z4988,Z960,Z960⟩,⟨Z2030,(R (R Z5810 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u127 Z2849 127),(R Z6628 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4028,Z7593,(R u79 Z331 79)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5136,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2167,Z6019,Z2167,Z2167⟩,⟨(R u127 Z3063 127),Z6807,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z498,Z4648,(R Z7711 u122 122),Z498⟩,⟨Z1452,(R Z5267 u84 84),Z1452,Z1452⟩,⟨(R Z2374 u38 38),Z6244,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3257 127),Z6969,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,Z4852,Z702,Z702⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z5645,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u113 Z2622 113),Z6464,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7392,Z158⟩,⟨(R u24 Z989 24),(R (R Z5026 u38 38) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u100 Z2074 100),Z5828,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2888,Z6704,Z2888,Z2888⟩⟩,⟨⟨(R u24 Z370 24),(R Z4124 u84 84),Z7621,(R u24 Z370 24)⟩,⟨(R Z1287 u81 81),(R (R Z5163 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2236 u108 108),Z6062,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6827,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4721,Z7741,(R u79 Z557 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5300 u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2400 u102 102),(R Z6292 u122 122),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3274 63),Z6995,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4880,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,Z5701,Z1817,Z1817⟩,⟨(R Z2672 u36 36),Z6500,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3559,Z7131,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3811,Z7441,(R u1 Z206 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5045,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2116,Z5850,Z2116,Z2116⟩,⟨(R u49 Z2921 49),Z6728,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,(R Z4248 u84 84),Z7649,Z406⟩,⟨Z1366,(R Z5210 u84 84),Z1366,Z1366⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6108,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3166 127),(R Z6855 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4756,Z7801,(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5453,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u108 108),Z6340,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3325,(R Z7036 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z758,Z4900,Z758,Z758⟩,⟨(R (R u100 Z1870 100) u108 108),Z5737,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u113 Z2732 113),Z6540,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z7157 u122 122),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,Z7330,(R u65 Z28 65)⟩,⟨(R u79 Z794 79),(R Z4934 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2003,(R (R Z5798 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u63 Z2814 63),Z6588,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3875,Z7579,(R (R Z273 u22 22) u38 38)⟩,⟨Z1181,Z5091,Z1181,Z1181⟩,⟨Z2145,Z5942,Z2145,Z2145⟩,⟨(R Z2991 u26 26),Z6780,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4600 u38 38) u102 102),Z7690,(R Z480 u26 26)⟩,⟨Z1413,(R Z5253 u84 84),Z1413,Z1413⟩,⟨Z2347,Z6159,Z2347,Z2347⟩,⟨(R Z3228 u122 122),Z6898,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z676,Z4806,Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6436,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z7096,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,Z7354,(R u1 Z104 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z4996,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2050,(R (R Z5814 u38 38) u102 102),Z2050,Z2050⟩,⟨Z2859,(R Z6652 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),(R Z4056 u84 84),Z7598,(R u79 Z341 79)⟩,⟨Z1235,Z5141,Z1235,Z1235⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6028 u122 122),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3082,Z6812,Z3082,Z3082⟩⟩,⟨⟨Z512,Z4668,Z7716,Z512⟩,⟨Z1471,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1471,Z1471⟩,⟨Z2380,Z6255,Z2380,Z2380⟩,⟨(R u127 Z3261 127),Z6978,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,Z4857,Z710,Z710⟩,⟨Z1784,Z5659,Z1784,Z1784⟩,⟨(R u113 Z2633 113),Z6478,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,Z7118,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3767,(R Z7397 u122 122),(R Z166 u36 36)⟩,⟨Z1037,Z5030,Z1037,Z1037⟩,⟨Z2084,Z5833,Z2084,Z2084⟩,⟨Z2899,(R Z6708 u122 122),Z2899,Z2899⟩⟩,⟨⟨Z383,Z4176,(R Z7629 u122 122),Z383⟩,⟨(R u90 Z1320 90),Z5174,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z6832,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4732,Z7751,(R u44 Z580 44)⟩,⟨(R u86 Z1535 86),(R Z5308 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6306,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z7007,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4885,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1850 100),(R (R Z5717 u38 38) u102 102),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2681 100),Z6512,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3589,(R Z7136 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3817,Z7451,(R u65 Z225 65)⟩,⟨(R u86 Z1112 86),Z5051,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2125,Z5857,Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z6733,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4440,Z7663,(R u1 Z420 1)⟩,⟨Z1376,(R Z5215 u84 84),Z1376,Z1376⟩,⟨Z2300,Z6120,Z2300,Z2300⟩,⟨Z3186,Z6872,Z3186,Z3186⟩⟩,⟨⟨Z618,Z4765,Z7830,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5460,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6347 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,Z7058,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z762 15),Z4909,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z5746,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z6547,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7162 u122 122),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7171 u122 122),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4918,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1917,Z5751,Z1917,Z1917⟩,⟨(R Z2774 u38 38),Z6560,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3843,Z7472,(R u65 Z237 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5058 u84 84),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2134,Z5865,Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6742,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4484,(R Z7672 u122 122),(R u65 Z437 65)⟩,⟨Z1392,(R Z5220 u84 84),Z1392,Z1392⟩,⟨Z2326,Z6127,Z2326,Z2326⟩,⟨Z3196,Z6881,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R Z4772 u84 84),(R Z7841 u122 122),(R u79 Z645 79)⟩,⟨(R u24 Z1617 24),(R (R Z5475 u38 38) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2519 49),Z6406,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3373,Z7069,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,Z7335,(R u1 Z37 1)⟩,⟨Z917,Z4959,Z917,Z917⟩,⟨Z2010,(R (R Z5803 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u63 Z2826 63),(R Z6599 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3884,Z7585,Z300⟩,⟨(R u24 Z1191 24),Z5101,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 Z2150 44),Z5982,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3049 127),Z6785,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4615 u38 38) u102 102),(R Z7696 u122 122),(R Z485 u26 26)⟩,⟨Z1430,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1430,Z1430⟩,⟨Z2354,(R Z6165 u122 122),Z2354,Z2354⟩,⟨(R u127 Z3250 127),Z6929,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,Z4812,Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5507,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6446 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z7101,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,Z7374,(R u65 Z126 65)⟩,⟨(R u24 Z975 24),Z5008,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5819,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u24 Z2872 24),Z6668,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z353,Z4093,(R Z7611 u122 122),Z353⟩,⟨(R u90 Z1262 90),Z5147,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6042,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u44 Z3090 44),Z6818,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4692,(R Z7729 u122 122),(R u79 Z543 79)⟩,⟨Z1500,(R Z5290 u84 84),Z1500,Z1500⟩,⟨Z2390,Z6272,Z2390,Z2390⟩,⟨(R u63 Z3266 63),Z6985,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,(R (R Z4871 u38 38) u102 102),Z718,Z718⟩,⟨(R u100 Z1796 100),(R (R Z5676 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2647,Z6487,Z2647,Z2647⟩,⟨Z3545,Z7124,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3793,(R Z7422 u122 122),(R u100 Z185 100)⟩,⟨(R u86 Z1051 86),Z5037,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2105,Z5842,Z2105,Z2105⟩,⟨(R Z2909 u88 88),Z6715,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z397,(R (R (R Z4220 u38 38) u84 84) u102 102),Z7636,Z397⟩,⟨(R (R u90 Z1337 90) u122 122),Z5186,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 Z2249 44),Z6092,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3152 127),(R Z6838 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z599,(R (R Z4742 u38 38) u102 102),(R Z7765 u122 122),Z599⟩,⟨(R u86 Z1541 86),Z5431,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6312,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),Z7024,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4890,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1860 100),(R (R Z5723 u38 38) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2705 49),Z6528,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3602,Z7149,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7304,(R u1 Z9 1)⟩,⟨(R u79 Z787 79),(R Z4924 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1922 u102 102),(R (R Z5791 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6566 u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3849,Z7486,Z247⟩,⟨(R u24 Z1133 24),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u44 Z2138 44),Z5872,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2971,(R Z6747 u122 122),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z447 65),Z4512,Z7682,(R u65 Z447 65)⟩,⟨Z1400,(R Z5243 u84 84),Z1400,Z1400⟩,⟨Z2330,Z6132,Z2330,Z2330⟩,⟨Z3211,Z6888,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),(R Z4778 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1654 u88 88),(R (R Z5480 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2532 113),Z6411,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z7074,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,Z7341,(R u1 Z44 1)⟩,⟨Z935,Z4964,Z935,Z935⟩,⟨Z2027,(R (R Z5807 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u127 Z2841 127),Z6616,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3976,Z7589,(R u15 Z318 15)⟩,⟨(R u24 Z1201 24),Z5131,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2154,Z5992,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z6791,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4636,Z7702,(R u90 Z491 90)⟩,⟨Z1439,(R Z5264 u84 84),Z1439,Z1439⟩,⟨Z2361,Z6234,Z2361,Z2361⟩,⟨(R u127 Z3254 127),Z6960,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4845,Z693,Z693⟩,⟨(R (R Z1735 u36 36) u38 38),Z5606,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2608 49),Z6456,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R Z7106 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7385,(R u65 Z130 65)⟩,⟨Z980,(R (R Z5022 u38 38) u102 102),Z980,Z980⟩,⟨Z2064,Z5825,Z2064,Z2064⟩,⟨(R u24 Z2878 24),Z6696,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z365 24),Z4112,Z7616,(R u24 Z365 24)⟩,⟨(R u90 Z1268 90),(R (R Z5160 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2193 44),Z6056,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6823,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4715,Z7733,(R u79 Z551 79)⟩,⟨Z1516,(R Z5296 u84 84),Z1516,Z1516⟩,⟨Z2397,Z6286,Z2397,Z2397⟩,⟨(R u63 Z3271 63),Z6990,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z722,(R (R Z4875 u38 38) u102 102),Z722,Z722⟩,⟨(R u100 Z1800 100),Z5692,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2669,Z6494,Z2669,Z2669⟩,⟨Z3553,Z7128,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3799,Z7435,(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),Z5041,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2112,Z5847,Z2112,Z2112⟩,⟨(R u49 Z2914 49),Z6721,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4232 u84 84),(R Z7642 u122 122),(R Z403 u88 88)⟩,⟨Z1345,Z5191,Z1345,Z1345⟩,⟨(R u44 Z2258 44),(R Z6099 u122 122),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3163 127),Z6846,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z608,Z4748,(R Z7781 u122 122),Z608⟩,⟨(R u90 Z1545 90),(R (R Z5445 u38 38) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2478,Z6328,Z2478,Z2478⟩,⟨Z3320,Z7032,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),Z4895,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1867 100),Z5734,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2719 49),Z6535,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,Z7154,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7322,(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R Z4930 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1989,(R (R Z5795 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u86 Z2794 86),Z6576,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3868,Z7575,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z5071 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,Z5914,Z2142,Z2142⟩,⟨(R Z2988 u26 26),Z6775,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z455,(R (R Z4596 u38 38) u102 102),(R Z7686 u122 122),Z455⟩,⟨Z1404,(R Z5247 u84 84),Z1404,Z1404⟩,⟨Z2343,Z6144,Z2343,Z2343⟩,⟨(R Z3225 u122 122),Z6893,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4783 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6420,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3412,Z7079,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3727,Z7349,(R u1 Z100 1)⟩,⟨Z961,Z4989,Z961,Z961⟩,⟨Z2038,(R (R Z5811 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u127 Z2850 127),Z6632,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4036,Z7594,(R u79 Z334 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5137,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2169,Z6020,Z2169,Z2169⟩,⟨Z3068,Z6808,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z501 90),Z4652,Z7712,(R u90 Z501 90)⟩,⟨Z1456,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1456,Z1456⟩,⟨Z2375,Z6246,Z2375,Z2375⟩,⟨(R u127 Z3258 127),(R Z6970 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,Z4853,Z704,Z704⟩,⟨Z1765,(R (R Z5654 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6468,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,Z7114,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,Z7393,(R Z163 u36 36)⟩,⟨Z990,(R (R Z5027 u38 38) u102 102),Z990,Z990⟩,⟨(R u100 Z2075 100),Z5830,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2891,(R Z6705 u122 122),Z2891,Z2891⟩⟩,⟨⟨(R u24 Z372 24),Z4140,(R Z7622 u122 122),(R u24 Z372 24)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5164 u38 38) u102 102),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2237 u108 108),Z6063,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),Z6829,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z562,Z4724,Z7746,Z562⟩,⟨(R u86 Z1528 86),(R Z5301 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2401,Z6298,Z2401,Z2401⟩,⟨(R u127 Z3291 127),Z6998,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4881,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1845 100),Z5704,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2673 u36 36),Z6504,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3560,Z7133,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3813,Z7445,(R u1 Z211 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5047,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2119,Z5852,Z2119,Z2119⟩,⟨(R u49 Z2926 49),Z6729,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4336 u38 38) u102 102),(R Z7651 u122 122),(R u1 Z408 1)⟩,⟨Z1369,(R Z5211 u84 84),Z1369,Z1369⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6110,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3175,Z6857,Z3175,Z3175⟩⟩,⟨⟨(R Z615 u108 108),Z4757,(R Z7816 u122 122),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5455 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2503 u108 108),Z6342,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3327,Z7055,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z759 15),Z4901,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6542,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,Z7159,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3690,(R Z7331 u122 122),(R u65 Z30 65)⟩,⟨Z810,(R Z4935 u84 84),Z810,Z810⟩,⟨Z2004,(R (R Z5799 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u63 Z2815 63),Z6591,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3879,Z7580,(R u86 Z276 86)⟩,⟨(R u24 Z1187 24),(R (R Z5093 u38 38) u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2146,Z5954,Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z6781,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z481,(R (R Z4604 u38 38) u102 102),Z7691,Z481⟩,⟨Z1414,(R Z5254 u84 84),Z1414,Z1414⟩,⟨Z2348,Z6160,Z2348,Z2348⟩,⟨(R Z3229 u122 122),Z6899,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z677,Z4807,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5502,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6440,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,Z7097,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7355,(R u65 Z115 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z4999,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5815 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2860,Z6660,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z4072,Z7599,(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),Z5142,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2184 u108 108),Z6030,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3085 44),Z6814,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4676,(R Z7717 u122 122),(R u15 Z518 15)⟩,⟨Z1494,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1494,Z1494⟩,⟨Z2381,Z6256,Z2381,Z2381⟩,⟨(R u127 Z3262 127),Z6979,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z712,Z4858,Z712,Z712⟩,⟨(R Z1786 u36 36),Z5660,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z6480,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,Z7119,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3769,Z7412,(R Z167 u36 36)⟩,⟨(R Z1044 u22 22),Z5031,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2089,Z5835,Z2089,Z2089⟩,⟨Z2902,(R Z6710 u122 122),Z2902,Z2902⟩⟩,⟨⟨Z386,Z4180,Z7630,Z386⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5176,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u44 Z2243 44),Z6078,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3128 63),Z6833,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4733,Z7752,(R u44 Z581 44)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5309 u84 84),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6308,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7008 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4886,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1851 100),(R (R Z5718 u38 38) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2690 100),Z6518,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3595,Z7139,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3823,(R Z7452 u122 122),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5052,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2128,Z5858,Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6735,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4456,Z7664,(R u1 Z421 1)⟩,⟨Z1382,(R Z5216 u84 84),Z1382,Z1382⟩,⟨Z2313,Z6122,Z2313,Z2313⟩,⟨Z3188,(R Z6873 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4766,(R Z7831 u122 122),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5461,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6348 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z7061,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z763 15),Z4910,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z5747,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6548,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,Z7167,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R Z7172 u122 122),(R u1 Z6 1)⟩,⟨(R u15 Z768 15),Z4919,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),Z5752,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2775 u22 22),Z6562,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3845,(R Z7473 u122 122),(R u65 Z238 65)⟩,⟨Z1129,(R Z5060 u84 84),Z1129,Z1129⟩,⟨Z2135,Z5867,Z2135,Z2135⟩,⟨(R Z2961 u122 122),Z6744,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,Z7674,(R u65 Z440 65)⟩,⟨Z1393,(R Z5221 u84 84),Z1393,Z1393⟩,⟨Z2327,Z6128,Z2327,Z2327⟩,⟨Z3197,(R Z6882 u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R Z4773 u84 84),Z7849,(R u79 Z646 79)⟩,⟨Z1629,(R (R Z5477 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z6407,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z7071,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,Z7336,(R u1 Z39 1)⟩,⟨Z922,Z4960,Z922,Z922⟩,⟨Z2016,(R (R Z5804 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R Z6600 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,Z7586,(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),Z5116,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 Z2151 44),Z5985,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3050 127),Z6787,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,(R (R Z4616 u38 38) u102 102),Z7698,Z486⟩,⟨(R u90 Z1432 90),(R Z5260 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2355,(R Z6166 u122 122),Z2355,Z2355⟩,⟨(R u127 Z3251 127),Z6930,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,Z4838,Z689,Z689⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6448 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,Z7380,(R u65 Z127 65)⟩,⟨(R u24 Z976 24),Z5009,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u100 Z2061 100),Z5821,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2873,(R Z6672 u122 122),Z2873,Z2873⟩⟩,⟨⟨Z354,Z4096,Z7612,Z354⟩,⟨(R u90 Z1264 90),(R (R Z5157 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R u44 Z3091 44),Z6819,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4704,Z7730,(R u79 Z544 79)⟩,⟨Z1503,(R Z5292 u84 84),Z1503,Z1503⟩,⟨Z2393,Z6280,Z2393,Z2393⟩,⟨(R u63 Z3267 63),Z6986,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,(R (R Z4872 u38 38) u102 102),Z719,Z719⟩,⟨(R u100 Z1797 100),(R (R Z5677 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2652,Z6488,Z2652,Z2652⟩,⟨Z3546,Z7125,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3794,Z7423,(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 Z1052 86),Z5038,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2107,Z5843,Z2107,Z2107⟩,⟨(R Z2910 u88 88),Z6718,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4221 u84 84),Z7639,(R Z400 u88 88)⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨(R u44 Z2252 44),Z6094,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3153 127),Z6840,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z602,Z4744,Z7766,Z602⟩,⟨Z1542,Z5432,Z1542,Z1542⟩,⟨Z2454,Z6316,Z2454,Z2454⟩,⟨(R u127 Z3300 127),Z7025,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4891,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1863 100),(R (R Z5724 u38 38) u102 102),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2706 49),(R Z6530 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3603,Z7150,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R Z7306 u122 122),(R u1 Z10 1)⟩,⟨(R u79 Z788 79),(R Z4926 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R (R Z5792 u38 38) u102 102),Z1923,Z1923⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6567 u122 122),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3854,(R Z7487 u122 122),Z249⟩,⟨Z1167,(R Z5066 u84 84),Z1167,Z1167⟩,⟨(R u44 Z2139 44),Z5882,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,Z6766,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4520 u38 38) u102 102),Z7683,(R u65 Z449 65)⟩,⟨Z1401,(R Z5244 u84 84),Z1401,Z1401⟩,⟨Z2331,Z6135,Z2331,Z2331⟩,⟨Z3217,Z6890,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),(R Z4780 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1655,Z5487,Z1655,Z1655⟩,⟨(R u113 Z2534 113),Z6412,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,Z7075,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R Z7342 u122 122),Z88⟩,⟨Z940,Z4980,Z940,Z940⟩,⟨Z2028,(R (R Z5808 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u127 Z2846 127),Z6620,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4016 u38 38) u102 102),Z7590,(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),Z5134,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2155,Z5996,Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R Z6792 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4640,(R Z7704 u122 122),(R u90 Z495 90)⟩,⟨(R Z1445 u84 84),(R Z5265 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2364,Z6236,Z2364,Z2364⟩,⟨(R u127 Z3255 127),Z6961,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,Z4848,Z694,Z694⟩,⟨(R Z1736 u36 36),Z5607,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z6458,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7107,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z7386,Z139⟩,⟨(R u24 Z987 24),(R (R Z5023 u38 38) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2065,Z5826,Z2065,Z2065⟩,⟨Z2880,(R Z6700 u122 122),Z2880,Z2880⟩⟩,⟨⟨Z366,Z4116,(R Z7617 u122 122),Z366⟩,⟨(R u90 Z1271 90),(R (R Z5161 u38 38) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2197 44),Z6058,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3119 u122 122),Z6825,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4716,Z7739,(R u79 Z555 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5297 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2398 u102 102),Z6288,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),Z6993,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z723,Z4877,Z723,Z723⟩,⟨(R u100 Z1801 100),Z5694,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2670 u36 36),Z6495,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3555,Z7129,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3800,Z7438,(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),Z5043,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2113,Z5848,Z2113,Z2113⟩,⟨(R u49 Z2917 49),Z6722,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4237 u84 84),Z7646,(R Z404 u88 88)⟩,⟨Z1350,Z5192,Z1350,Z1350⟩,⟨(R u44 Z2261 44),(R Z6100 u122 122),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3164 127),(R Z6847 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z612,Z4749,(R Z7795 u122 122),Z612⟩,⟨(R u86 Z1546 86),Z5447,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2494,Z6334,Z2494,Z2494⟩,⟨Z3323,Z7034,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z755 79),Z4898,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5735,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2727 113),Z6536,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,Z7155,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7325,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z4931 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,(R (R Z5796 u38 38) u102 102),Z2001,Z2001⟩,⟨(R (R Z2800 u102 102) u114 114),Z6579,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3873,(R Z7577 u122 122),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z5072 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,Z5918,Z2143,Z2143⟩,⟨(R Z2989 u26 26),Z6776,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,(R (R Z4597 u38 38) u102 102),(R Z7687 u122 122),Z459⟩,⟨Z1411,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1411,Z1411⟩,⟨Z2344,Z6148,Z2344,Z2344⟩,⟨(R Z3226 u122 122),Z6895,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z669,Z4802,Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5495,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6424,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,Z7080,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,Z7350,(R u1 Z101 1)⟩,⟨Z962,Z4991,Z962,Z962⟩,⟨Z2039,(R (R Z5812 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u127 Z2852 127),Z6640,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4044,Z7595,(R u79 Z335 79)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R (R Z5139 u38 38) u102 102),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2171,Z6023,Z2171,Z2171⟩,⟨Z3071,Z6809,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z504 90),Z4660,Z7714,(R u90 Z504 90)⟩,⟨Z1465,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1465,Z1465⟩,⟨Z2377,Z6248,Z2377,Z2377⟩,⟨(R u127 Z3259 127),Z6971,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z706,Z4855,Z706,Z706⟩,⟨Z1782,Z5655,Z1782,Z1782⟩,⟨(R u113 Z2624 113),Z6470,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,Z7115,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3764,Z7395,(R Z164 u36 36)⟩,⟨(R Z994 u18 18),(R (R Z5028 u38 38) u102 102),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R Z2080 u102 102),Z5831,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2896,(R Z6706 u122 122),Z2896,Z2896⟩⟩,⟨⟨Z375,(R (R Z4156 u38 38) u102 102),Z7627,Z375⟩,⟨(R u90 Z1317 90),Z5170,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2238 u108 108),Z6064,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6830,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z565,Z4728,(R Z7747 u122 122),Z565⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5303 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6300,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z6999,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4883,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1847 100),Z5706,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2678,Z6508,Z2678,Z2678⟩,⟨Z3561,Z7134,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3814,Z7446,(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5049,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2121,Z5853,Z2121,Z2121⟩,⟨(R u49 Z2927 49),(R Z6730 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4424,Z7656,(R u1 Z414 1)⟩,⟨Z1370,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1370,Z1370⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6112,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3177,(R Z6862 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4759 u38 38) u102 102),Z7827,(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5457,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u108 108),Z6344,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),Z4902,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,Z5740,Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6544,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,Z7160,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,Z7332,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4936 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2006,(R (R Z5800 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u63 Z2820 63),Z6592,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3880,Z7581,(R u86 Z281 86)⟩,⟨(R u24 Z1188 24),Z5094,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u44 Z2147 44),Z5960,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3036 63),Z6782,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4608 u38 38) u102 102),Z7693,(R Z482 u26 26)⟩,⟨(R u90 Z1421 90),(R Z5255 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2349,Z6162,Z2349,Z2349⟩,⟨(R u63 Z3247 63),(R Z6900 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z682,Z4809,Z682,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5503,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6442,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,Z7098,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,Z7359,(R u65 Z116 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5003 u38 38) u102 102),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5816 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2863 24),Z6663,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z344 79),Z4076,Z7603,(R u79 Z344 79)⟩,⟨(R Z1257 u26 26),Z5144,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6032,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3086,Z6815,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z519 15),Z4680,Z7720,(R u15 Z519 15)⟩,⟨Z1495,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1495,Z1495⟩,⟨Z2384,Z6260,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z6981 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R (R Z4868 u38 38) u102 102),Z715,Z715⟩,⟨(R Z1787 u36 36),Z5661,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z6482,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3522,Z7120,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z172,Z3771,Z7413,Z172⟩,⟨(R Z1045 u22 22),Z5032,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2095,Z5838,Z2095,Z2095⟩,⟨Z2906,(R Z6711 u122 122),Z2906,Z2906⟩⟩,⟨⟨Z390,Z4184,(R Z7631 u122 122),Z390⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5177,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u44 Z2245 44),Z6079,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3136 63),Z6835,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4734 u84 84),Z7755,(R u44 Z583 44)⟩,⟨(R u90 Z1538 90),(R Z5310 u84 84),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6309,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7019,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4887,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1854 100),(R (R Z5719 u38 38) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6520,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3596,Z7143,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,Z7459,(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5053,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2130,Z5859,Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6737,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4460,Z7669,(R u1 Z423 1)⟩,⟨Z1388,(R Z5217 u84 84),Z1388,Z1388⟩,⟨Z2316,Z6124,Z2316,Z2316⟩,⟨Z3190,Z6878,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z622 15),Z4767,(R Z7832 u122 122),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5462,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6402,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z7065,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4912 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z5748,Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6555,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,Z7168,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35832 ok35832)
