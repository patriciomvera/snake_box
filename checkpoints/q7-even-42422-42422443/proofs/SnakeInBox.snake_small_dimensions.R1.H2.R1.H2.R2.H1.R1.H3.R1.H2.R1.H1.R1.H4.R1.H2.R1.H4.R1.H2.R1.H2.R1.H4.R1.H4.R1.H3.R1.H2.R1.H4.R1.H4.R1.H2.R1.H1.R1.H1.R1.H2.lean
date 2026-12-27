import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s37280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 891803991590617126) (lf 57349)) (node (lf 2214830105) (lf 109958679560208) (lf 2214830105) (lf 2214830105)) (node (lf 7315628101) (lf 9150566962934502342742) (lf 7315628101) (lf 7315628101)) (node (lf 66528306044981) (lf 936849886690082824) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13490135177) (lf 123156241842192) (lf 936857586761252924) (lf 13490135177)) (node (lf 30240126951443) (lf 8043708241229526974488) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553951382) (lf 1099000914021089292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 7305712370893166362636) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931263069331474) (lf 138549404860462) (lf 8707809069770579001418) (lf 10182836931263069331474)) (node (lf 8120639513) (lf 9298140883638609985564) (lf 8120639513) (lf 8120639513)) (node (lf 106994141370981130044981282) (lf 1062972118746890278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 13959856148) (lf 8658034785) (lf 8658034785))) (node (node (lf 85232590957988797898440714) (lf 1008926176385433690) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630279) (lf 981894675969933364) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 115461539463250) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 12348751928) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3342697) (lf 7453331380370105925682) (lf 1204363)) (node (lf 352291) (lf 702645107840745496) (lf 352291) (lf 352291)) (node (lf 131405666967695) (lf 860268901815189512) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896983) (lf 8560172030501967134728) (lf 7986896983) (lf 7986896983))) (node (node (lf 7453250302387237781643) (lf 900803493189935128) (lf 945859282015502396) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 9298167903037351002136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987383320) (lf 945837291984273428) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 114852675792889672658419804) (lf 846753701934104588) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 138551552344116) (lf 1099008065410072684) (lf 5838675991)) (node (lf 138001394393267) (lf 138546787024942) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 1044936275599810616) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8707773011286746021908) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 1135043456478969976) (lf 51129237020685) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 1135026961187029044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 127556167467100) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359035) (lf 111063828348996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 8707746009480191049784) (lf 13221601413)) (node (lf 15637733513) (lf 927825091356901400) (lf 15637733513) (lf 15637733513)) (node (lf 12470404365078690807826) (lf 74773166751752) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440295513) (lf 1062924286098604040) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5301739535) (lf 89620667072540) (lf 936859786321412164) (lf 5301739535)) (node (lf 31339772796967) (lf 837755296490618908) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 12819300408) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703804) (lf 8707754992490189996044) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31337759301641) (lf 102265521045562) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 1135017065582231598) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 1004413780866187334) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 127554489745446) (lf 3457297) (lf 3457297))) (node (node (lf 6936696433977169445004) (lf 981870486713761808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595147973) (lf 9150485882748046737466) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407344877774) (lf 7231754255613330292744) (lf 131407344877774) (lf 131407344877774)) (node (lf 3260741) (lf 13556744266) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 945857082992246840) (lf 13356032135)) (node (lf 1548459) (lf 7379517368183718068248) (lf 1548459) (lf 1548459)) (node (lf 14094467220) (lf 909804096918732812) (lf 14094467220) (lf 14094467220)) (node (lf 141303956283625) (lf 107761535320076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 82814444134824463330082835) (lf 10939170862) (lf 909835982554611782) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 7600959364060951412764) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095537184) (lf 778328) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 1044912086343942156) (lf 2105567) (lf 2105567))) (node (node (lf 88520954912905) (lf 1135017065582231619) (lf 88520954912905) (lf 88520954912905)) (node (lf 175930450837536) (lf 138546787516462) (lf 175930450837536) (lf 175930450837536)) (node (lf 66528037642313) (lf 111057050501194) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 103366038880306) (lf 3522845) (lf 3522845))) (node (node (lf 10551960966120767406094) (lf 100059182432272) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 99740291233317385788735498) (lf 9298122893429356281928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 108860778528776) (lf 7718199347) (lf 7718199347)) (node (lf 3195219) (lf 15838576728) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 1062963872409681958) (lf 548869)) (node (lf 2214797329) (lf 1008923970718318608) (lf 2214797329) (lf 2214797329)) (node (lf 1495254456089526340) (lf 1117010363386036310) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 13724936103172250566708) (lf 7231970428395444469768) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5033271307) (lf 138551552344080) (lf 8707755018878469062716) (lf 5033271307)) (node (lf 63225878470707) (lf 9298086838244058185752) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769431) (lf 860285395295158292) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 7305739392490930634764) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321931657363) (lf 109962102112308) (lf 1098989367538188362) (lf 86321931657363)) (node (lf 136901614297241) (lf 1116978477548830748) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876163) (lf 846774592856358962) (lf 1876163) (lf 1876163)) (node (lf 1056865) (lf 127553281785876) (lf 1056865) (lf 1056865))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 1135017065582231604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 1062964968028889170) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 134152767569976) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7453331383668640809016) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7379400274593406222360) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297806) (lf 860288693024784392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712130803) (lf 891787499184635912) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946263563) (lf 963853888912646168) (lf 1098981670956761148) (lf 1946263563)) (node (lf 33538661834773) (lf 85765397004316) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 81370236551188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 7453367388276404027404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893331) (lf 981884785264377910) (lf 129749620588632) (lf 10268893331)) (node (lf 7010609527555859234970) (lf 1135007169977434158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 105015977672764) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 81370035191828) (lf 3416479) (lf 3416479))) (node (node (lf 85837127537679366701088780) (lf 819738698689216528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 136347495825460) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 129757338239068) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 127556503011396) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 8560181064089500958776) (lf 1543577607)) (node (lf 15637880969) (lf 1116976278525034520) (lf 15637880969) (lf 15637880969)) (node (lf 16309215443) (lf 1044940126038065160) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077753) (lf 81373255860236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 113259295359110) (lf 900827138327379996) (lf 8707773037675025088580) (lf 113259295359110)) (node (lf 30239992635415) (lf 981870486713958428) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 13154115652) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 909804096717406220) (lf 1056879) (lf 1056879))) (node (node (lf 48929945329673) (lf 1135014320964337722) (lf 48929945329673) (lf 48929945329673)) (node (lf 11658900734477227950108) (lf 1008923970718318638) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577798375) (lf 108858027245638) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 101166478721066) (lf 3178773) (lf 3178773))) (node (node (lf 846763051944411276) (lf 1134992876326060048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595147913) (lf 9298140900131284402234) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323242088) (lf 630578720528236552) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 14094565458) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13745036271621) (lf 10939662403) (lf 1062950674377670712) (lf 13745036271621)) (node (lf 1941693) (lf 8264961083723387158552) (lf 1941693) (lf 1941693)) (node (lf 1761367) (lf 1004418175020449804) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 115458116829196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 117653515911203) (lf 1044949476047650886) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 900805694897848348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668560) (lf 15570821224) (lf 140752589668560) (lf 140752589668560)) (node (lf 2056383) (lf 1062926485121892364) (lf 2056383) (lf 2056383))) (node (node (lf 6789122479188201341064) (lf 1008919579315667022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 680003) (lf 1008906378532012084) (lf 680003) (lf 680003)) (node (lf 13282196226605860044872) (lf 1062960569982378058) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522847) (lf 13960101938) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 117653515960336) (lf 1564833) (lf 1564833)) (node (lf 129207314768011) (lf 9298140907827865796680) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662515) (lf 9127526408) (lf 16443662515) (lf 16443662515)) (node (lf 3342675) (lf 16375513180) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 936852087995072554) (lf 1106053)) (node (lf 6509830161) (lf 119854284357648) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 9298167939321234718810) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 846751502642413576) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403029131) (lf 89620398637080) (lf 8560199080687033729084) (lf 10403029131)) (node (lf 102816619585683) (lf 9150548914451132366872) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 882786897200971796) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 828739303156154380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537345173) (lf 123156241842228) (lf 13959397464) (lf 10537345173)) (node (lf 33539064487979) (lf 102258474123310) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 1062972119552196658) (lf 1892547) (lf 1892547)) (node (lf 141304157634784) (lf 6936804515414115024916) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14698111115) (lf 1117015863829921888) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 1135020364117164084) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 6376095832) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 13960183868) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 8707709980683172020280) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 8264843990133075312664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027440328) (lf 891787499385962504) (lf 14027440328) (lf 14027440328)) (node (lf 16577880279) (lf 909801897694150664) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887580933094851559428) (lf 1008895936929988632) (lf 8707908141265799938108) (lf 9887580933094851559428)) (node (lf 64325524332597) (lf 927827290380156956) (lf 64325524332597) (lf 64325524332597)) (node (lf 1126021967331868826) (lf 1062930883168428052) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719085) (lf 882782498953134092) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 1116999922186387510) (lf 1099008059235991640) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1008908577555300398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 1004413780731969604) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 101166210285606) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736230924) (lf 981868287690473488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745223) (lf 9150485880549023481910) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211051) (lf 1099005865245966440) (lf 7584211051) (lf 7584211051)) (node (lf 3408193) (lf 13288276038) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 909828285973217336) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 900803493190074392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16309182611) (lf 860268902083624972) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445950943288) (lf 936830095748923404) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784712) (lf 981891931620196380) (lf 1062963874422947908) (lf 1224996691971784712)) (node (lf 11437233557518980268054) (lf 1134992876326256668) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 778327) (lf 13557555274) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 114358605283340) (lf 1007711) (lf 1007711))) (node (node (lf 84626873552489231146975240) (lf 1008916280780783688) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 1008926169741606958) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 1062972120894373958) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 111062083518506) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 109955994992656) (lf 270351) (lf 270351)) (node (lf 128107132035209) (lf 9298276008120105762874) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657395039200706664) (lf 81372987424776) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3244363) (lf 15839395948) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 10939170832) (lf 8707908139066776682552) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 9150422813661565763608) (lf 25841409253391) (lf 25841409253391)) (node (lf 103366625961301253300994070) (lf 105012756447244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410180968632) (lf 129751768203276) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161240211) (lf 123151745138723) (lf 1062958370959065158) (lf 14161240211)) (node (lf 31339772813337) (lf 9150512887853136592924) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 15838576735) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 91269397528596) (lf 1958079) (lf 1958079))) (node (node (lf 828750302635278472) (lf 981902379597906006) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1728707) (lf 900822184887795764) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 13960208476) (lf 15638257865) (lf 15638257865)) (node (lf 3309863) (lf 129754318340146) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 136347495333904) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 1117002666804641864) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315699) (lf 134149546344456) (lf 16846315699) (lf 16846315699)) (node (lf 3178841) (lf 6936777503711955402790) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 828760193877082162) (lf 1597573)) (node (lf 15100813465) (lf 1135030259721961488) (lf 15100813465) (lf 15100813465)) (node (lf 131405666967755) (lf 9298276029010826690656) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135043461982863588) (lf 7453367386077380771848) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624270987) (lf 819738699561877528) (lf 114361826508860) (lf 13624270987)) (node (lf 837769598262853778) (lf 9150566928849641881624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426767385) (lf 1004413777510744084) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329366109) (lf 9002839847275296391180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 136350381572148) (lf 127557308317788) (lf 1237015)) (node (lf 67623924949035) (lf 119852807651374) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 114362028589112) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 936852086518677524) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 136350381572208) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 1135024762163740724) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 129755190755416) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 127555966140476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 936856486981173304) (lf 9463472261)) (node (lf 1515687) (lf 83566373748760) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 114358336872456) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 945830694713180168) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 1116999920173121560) (lf 891820484265033796) (lf 1171471)) (node (lf 11363716799950966136882) (lf 85769423536156) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057755) (lf 12819185706) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975724) (lf 7748524300655548481548) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429905047) (lf 963877535123947578) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 981894675969933358) (lf 8389107771) (lf 8389107771)) (node (lf 1099008067021611204) (lf 122608700588100) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 13960003622) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 1134990677302771728) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 9150548930943806783542) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960527) (lf 76974940848136) (lf 7449960527) (lf 7449960527)) (node (lf 3522881) (lf 134153707094086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 114361558073400) (lf 11208351879)) (node (lf 15772115115) (lf 1008889885857579032) (lf 15772115115) (lf 15772115115)) (node (lf 14161584277) (lf 9396019212) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955257345633878072) (lf 91268860657676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570207763) (lf 1116982328255512604) (lf 1062957271447437380) (lf 5570207763)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 1827024) (lf 1827031) (lf 1827031)) (node (lf 14093889000144529899614) (lf 945832893468000268) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 84628054252200188107210760) (lf 1117002666804314147) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 175925887434784) (lf 123152819290158) (lf 175925887434784) (lf 175925887434784)) (node (lf 9076870068535266164902) (lf 1004418179181199434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 127554758180906) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 123151745138704) (lf 778267) (lf 778267)) (node (lf 1044949476249747592) (lf 8043744296414825070664) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7852679251) (lf 97865662087176) (lf 7852679251) (lf 7852679251)) (node (lf 3457357) (lf 127557442535506) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490004103) (lf 113260637044752) (lf 882808887232200764) (lf 13490004103)) (node (lf 1360147563759845390) (lf 8265042148516679974936) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 118211661586583) (lf 1044957718492545036) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 936839991353720844) (lf 8389615707) (lf 8389615707))) (node (node (lf 29138736029715) (lf 10939662382) (lf 114362766000202) (lf 29138736029715)) (node (lf 66524279136281) (lf 9150548916650155622428) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 882796792805621798) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 103364025614356) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 1117010366271782998) (lf 3959660571) (lf 3959660571)) (node (lf 13490495621) (lf 1116994970222805044) (lf 13490495621) (lf 13490495621)) (node (lf 16712016073) (lf 129756331606111) (lf 16712016073) (lf 16712016073)) (node (lf 3244331) (lf 108863999754296) (lf 3244331) (lf 3244331))) (node (node (lf 1826967) (lf 981886979388424208) (lf 1826967) (lf 1826967)) (node (lf 5033730061) (lf 8265105228598277226574) (lf 5033730061) (lf 5033730061)) (node (lf 68727597867123) (lf 6789203534629336137736) (lf 68727597867123) (lf 68727597867123)) (node (lf 3391835) (lf 7453331373773036159014) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 891803991859052582) (lf 90117)) (node (lf 2214830097) (lf 1117002666804314128) (lf 2214830097) (lf 2214830097)) (node (lf 6241689613) (lf 1008923971792142422) (lf 6241689613) (lf 6241689613)) (node (lf 13724936103172250681444) (lf 828737104132898824) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 900803497552822404) (lf 10939662352) (lf 891816086218522684) (lf 900803497552822404)) (node (lf 63225610018867) (lf 8265069170114444247064) (lf 63225610018867) (lf 63225610018867)) (node (lf 1108007568553853078) (lf 12819005460) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 801717705391882252) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836929063844724740) (lf 138546787147822) (lf 111056849141834) (lf 10182836929063844724740)) (node (lf 11511308765289750364184) (lf 1008892085954936860) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892581) (lf 882798991828877354) (lf 1892581) (lf 1892581)) (node (lf 1056889) (lf 115458653700116) (lf 1056889) (lf 1056889))) (node (node (lf 10537361555) (lf 119857707090010) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 1008916274136809524) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960491) (lf 115455097012306) (lf 7449960491) (lf 7449960491)) (node (lf 3457327) (lf 12348784696) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3178861) (lf 846774592655032370) (lf 1335435)) (node (lf 417827) (lf 702645108243398680) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 666607518017028104) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896951) (lf 8707745983091911983112) (lf 7986896951) (lf 7986896951))) (node (node (lf 1155085) (lf 900809545872900120) (lf 103360267747388) (lf 1155085)) (node (lf 33538930286643) (lf 1116976278525575192) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 105013293285396) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 8560136003903971360780) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691175955) (lf 837769597188259894) (lf 1044950569250947154) (lf 3691175955)) (node (lf 102816351084699) (lf 1008906378532012078) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 1062950674377728056) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 114359142121492) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 702645106632753168) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 123152819290164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 127550328922204) (lf 7584194661) (lf 7584194661)) (node (lf 3391803) (lf 13960249412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 936857586492817464) (lf 13221666949)) (node (lf 1515657) (lf 963853888912736280) (lf 1515657) (lf 1515657)) (node (lf 12470512451469747699730) (lf 105012488011784) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440295481) (lf 1044909887320719368) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5301985295) (lf 819744752848519196) (lf 7748542345840383574084) (lf 5301985295)) (node (lf 31339772698647) (lf 900805692213329948) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402717) (lf 12819333180) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609204256956) (lf 936859782563315724) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 48929945346057) (lf 1116994973108994106) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107765) (lf 1008919572671741998) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 114362497622086) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 129753513033766) (lf 3490065) (lf 3490065))) (node (node (lf 720662262378037388) (lf 1008892084880637968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 110514274869385) (lf 9298059835337991585850) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946281) (lf 7305541231908302716936) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 127556905664586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 10939293742) (lf 8707809059874974351416) (lf 7305658333200028598407)) (node (lf 1400973) (lf 7600878297068635340824) (lf 1400973) (lf 1400973)) (node (lf 16376283284) (lf 114358605307916) (lf 16376283284) (lf 16376283284)) (node (lf 141303956283577) (lf 108861046964236) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10134659219) (lf 100066497314862) (lf 8707773038774536716358) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7896107269240841109532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 1564764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1062926485121859596) (lf 2105535) (lf 2105535))) (node (node (lf 101715631349909) (lf 1135017070347386952) (lf 101715631349909) (lf 101715631349909)) (node (lf 565315) (lf 1135043453861691438) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820872) (lf 122609103241290) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 107764085456946) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 102258474123280) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 8265123239698251857992) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 111059801817096) (lf 16577896691) (lf 16577896691)) (node (lf 3227987) (lf 16375513176) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 1044926379995103270) (lf 155655)) (node (lf 270361) (lf 1117010363385823248) (lf 270361) (lf 270361)) (node (lf 1495245658788495372) (lf 9298276023513268551766) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 139104933028083) (lf 7305757404690416893960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885902347) (lf 83565971005464) (lf 936859785784541244) (lf 2885902347)) (node (lf 92487031301390908245950482) (lf 8043744270026546003992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348761) (lf 801722103908155412) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 7453313345080875483148) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876947) (lf 117658683621428) (lf 8707908148962381332554) (lf 10268876947)) (node (lf 16711622809) (lf 1134992876326748188) (lf 16711622809) (lf 16711622809)) (node (lf 1876131) (lf 882803389875388466) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 129752305074196) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 1135026965952036954) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 1008919572671742004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 1062972121699680338) (lf 15906726091) (lf 15906726091)) (node (lf 3227955) (lf 107764756545596) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3441009) (lf 846777890921480248) (lf 1089541)) (node (lf 1368103) (lf 7600761203478323494936) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 828737104602660872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130791) (lf 8560181037701221892104) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559941) (lf 963859940656201752) (lf 1044938474623041596) (lf 15944059559941)) (node (lf 64325524299827) (lf 819740897712652316) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 122605479362580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 936856484028383244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893319) (lf 1008913531129298998) (lf 134148203970648) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 900822184887795758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 1098981670956818492) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 1062930883168370708) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280084) (lf 837753097467133968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964805) (lf 138546787516468) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484325) (lf 134155384815708) (lf 16980484325) (lf 16980484325)) (node (lf 3277117) (lf 129755526299716) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 8707755016679445807160) (lf 2617319431)) (node (lf 127555698213000) (lf 1134990677302951960) (lf 127555698213000) (lf 127555698213000)) (node (lf 14430134419) (lf 1044909887320743944) (lf 14430134419) (lf 14430134419)) (node (lf 66528305946681) (lf 6124985642184786214924) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 927831143905607708) (lf 114362363347012) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 1008892084880834588) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861148) (lf 14966882372) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056863) (lf 8707773006888699510796) (lf 1056863) (lf 1056863))) (node (node (lf 48932092846101) (lf 963880284506996808) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 117655261069358) (lf 12685107357) (lf 12685107357)) (node (lf 15638257863) (lf 122608834805830) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 103365502009386) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413179532) (lf 3490037776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 128107132035269) (lf 1008908578629353530) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657386792662171752) (lf 630578720796672008) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260743) (lf 1704024) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133315338245) (lf 89620398407696) (lf 1044936275599786040) (lf 40133315338245)) (node (lf 1941645) (lf 819738702581776408) (lf 1941645) (lf 1941645)) (node (lf 48934106587207) (lf 105012756414476) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 9395961868) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 117658683621422) (lf 945864779573641286) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9150485866255372320796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709957996704) (lf 15570108511) (lf 123709957996704) (lf 123709957996704)) (node (lf 2023663) (lf 1098955282677727244) (lf 2023663) (lf 2023663))) (node (node (lf 720660063086346376) (lf 113260637323342) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1614019) (lf 100063074762804) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028488) (lf 1099000918181838922) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162407) (lf 11946098738) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 119852807651344) (lf 1826977) (lf 1826977)) (node (lf 1053962173398212802) (lf 1008916275210747976) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880275) (lf 9127559176) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 129757942218856) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 9002857878166480322602) (lf 1138821)) (node (lf 794657) (lf 1117012562409111568) (lf 794657) (lf 794657)) (node (lf 12322920488879339945998) (lf 9298276025712291807322) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582645) (lf 846751502910849032) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476770955) (lf 107212584681496) (lf 8707773033276978577468) (lf 11476770955)) (node (lf 133603213631667) (lf 9298122867041077215256) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769417) (lf 891817739512496148) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 828739303424589836) (lf 2072701) (lf 2072701))) (node (node (lf 10268876933) (lf 123158389325876) (lf 127557308317784) (lf 10268876933)) (node (lf 33539064422427) (lf 109955995041838) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892515) (lf 1098983324385181746) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 936849887495389204) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 1117015865977405536) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 1008923970718318644) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 14966030424) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 115461338054716) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 9002857885863061717048) (lf 1409392645)) (node (lf 12282290311) (lf 702645112269930520) (lf 12282290311) (lf 12282290311)) (node (lf 15034097870) (lf 909801897895477256) (lf 15034097870) (lf 15034097870)) (node (lf 16577880247) (lf 8707773004689676255240) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 1008913529116033048) (lf 9003056046445689634876) (lf 10537246859)) (node (lf 64325255864341) (lf 963856087935991836) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126021967331803290) (lf 1062972117538930708) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224719037) (lf 8560172032700990390284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642899) (lf 1135007172595253302) (lf 1062977062656868444) (lf 14429642899)) (node (lf 1548349) (lf 102262098051118) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 114362363404356) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 103365233573926) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 1008889885857349648) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 9298059833138968330294) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211047) (lf 1099008064269221996) (lf 7584211047) (lf 7584211047)) (node (lf 3440961) (lf 13288308806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 8707773031077955321912) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 927825091356950552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361344659) (lf 666609717040283660) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 7748299120674179547148) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971768328) (lf 1008895937198424092) (lf 8707809066472044118084) (lf 1224996691971768328)) (node (lf 11437512781245968695318) (lf 9150404801462079504412) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778319) (lf 13556768842) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1044949472155336716) (lf 974959) (lf 974959))) (node (node (lf 84628054144109948558278664) (lf 109958679560227) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 138551150198940) (lf 119854284357678) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 114362766843978) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 13960036394) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 113254932529168) (lf 778273) (lf 778273)) (node (lf 1044949476249747652) (lf 8265069196502723313736) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1990771) (lf 6936642379230459625480) (lf 1990771) (lf 1990771)) (node (lf 3293515) (lf 16376266868) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205143286557491204) (lf 100066497314832) (lf 7305793462074738245692) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 9297996766251510611992) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 76972190040076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 134149814779916) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 123156241842222) (lf 1044943972181180486) (lf 14161436819)) (node (lf 66524279136309) (lf 8043744272225569259548) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 15839518828) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 93468420816916) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 828750302635262088) (lf 1008923975214694486) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1613893) (lf 963872580610506804) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 13959422044) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 134152364916786) (lf 3326247) (lf 3326247))) (node (node (lf 1826971) (lf 138546787024912) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 1135017065582559304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 747672310840082440) (lf 16309182643) (lf 16309182643)) (node (lf 3211609) (lf 6936804525309719674918) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 828760194145517618) (lf 1138823)) (node (lf 123156108116120) (lf 136347495825424) (lf 123156108116120) (lf 123156108116120)) (node (lf 114912858300559) (lf 1135043453861691504) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 936856483759947784) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 1044949475376562236) (lf 11476885643)) (node (lf 1089973376620322978) (lf 9298140881439586730008) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12691900407449987498056) (lf 114362028294164) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727329366077) (lf 7231970430594467725324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 136347495456820) (lf 129756331606108) (lf 1677910035)) (node (lf 67623924883483) (lf 123151745187886) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990851) (lf 945860937456959544) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 846758099712180244) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025429) (lf 136352529055856) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151111) (lf 1008926169741606964) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 129749620613208) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 129754989428796) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3309941) (lf 882806687940509752) (lf 10000343173)) (node (lf 1368201) (lf 819738698689396760) (lf 1368201) (lf 1368201)) (node (lf 50033618214931) (lf 945860934235734024) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 8707809033486695284744) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973579) (lf 1134996726496591896) (lf 891820484533469252) (lf 1140973579)) (node (lf 93091568025198314593337364) (lf 1116978477548290076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555816989) (lf 14966669354) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131196) (lf 891789697939456012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7896026202252887867526) (lf 981886984287633466) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504349) (lf 1008916274136809518) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 1044942872669577284) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 115459861659686) (lf 3375377) (lf 3375377))) (node (node (lf 103914654638229) (lf 85764994203664) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449731119) (lf 6124949611188743929864) (lf 7449731119) (lf 7449731119)) (node (lf 3547567) (lf 13960298570) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 1044949475108126776) (lf 13355835527)) (node (lf 15771984011) (lf 83570400329752) (lf 15771984011) (lf 15771984011)) (node (lf 16443400341) (lf 1004410478438940684) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554793) (lf 97865930522636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422773267) (lf 1116999920441557020) (lf 1044942872669552708) (lf 3422773267)) (node (lf 135802102669491) (lf 837755300114546716) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 14094426194) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 945832893736435724) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107194376) (lf 1117002669690388552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 175930450870328) (lf 1117015860944044078) (lf 175930450870328) (lf 175930450870328)) (node (lf 1908841) (lf 111063492919370) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 129753781469226) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 7516569616) (lf 188431) (lf 188431)) (node (lf 1044949476249731208) (lf 8265105225299742343240) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7852679219) (lf 101164197019656) (lf 7852679219) (lf 7852679219)) (node (lf 3359055) (lf 129756465823826) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10268778629) (lf 117658683621392) (lf 8560172059089269456956) (lf 10268778629)) (node (lf 11142328842320922066958) (lf 900803495874592792) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804116066455) (lf 1062926485121916940) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 7748380185467472363532) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004465171) (lf 136350381572142) (lf 114362766032970) (lf 29139004465171)) (node (lf 3825639449) (lf 8265123215508996046876) (lf 3825639449) (lf 3825639449)) (node (lf 843811) (lf 91265841168422) (lf 843811) (lf 843811)) (node (lf 8658067553) (lf 107762072190996) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 1117010368419266646) (lf 6107144219) (lf 6107144219)) (node (lf 125907571875973) (lf 1135009369000722484) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117020816129425608) (lf 129757339058284) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260715) (lf 111063023042616) (lf 3260715) (lf 3260715))) (node (node (lf 1564815) (lf 963880277192015888) (lf 1564815) (lf 1564815)) (node (lf 7315628107) (lf 9150548944137946316878) (lf 7315628107) (lf 7315628107)) (node (lf 66528306159669) (lf 6936804508817045258248) (lf 66528306159669) (lf 66528306159669)) (node (lf 3490139) (lf 936852087726637094) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 8707755006783841157158) (lf 155653)) (node (lf 270365) (lf 1135017065582231568) (lf 270365) (lf 270365)) (node (lf 7315431437) (lf 9150593984532266614870) (lf 7315431437) (lf 7315431437)) (node (lf 13724936103172250681396) (lf 828737104401334280) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1138699) (lf 136350381572112) (lf 891816086486958140) (lf 1138699)) (node (lf 63225475784723) (lf 927825093638864920) (lf 63225475784723) (lf 63225475784723)) (node (lf 9076798001593970114710) (lf 9932890132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 6936804511016068513804) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931262867980292) (lf 100066497314868) (lf 1062960569982320714) (lf 10182836931262867980292)) (node (lf 12416639129) (lf 9150593952646429409308) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 1062972119015325738) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 9932832788) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361547) (lf 1117012565295038554) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 109958679560244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 122609640112210) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 127555697705016) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3285391) (lf 114361155420210) (lf 1335443)) (node (lf 1368227) (lf 6715317487938654404632) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125297862) (lf 12818907144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 936857583271591944) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944059559947) (lf 900803493190197272) (lf 1044938474623008828) (lf 15944059559947)) (node (lf 31339638579221) (lf 1134990677303492632) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694811) (lf 81370236518420) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658288700) (lf 8707709956493916209164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838659591) (lf 963870386754863158) (lf 1062964968028864594) (lf 5838659591)) (node (lf 138001260109995) (lf 100063074762798) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 1098983324787834936) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 114359142154260) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 83565970915344) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 1117015860944044084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 127558314950748) (lf 8389533805) (lf 8389533805)) (node (lf 3440955) (lf 13154058308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 882786900221427845) (lf 3539321) (lf 891813887195267128) (lf 882786900221427845)) (node (lf 1908921) (lf 1008889885857529880) (lf 1908921) (lf 1908921)) (node (lf 12470512453668770955282) (lf 74773166784520) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621122665) (lf 1062924286098636808) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 909834882774548548) (lf 13892706443)) (node (lf 65424767508519) (lf 927827290380206108) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321693) (lf 12617244732) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 7748542315054057996300) (lf 1056891) (lf 1056891))) (node (node (lf 18143619751945) (lf 1116999922454822970) (lf 18143619751945) (lf 18143619751945)) (node (lf 8389107741) (lf 1117005965339246638) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 134151559610406) (lf 3522833) (lf 3522833))) (node (node (lf 846764701413228692) (lf 85769423388688) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 128107132035271) (lf 8265105217603160948794) (lf 128107132035271) (lf 128107132035271)) (node (lf 70926084186217) (lf 7453115184498247565320) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162439) (lf 129755928952906) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 100066497421366) (lf 101161244491832) (lf 1122313)) (node (lf 1941675) (lf 7896026202248525037592) (lf 1941675) (lf 1941675)) (node (lf 134154513055892) (lf 122609506287628) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956185273) (lf 111060070252556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403094675) (lf 102265520603182) (lf 114362497564742) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8043681221830785957916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450662432) (lf 778332) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 1098955282677694476) (lf 2056439) (lf 2056439))) (node (node (lf 101715094446217) (lf 963883583041880142) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 900819985864507444) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 1044946171204460618) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473695) (lf 108863597101106) (lf 3473695) (lf 3473695))) (node (node (lf 1319063) (lf 109955995041808) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 981894677446475848) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 13959757832) (lf 16846332147) (lf 16846332147)) (node (lf 3277139) (lf 15570108508) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 6789203553321033809962) (lf 286739)) (node (lf 6509830169) (lf 1135024762163740688) (lf 6509830169) (lf 6509830169)) (node (lf 1495254454881517580) (lf 1008926170815397978) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16712114419) (lf 7453331357280361742344) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033517067) (lf 89620398587928) (lf 7748542341442337062972) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 8265105198911463276568) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882121) (lf 860288693830090772) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 936849886958518284) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 117660831105076) (lf 9003074068540780544074) (lf 10537312403)) (node (lf 136351858475160) (lf 9298275991627431346204) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925351) (lf 97862910935090) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 134150351650836) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 123156241973344) (lf 14698111123) (lf 14698111123)) (node (lf 118211393167559) (lf 113257214492724) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 1098993770618060882) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 108864268189756) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3457393) (lf 846777891189915704) (lf 872488965)) (node (lf 10846928735012479320070) (lf 7895909108658213191704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 882780300131205128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 8707754990291166740488) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957189) (lf 963877532842246168) (lf 1062952873400959036) (lf 1140957189)) (node (lf 64324987412501) (lf 837755296490569756) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126021967331868874) (lf 1044940126843371540) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105067245757) (lf 7748515293456293724172) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282175639) (lf 100066497790006) (lf 1062977062656868440) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 927843783054671918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906709733) (lf 891820484734795844) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 1062930883168403476) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 900803493189845008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 1135043453861691444) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554371817700) (lf 1062977062656868447) (lf 138554371817700) (lf 138554371817700)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 936859785516105784) (lf 4764803079)) (node (lf 1400875) (lf 819738698689445912) (lf 1400875) (lf 1400875)) (node (lf 16309248211) (lf 1062924286098661384) (lf 16309248211) (lf 16309248211)) (node (lf 70926620893241) (lf 6789068428839538032652) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 1224988445433233416) (lf 963877533110681628) (lf 114362363379780) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 85769423585308) (lf 65424633258007) (lf 65424633258007)) (node (lf 794719) (lf 13289119814) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 9002920912068589207564) (lf 1007735) (lf 1007735))) (node (node (lf 48930482233353) (lf 981894675969933379) (lf 48930482233353) (lf 48930482233353)) (node (lf 16980091067) (lf 1117010363385823278) (lf 16980091067) (lf 16980091067)) (node (lf 15638257831) (lf 1044943972181205062) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 107763548586026) (lf 3277077) (lf 3277077))) (node (node (lf 270363) (lf 100059182383120) (lf 270363) (lf 270363)) (node (lf 114912455598217) (lf 9298167921729048674362) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657395039200723052) (lf 8559919828922833928200) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293511) (lf 1704028) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 89620666875920) (lf 1062950674377703480) (lf 40133852274697)) (node (lf 15906349197) (lf 9150404799263056248856) (lf 15906349197) (lf 15906349197)) (node (lf 65426915254355) (lf 76972190007308) (lf 65426915254355) (lf 65426915254355)) (node (lf 1121531563521933496) (lf 9395994636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161207443) (lf 117653516083246) (lf 108857825886278) (lf 14161207443)) (node (lf 1515577) (lf 9298059818845317169180) (lf 1515577) (lf 1515577)) (node (lf 140752589668512) (lf 15571083368) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023647) (lf 8707908114877520871436) (lf 2023647) (lf 2023647))) (node (node (lf 828750302635278484) (lf 1117005970372755534) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630403) (lf 1116992771199516724) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 115462680338514) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 11946131506) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 123151745187856) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 9150593976835685220424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243)) (node (lf 3424599) (lf 134155988795496) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 114360618549290) (lf 1204357)) (node (lf 10805813401) (lf 1135026961187029008) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 1117015860944175200) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114405) (lf 8560136001704948105224) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624254603) (lf 819738698689306648) (lf 945870283574231100) (lf 13624254603)) (node (lf 133602945163411) (lf 8265123213309972791320) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287234073) (lf 891794096455729172) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727732084845) (lf 8560117989505461846028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312389) (lf 10939662388) (lf 129756331606104) (lf 10537312389)) (node (lf 67624059232299) (lf 113254932578350) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990891) (lf 846777891391242296) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 828743701471100948) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 1135030262339436640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 117655261069364) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 127556167467096) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 12617187388) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 7305793459875714990136) (lf 4630618117)) (node (lf 15503646887) (lf 9150287705672744402968) (lf 15503646887) (lf 15503646887)) (node (lf 123159329751240) (lf 1004413776705437704) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577781975) (lf 114358336815112) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246853) (lf 89620399128600) (lf 7453376426261984362564) (lf 10537246853)) (node (lf 64325524299797) (lf 981870486713909276) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956382669815962) (lf 1098983322371915796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 8707745985290935238668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 1099005860212703324) (lf 12282159239)) (node (lf 4094124085) (lf 1116994970222805038) (lf 4094124085) (lf 4094124085)) (node (lf 15906676933) (lf 945863680263340100) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 83570400100368) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259986953) (lf 9150512902146787754038) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211023) (lf 1099008066416705644) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 127556637229126) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 945870283305795640) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 963853888912785432) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 1004384090159480844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643491687329514818043960) (lf 666609716570521612) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 107758314258500) (lf 1204243)) (node (lf 11437512781245968597014) (lf 9297978754052024352796) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843423) (lf 1704127) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 1062963870664851468) (lf 974943) (lf 974943))) (node (node (lf 84628054252200188107210772) (lf 109962102440008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 1117012562409111598) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 122609506795594) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 11409227818) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 117653515911184) (lf 221207) (lf 221207)) (node (lf 936859236700815496) (lf 9150512912042392404040) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986913395) (lf 936830095480487944) (lf 7986913395) (lf 7986913395)) (node (lf 3375437) (lf 14093582418) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10268778631) (lf 102265520603152) (lf 936856487249608764) (lf 10268778631)) (node (lf 1360112928808026126) (lf 7896107267041817853976) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 103367511432038939215052822) (lf 1044940126306500620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 6936723446222775697420) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 123151745310766) (lf 1062958370959097926) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 8265105201110486532124) (lf 3825655833) (lf 3825655833)) (node (lf 942181) (lf 16376127604) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 97866467393556) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 1008923977362178134) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1008908577555300404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 127557309030504) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 103366441533496) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 981884780365135888) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 9298276015816687157320) (lf 6241738821) (lf 6241738821)) (node (lf 9224480056519836713138) (lf 747672311108517896) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277145) (lf 936849888703348774) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 8707691962986127622194) (lf 1204359)) (node (lf 1335331) (lf 138546787516432) (lf 1335331) (lf 1335331)) (node (lf 131405666967751) (lf 630578720997998600) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147479) (lf 882780299661443080) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 837753098071392280) (lf 1062963873886076988) (lf 13624369291)) (node (lf 1089971177395601554) (lf 1008889886931681304) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12691792317210438467608) (lf 114359142178836) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727329235005) (lf 936852085981806604) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910023) (lf 136352529055796) (lf 134154378182748) (lf 1677910023)) (node (lf 11585104750433446281242) (lf 7516618798) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990819) (lf 105015709204536) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 891794096254402580) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 138549404860528) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173319) (lf 119854284357684) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930667) (lf 129757338239064) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 134153036005436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 882806688208945208) (lf 13221568645)) (node (lf 1908903) (lf 837753097467314200) (lf 1908903) (lf 1908903)) (node (lf 63228026183699) (lf 945830694914506760) (lf 63228026183699) (lf 63228026183699)) (node (lf 2039929) (lf 74772965425160) (lf 2039929) (lf 2039929))) (node (node (lf 1140973575) (lf 1135014318682636312) (lf 8560181070686570725444) (lf 1140973575)) (node (lf 11363716799950966136852) (lf 1134992876326207516) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8389369947) (lf 12819251250) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975676) (lf 891789698207891468) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1253401) (lf 1008908582051905594) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 109958679560238) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 1062957271447494724) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 11140792358) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638221) (lf 85765396856848) (lf 103914654638221) (lf 103914654638221)) (node (lf 57730333745161) (lf 1116992771199991862) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943823) (lf 6789032397843495747592) (lf 16040943823) (lf 16040943823)) (node (lf 3178821) (lf 115462277578826) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 1062963873617641528) (lf 11208417415)) (node (lf 129205167022219) (lf 1116976278525083672) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443285653) (lf 891789698409218060) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554745) (lf 101164465455116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570256915) (lf 1134996726765027356) (lf 1062957271447470148) (lf 5570256915)) (node (lf 135802102669479) (lf 9150422815860589019164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 14093639762) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 8707809035685718540300) (lf 2105591) (lf 2105591))) (node (node (lf 84122774184073) (lf 1117002671837872200) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441222253529727008) (lf 1135030259721961518) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 66528037642343) (lf 111057050468426) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 134151828045866) (lf 3473693) (lf 3473693))) (node (node (lf 778263) (lf 136347495284752) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 963880278936961096) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 103363220307976) (lf 7986896947) (lf 7986896947)) (node (lf 3490127) (lf 753752) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110511187370117) (lf 119857706909712) (lf 8707746011679214305340) (lf 110511187370117)) (node (lf 1466419) (lf 9150485864056349065240) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 1062972117002059788) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 747674509863337996) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004497941) (lf 136352529055790) (lf 1062963874825601098) (lf 29139004497941)) (node (lf 8120639541) (lf 981870488190664732) (lf 8120639541) (lf 8120639541)) (node (lf 876611) (lf 122606687322150) (lf 876611) (lf 876611)) (node (lf 1056893) (lf 108861583835156) (lf 1056893) (lf 1056893))) (node (node (lf 6107127827) (lf 1135024764781297750) (lf 6107127827) (lf 6107127827)) (node (lf 15369543813) (lf 927851479636181044) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 115461539430482) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 13960151096) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627507527822) (lf 981894675969933328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241738765) (lf 1117005965339525198) (lf 6241738765) (lf 6241738765)) (node (lf 68727329415221) (lf 7231952413996934955016) (lf 68727329415221) (lf 68727329415221)) (node (lf 3277149) (lf 9002857875967457067046) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 114360350113830) (lf 286725)) (node (lf 6509830173) (lf 981902372551442448) (lf 6509830173) (lf 6509830173)) (node (lf 7315628045) (lf 9298167937122211463254) (lf 7315628045) (lf 7315628045)) (node (lf 13724918087124272316468) (lf 8707691939896383438856) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 2885787659) (lf 138549404860432) (lf 8560181066288524214332) (lf 2885787659)) (node (lf 32439284424723) (lf 9150512885654113337368) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332287348809) (lf 747678908379611156) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315739) (lf 7231952416195958210572) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931263069331460) (lf 102265520603188) (lf 1062960569982353482) (lf 10182836931263069331460)) (node (lf 16711622839) (lf 9298167905236374257692) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 1098983323848310826) (lf 1990885) (lf 1990885)) (node (lf 1056881) (lf 9932865556) (lf 1056881) (lf 1056881))) (node (node (lf 12550643867) (lf 1117012567442522202) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 1117002666804314164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 1044950575089516626) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 129754720993336) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3375473) (lf 7231970454783723536440) (lf 1597587)) (node (lf 1400995) (lf 6862891440528599253016) (lf 1400995) (lf 1400995)) (node (lf 8191291231262545068174) (lf 9127583752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986667575) (lf 891787498916200456) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957195) (lf 927848735823216664) (lf 1062952873400926268) (lf 1140957195)) (node (lf 64325255864371) (lf 9298275989428408090648) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961290) (lf 105013293318164) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 7305793435686459179020) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 127550328897624) (lf 5838921751)) (node (lf 138001260109979) (lf 1116992771199516718) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 103360469073980) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 945837291782946836) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 83566373568528) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 1135030259721961524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 129749620613212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 13154091076) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3187075) (lf 891813887463702584) (lf 1105927)) (node (lf 1908873) (lf 83570400280600) (lf 1908873) (lf 1908873)) (node (lf 14698602707) (lf 122604674056200) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077785) (lf 8707908112678497615880) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706439) (lf 900809546141335580) (lf 909834883042984004) (lf 13892706439)) (node (lf 65424767508503) (lf 963856087936040988) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057693) (lf 13154902084) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 909804096448970764) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 1135009371618508858) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 1135020364117164078) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 108858027212870) (lf 16040927463) (lf 16040927463)) (node (lf 3391763) (lf 97867943788586) (lf 3391763) (lf 3391763))) (node (node (lf 846764701413228684) (lf 1116978477548142608) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 114912455614601) (lf 9150548933142830039098) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577380161132323242088) (lf 7748263089678137262088) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211591) (lf 134153975529546) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13745036271623) (lf 109962102112323) (lf 1044936275599753272) (lf 13745036271623)) (node (lf 1548429) (lf 8043600154838469885976) (lf 1548429) (lf 1548429)) (node (lf 16376168596) (lf 945832893937762316) (lf 16376168596) (lf 16376168596)) (node (lf 1153058410315284712) (lf 13959790604) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013707411) (lf 109962102112302) (lf 114362497597510) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8265042150715703230492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345375905) (lf 1826908) (lf 141302345375905) (lf 141302345375905)) (node (lf 2056431) (lf 1044912086343974924) (lf 2056431) (lf 2056431))) (node (node (lf 101715631349897) (lf 981897979403911246) (lf 101715631349897) (lf 101715631349897)) (node (lf 614467) (lf 981884780365135924) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 1044957722653294666) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490079) (lf 111062620389426) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 113254932578320) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 9150566955237920948296) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662547) (lf 115457848393736) (lf 16443662547) (lf 16443662547)) (node (lf 3293523) (lf 15838576732) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 6936804527508742930474) (lf 77978150488493595035746308)) (node (lf 270353) (lf 1008926169741606928) (lf 270353) (lf 270353)) (node (lf 1495254456089477132) (lf 9150593986731289870426) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16980549875) (lf 936852085713371144) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 107212584632344) (lf 909830484728037436) (lf 9597722763)) (node (lf 92487031319406406267060242) (lf 963853890657894424) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106505241) (lf 828743701672427540) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846119099) (lf 7748461250260765179916) (lf 16846119099) (lf 16846119099))) (node (node (lf 86321931657349) (lf 119859854393396) (lf 115462680313938) (lf 86321931657349)) (node (lf 1531963) (lf 100059182432302) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 1044940128856637490) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 747678908178284564) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627467) (lf 123158389456992) (lf 12550627467) (lf 12550627467)) (node (lf 127007486189767) (lf 1117005965339246644) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 12818546776) (lf 16040943819) (lf 16040943819)) (node (lf 3375413) (lf 111063291478076) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 8560136028093227171896) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8043483061248158040088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085573321) (lf 891817738707189768) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130743) (lf 909801897425715208) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946296333) (lf 981891931351760920) (lf 1098981670956793916) (lf 1946296333)) (node (lf 33538930286613) (lf 900805692213280796) (lf 33538930286613) (lf 33538930286613)) (node (lf 999919527894007962) (lf 1044916484390510612) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067180221) (lf 882782498684698636) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429659287) (lf 1116992774085738550) (lf 1099005860212703320) (lf 14429659287)) (node (lf 9224227824150619963546) (lf 963872580610506798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 909834883244310596) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 93469628776486) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 963853888912556048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 900819988549009462) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1062977070374420584) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 13960265798) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 909828285704781880) (lf 4765048839)) (node (lf 58827831894059) (lf 837753097467363352) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569875) (lf 1098983321566609416) (lf 14698569875) (lf 14698569875)) (node (lf 66527500640313) (lf 7305577262904345001996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 1044949475913433156) (lf 1224996691971784716)) (node (lf 65424633159703) (lf 1116978477548339228) (lf 65424633159703) (lf 65424633159703)) (node (lf 778331) (lf 13288333382) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 114358605250572) (lf 1007727) (lf 1007727))) (node (node (lf 48932092846089) (lf 1008916278633300040) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021021) (lf 1135024762163740718) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 1062958370959122502) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 108863060230186) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 102258474074128) (lf 270359) (lf 270359)) (node (lf 128106595131529) (lf 1135009369001164858) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723048) (lf 8707493781512778776584) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342663) (lf 15570960488) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 10939121680) (lf 1098979471933538360) (lf 79791760533807327459983364)) (node (lf 129754989936780) (lf 8264979098121896673304) (lf 129754989936780) (lf 129754989936780)) (node (lf 48934106587159) (lf 122604942458892) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 127552744914956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013756563) (lf 119857706909742) (lf 1044943972181147718) (lf 12013756563)) (node (lf 3825655861) (lf 8265069172313467502620) (lf 3825655861) (lf 3825655861)) (node (lf 1153045214564843680) (lf 15839256684) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023615) (lf 9003056020057410568204) (lf 2023615) (lf 2023615))) (node (node (lf 828746454143238280) (lf 1135020366734786638) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 1135007169977434164) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 13959422040) (lf 16712016103) (lf 16712016103)) (node (lf 3227943) (lf 127555295051826) (lf 3227943) (lf 3227943))) (node (node (lf 1269903) (lf 7516618768) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 9298167929425630068808) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315731) (lf 129751499767816) (lf 16846315731) (lf 16846315731)) (node (lf 3490135) (lf 134156257230956) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 6936804531906789441586) (lf 1335429)) (node (lf 15100813469) (lf 1117015860944044048) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300615) (lf 1135030259722092640) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549861) (lf 7305793433487435923464) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 819744752580083736) (lf 114361826476092) (lf 11476787339)) (node (lf 133603213598867) (lf 981868289167409176) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769369) (lf 909808494965243924) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889558125) (lf 8707691942095406694412) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 702645114753925252) (lf 136347495333923) (lf 134154378182744) (lf 702645114753925252)) (node (lf 32439015923739) (lf 117653515960366) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 891817741928415288) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 8707691946493453205524) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 127007083520135) (lf 1117010363385823284) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772246187) (lf 127550328922200) (lf 15772246187) (lf 15772246187)) (node (lf 3408183) (lf 12617220156) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3195253) (lf 7453367412465659838520) (lf 4630683653)) (node (lf 1035927981061849222) (lf 9297861658262689251352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15034097864) (lf 114362028195848) (lf 15034097864) (lf 15034097864)) (node (lf 16577781943) (lf 1044949471886901256) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771370446980) (lf 1116982327987077144) (lf 936857587298123844) (lf 85771370446980)) (node (lf 11363464596172608782356) (lf 1008892084880785436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510321755) (lf 12819152934) (lf 6510321755) (lf 6510321755)) (node (lf 139104664527037) (lf 7453376395475658784780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 1099008059235991644) (lf 14429642887)) (node (lf 4094124061) (lf 1135009369000722478) (lf 4094124061) (lf 4094124061)) (node (lf 16443547845) (lf 107758515585092) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 108862791794726) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 1116976278524854288) (lf 103914386186381) (lf 103914386186381)) (node (lf 57730333745221) (lf 8265105215404137693238) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 129755660517446) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 114361558040632) (lf 13355786375)) (node (lf 12550758539) (lf 981868287690702872) (lf 12550758539) (lf 12550758539)) (node (lf 16443400389) (lf 12818939916) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445145505848) (lf 666609716838957068) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422724115) (lf 89620667564060) (lf 1044942872669519940) (lf 3422724115)) (node (lf 101717107957927) (lf 7379535384781250838556) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 1704031) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 1098992667683880972) (lf 909407) (lf 909407))) (node (node (lf 84628054252196339615170568) (lf 109958679560259) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564855) (lf 1135026961187029038) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 945866985240674378) (lf 15503777959) (lf 15503777959)) (node (lf 3244315) (lf 11409260586) (lf 3244315) (lf 3244315))) (node (node (lf 221199) (lf 119852807602192) (lf 221199) (lf 221199)) (node (lf 1044945627757707400) (lf 9298086864632337252424) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255348851) (lf 91268592222216) (lf 8255348851) (lf 8255348851)) (node (lf 3391821) (lf 14093615186) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110511187370119) (lf 109962102112272) (lf 882808886963765308) (lf 110511187370119)) (node (lf 1360147563759878158) (lf 8043681219631762702360) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 135804116164807) (lf 1044912086343999500) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 7305658327697637818380) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 123158389325870) (lf 8707908146763358076998) (lf 1220629)) (node (lf 8120639543) (lf 963856089681149980) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 16375513183) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 101165002326036) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 117658683834454) (lf 1946378259) (lf 1946378259)) (node (lf 15369576645) (lf 102262098051124) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 127557308317791) (lf 15638241481) (lf 15638241481)) (node (lf 3195179) (lf 107764488110136) (lf 3195179) (lf 3195179))) (node (node (lf 1564823) (lf 1116992771199516688) (lf 1564823) (lf 1564823)) (node (lf 7315480645) (lf 8043744299713359953998) (lf 7315480645) (lf 7315480645)) (node (lf 2007157) (lf 8707610875103090622472) (lf 2007157) (lf 2007157)) (node (lf 3359067) (lf 7305757421183091310630) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 9002839868166017318962) (lf 1335431)) (node (lf 319523) (lf 1135043453861691408) (lf 319523) (lf 319523)) (node (lf 114912858267791) (lf 1004379691844468744) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147447) (lf 882780299929878536) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 878304192119652376) (lf 1098992670905106492) (lf 13624500363)) (node (lf 1089973376418857106) (lf 9150593950447406153752) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12691900403601495359512) (lf 945860935041040404) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 68726792364093) (lf 846753701665669132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 138549404860468) (lf 1099005866386817128) (lf 3691192343)) (node (lf 103916399648923) (lf 136347495333934) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 1044940129259290680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 909808494763917332) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 138551552344176) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 1117012562409111604) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194667) (lf 134153237332056) (lf 7584194667) (lf 7584194667)) (node (lf 3178809) (lf 108864805060676) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 8560172056890246201400) (lf 10000375941)) (node (lf 12416508041) (lf 900803493190025240) (lf 12416508041) (lf 12416508041)) (node (lf 12470512453668972421186) (lf 105012487979016) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440393833) (lf 1044909887320686600) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154255887) (lf 89620667023388) (lf 8707755023276515573828) (lf 3154255887)) (node (lf 1499191) (lf 819740897712701468) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 11946156082) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606910140) (lf 8560181039900245147660) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 13745439023113) (lf 1008913531397734458) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 1117002666804314158) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1062972120760156228) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 11140825126) (lf 3440913) (lf 3440913))) (node (node (lf 103914386137229) (lf 900805692213133328) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455614661) (lf 9298276005921082507318) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 6936606350433440595976) (lf 16040911055) (lf 16040911055)) (node (lf 3195205) (lf 13556711498) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 1098992670636671032) (lf 13355901063)) (node (lf 1053944578863022218) (lf 1134990677303001112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376283332) (lf 1004411577950584844) (lf 16376283332) (lf 16376283332)) (node (lf 136905775456441) (lf 103363488743436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 8707908145663846449220) (lf 5570453523)) (node (lf 100617327796375) (lf 9297996768450533867548) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555800609) (lf 1564760) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105583) (lf 76971988680716) (lf 2105583) (lf 2105583))) (node (node (lf 101715094462613) (lf 1135017065582231587) (lf 101715094462613) (lf 101715094462613)) (node (lf 175930450870304) (lf 136347495825454) (lf 175930450870304) (lf 175930450870304)) (node (lf 66528037642341) (lf 122609103208522) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 101167015591986) (lf 3490077) (lf 3490077))) (node (node (lf 778255) (lf 138546786975760) (lf 778255) (lf 778255)) (node (lf 6107553867) (lf 9150548940839411433544) (lf 6107553867) (lf 6107553867)) (node (lf 8255332403) (lf 107761266884616) (lf 8255332403) (lf 8255332403)) (node (lf 3162451) (lf 15570108504) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13490004101) (lf 119859854393360) (lf 7453376421863937851452) (lf 13490004101)) (node (lf 32439284441139) (lf 9298059816646293913624) (lf 32439284441139) (lf 32439284441139)) (node (lf 999917328870719638) (lf 1098983321835044876) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 7305676342096147333132) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182728842672787832836) (lf 138546786975779) (lf 945866978596896842) (lf 10182728842672787832836)) (node (lf 66524279119897) (lf 9150566931048665137180) (lf 66524279119897) (lf 66524279119897)) (node (lf 942115) (lf 1062940778773078054) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 111060607123476) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 1026930679425286276) (lf 963880277192015924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 115455096979538) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 115461069619256) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 1008916274136809488) (lf 1318945) (lf 1318945)) (node (lf 7315480589) (lf 8265123247394833252438) (lf 7315480589) (lf 7315480589)) (node (lf 68727597867061) (lf 7305739390291907379208) (lf 68727597867061) (lf 68727597867061)) (node (lf 3318163) (lf 936856485773213734) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9144738aaf147e06e40598773a2b605c23aec23d1e691cb60dc91408e5708a48a9442989b610a2393c7270ee5001e00480070002151411783870e471dc434bc7ff0f99191605f806b018200c4016802f1c9239843228e59231200b43c58e6722f2140c291802d0d2e1c5473586470fca1a6473646458f161504279876b0ee21c5439188190f9a461c8be463f90ae209a2d3c8290eed14f68b984f28a771c543e244f3800e00042a0822e881f1f140efc8471031000e05f80c103ae0744018802d005e00ac00480070006065c39581df016e024c04a84f30a761614129877d0e461f4c1f084bf0352103c3ae882f0fb114ee1358fc489e709ac7ad444584d63f820efd19506d61cac2228197017e01ac060802f005602dc049809503be09447808ef31e1a462c29b877706fe1c641df87c7230e3bf2128c45d1f8e0fec7f441df8e56065c01580b701260254128802f03be3bfc1fd8f0684a316042bf8f5083bf1cac0cb802b016e025404980bf000e000c0ef87150eea094c7a883fb1ead077e128869b088a148c0358819106a13cc3958197005602dc0498445017e001c001864703be094c7aa41df888a148c015872b032e094434d88230b4e157405b8095232a01ac0eb81d1005a00bc00480070ef21c7440981df0a0221542ec872d0eb206a41fd84591f7909463958197005602dc049844504a202fc03581d703a200b401781a70eb21cb442a853d0b02462c29d85d7908e1dd229ec2671e9514ee00380030a7a19240ef88130e3a1de41298f4904723cba0efc8231032148c31f81df0b4e159429d916683bf18fc322852303be002400385c30aba1b642eb8500a32b1cac0189195232f09ac7d55195832e1cac018802b232702dc04a91919f420fec7d3472b888a01ac0608031005a00bc0158009000239247308e6706d61cac738853506fe0efc22e8e631cd639cc29f83870c8e14948c7c7cd0ace1c8c40f472b805a00c4730802f1c92111403580c10e5645e48c4c45d1ce545e60168e670a4600b40188e6106d600ac004800106fe0efc7318e6b1cda14fc1c386470d324622395c02d0062398429b8e730a06111429182511cb2399c017806b01821a5c38a872b0d3645e43f2472b83ae07440d3918f0ec214f439588608d2f00b40188e6106d61f148c38e6300c20efc1d184171cca0fec736453d8a46077c40c87e50ace1a5c34a853b0a7a1b628c7c649047239728c6c6470d3a14948c4d1890f89462e00380030b02094a8c4c7150fcb206441a84f28e3f1c7c3f25187801200048c0c53f070d206e2b387898e32206a279c56709f2180a222c0bf00561e2c8c084450f1213ca8c2c531230511163c58197005e00ac003800322ea45ec8c18f0104d63f442c082530ef21c743f18009000a116422e8fcd1f923f4c2ec84bf088945d63c5802b0a6214d48ba518184a200c479a823d1f5120a638c87c684a3065c05f806b018200c4017802b0012001c000825110521504117876b0ee21c5439188190f9a0e1c8be8583016e024c779826b1eb6148c22e8567016e024c7ae917f8c8e3d528bec031005a00ac7308e671cc60dac1df837f0a4214dc2b38e7322f3191c7354829806200ac3c584f30b061e2629891830e53098c7a9458384c63d32279c2631eb110363b688490f11094605f806b006200b40038003000209442a0822f0ed61db438a871910321ddc12984f30b02160c2c285650ace1bfc2e688290e521f5c2064251832e02fc035802b000e000c00082510f1645f48bd917906d6460c1358fd10b02094c3bb87190eda08bc2a28faf07820dfa8bcc031000e000c0008fa322f209ac7d5858104a61ddc38c876d045e15147cf83c506822c4a8bec031005e001c00180010a0e142c8bd85310a5a3d8c77d8fab01ce160412987770e321db411682bf053945ee015826b22eb3fac05b809522e33f0c1fd8fe48f1700c4016802b22e2398473391831cdd13de424876c84a302fc03580c1006200ac00480070006000427b822f0eda1dc438c87230eee1f341288387062245d48bb91790a62460c1338f9089ef00c4017802b000e0014001800109ee13e42a282530eee1de438c871d0eda1e2c11682c122ea45ec188828d055645f48bf918123063c0422e8fd2a3070dac1e5837ea30309147bb517f8a5e14c47d6517d9f523c2422e8feca2f745dc13382451ee945e61338f8aa2ef099c7cc5175806200b401591711cc2399c7378e6306d60f141bf51738eda21243bb51719cc214c4737516f908e1daa3cfc76b108e1e7a8b6c78b22d720f43bc51698a82159a8b3c1df0d2e1a5436c516581a6458e4039161905e1d028afc133026e00a28aec135026200a28adc12b025200a28acc683031212c28abc0bf01a14556073829c94db0bf417782fb14d9454e07385e9053945460f281ed038d452e0c2818907e142b60f381ef038d3a968a58ea5080642b28a5c40508023a82713c3ad07760edc7135149844a143c1498236a28b45148a59148a29f3df47c882a31ed1452e8a58f9ca29b1b8c36d8257065d45168a282b105463dca8a5c2a71ec145268a28f74a28f039c014851b053d45167c482ab1ebd450e02c914180ba07f289fc305025a05ba89ed13d227e00b4724513f9ba244f601780331b7144ee89d8ee3080644a289dc40508023b7a89cc21306b9) (ReplayFast.packedGroup 6 0x5aa8ecc03706e9475e4098374a3ab143c30c47ef90161fba3ccc8410f3146de0c381c09077035c8db474f8e9e20ea8e9c21902e147460c884eea39f015403083d6a39b01842ab83a6a39708a4342867f05410dd61b18374a3930d5c317812d05cd45360c7914ca38f1a0c35e51c5825e46ca8e1c205066e05e40d551c1840e20340d587618f761d828dfc6850655139626684e4a37b0d5c09682e2a377201441fc841107d46e636e86e50d7146de1b180370206204c1ba51b5830a02cc0e051b389b218d41c98482a3630f5c1ed8417074d46be1b785970a3d13b626a82190e1a13b2196c355065946b60f181ed02d146ae10c84ec8eff1eb43bf51a9a34e08540f681c48aab15542a886f28517088c14551a7842a05a28d2c6850659468e29f804d0ace01cc3c0c81f0e6b1ffc39a463f8c7e1e0240bc0bf04f117762a185dd059614041188727102d0cbe1aa832ea3430d54342832ea33f061c0e347398dee17fc35240b1810e16040588739233546762938566893f11ac24f519b8442021c12a50d787b60f5c20e83a6a173466c86b83b52171466e1dd83af21dd3ba624c8bda9d931244245848f17d93ad675a814f0292393275ace91028e3952754cea91d6a3ac41fb8ee89d6b3aa476483f51d693b2e1dd852706e93b261fd8ea99d963b242008ea88e73175c39c519994da466417a830116d946665368a5d05ee29328cbc6e5232b1b6c33751938df21a928c7c12f090146361aa85e50bd20cc28c5c3fd07f243728c4c1e303da05aa8c3c3550bca17a419551838442023412a517f8bce11828bec1e303da05c23a7c7ff0e9d45ee29986b70c31204e3e187518f5a1d423bcc4010806373a3a0c2110e0a13342db80bf061e20044038857105e1d8c3c088550e8220b48bc8279019e03442e685cf049a15040258087005a160429182550efa1de43ff883d0e42204c3b7800f0a0208c4091862303c21b640ba8673065d45e62db80bf04ed45de37e835ca2eb133438284e28e5b02cc39680590051459e676870b0de519961b684db09b20e9a32fc65f0cca1bca8a9c149020505ce28f860b0b5905be0b781e502e545060798454a1fb1ca43df50d1a196100488842958052457414a82e69f7b02541f64f5b831206141f64f578f5e3d4642b87808353133427181a91e9f200c3adc84f0eb53cd609781709e071c1426685b5082a3b562e78cf38c7e1f6a676c6810cfe147a66cc09507dd210e66c90d11086430266cccd907f20fdc76a4cd9a1fa10147614ccb83ae033a65dc6830d7d210e1ff83f71d55208e04a83f090131a1c22684b08fc70d4436047d98fb243442018ed48fb310042038eaa8fa73b4488d840521991f3626682130f16138c3e3c7b70f8b202c404478b84260d823bac67d02fe0c723b6c4d509d91dae26b83550d1e1bca3aec04306fd1d3630986bc839717cc079829c839307240f181ca8e63151402783888e5321243984671807202da336c6710dba19b238ec53b0f791c6631c813905cd1c56048801b0026023c04186c382c205740fe410581b20412322c639027212022d3c8250e99160e32d86610de514f6020837e89e71d54405884289df1a0c258446989aa13ba035c36f00d509461288163022d094600381fd02be045a035c597013e0fba004c68d0655001e07280e303f9000e05c802b018201ac05f8003000e094429e836b00120dfc135802b0b0600bc7e88f0b077e117413384451f6e3fbc7f384f31f350026015858306d600bc29085350a6e3f446798f0b19de3fbc222864708d23d0c39687cd00123eda2c1c26b0b05128e2518a9a8b07160c7e891831fd5160e29885351fd514f61288031232d13ce8c6918688d3150427981df8ace077c3b54251806200b4017802b0f1639247308e671ce20dac29a837f08ba0efc7398e6b1cc6149432380098a7e463c8c34007800602fc0358069018202e4017802b0012001432286c30b060dac0038f0104a2098c0598ef323161ddc3bc87190e3a1db43e387e309e6461c7788efd044a01841df855700520dfc1d28537089611a47868f030bb2110a128c02f04c63bcc3e6918b0b4e3bf2003c6c30b060dac0158251000e336466a87290e5a462c29e8f38800f11741b58007077e044451f400784c606fc0158715230e001c3e387d30e321ddc8c58cbb19721cb238ac5231f723ec47a78f8d0c8e462c34d85d70fc9094601580b70126025412887c50e52099c8c58f910eea1c543ae8fca8f8b148c3e687d90a7e461c3e287c70e2a1c6440c87770ace462c8bf47d99f623d3c133918b1f1a1dd4423875c8fa73cbc79b918b0b4f169c8c347cd877e2aba2c1c031005e3bec6638ccb0056160c8c587770e321db43e384f3230e3cd47cf836d0e5a464a3aec5230d36191c3f246c3805e00ac3ae86c31e02461478446c38eba0dac01587cd0fa61f648c186c28fb300ac6768ce91e821cb48bd47d386d600ac2988ced19d23d048ba872d836606e405981fd01c61cb23e6c02b08ba0dac00387cd06fe1f4c7e783c11f5d1f4e8c183bf1f691f361b5859b0056142c2988fed22ee3f3c6768ce922f63ed4199869b036606e405983bf0d8207f48ad8a7e8d8708f479c46c18d821b6c361475d80623e8c7d487cd0eb91cb611280b7005206cc39647cd806200bc77d80650056001c7cf836d078a)) (q (ReplayFast.packedGroup 6 0x2b3e93889f1159e02bc1018b87175249cc26484bf175a2e7c38686830d7e166c58f870724e949ce9389279175a1c345d489f1159e02bc1018b87163e02fc067873d0eb61c1c939927516f2166c34286bea4f71c343b65279975227c456780af04061be493bc5a5163e49d605f85b710b149ce0bc83370359487e1a2921ea4e327c45678ba517521314057820323ce201c8b080cf017e2c7a937c0bf019d49b626386fb09c549ae34292698e1a1afa922c3452489499e35f8683173d49961269178a4c71bf4930c35f24bf1a9c92ec8390f61496e3ed841307ba0f7c5cf92598d06486a084c10f021200a292bc44f00512e1e4f88b8706a2083c1998ba9240a2eb42d287b5105a1be492ac5cd0b6e2c7a929c06d01a1491e088816ea413084c8fd51eda3da17325c3cba913e22b3c9239209174a1c341998b8709d148269048acea4a3075c91a524f80da1254069916309c949367a8873aa49719f41ef84aaa493457417451eb818610525c3d20b0f6e1d0c383820523d602bc91a80c1171e10bc5c3806d23562972923cbad159e2c7c5d48333245f16dc37e85a5245d491610284c723f5490e34784b4a48305dc0d5523f85d22db291ec12d05cd47de2da91f6a477030420a83b50b9d48e605f9234a46f00fc05b523586be480406752338d12062c14b8330a46316dc917d20b245b47bc2e6522b8b4a1be4264817b0cf20f7c3539211095548a635387618ec2214a913c17f095548960f381f502d5488e09682e8a317462c2714ccb999606b2910c12102b1487e37e835ea43b085c234521b831212ca90cc4470959485e2da8412a42b155c1d2521382f6130433c84aaa4231eb4428520f842a04440e1520d83b605422e8c1930d1e12ca2e5c5d10d92172a905c205240948261999207840e13148fd52058e0e0d7a901c6a70d9e1732900c7430f6d47fe26c844722b147f6384835e8e931c4c3a48102a3f71c241af91f98f8e138a8fbc0c1082547d68b080d0a3e720b42e751f1835a3d3c27151ef8f7220ca8f6d1db09c91d563aa87b6a3d702bc06951e989c6476e3e28830a36316ec13c51a383ea05c28c5c6a7230320e44015165a3ce454e8b180d0a28f00a4085816c9d9706245cf486180a2014c0fe485f8e421d8a42ed16523cd216e0f0880e90b3033c2e687458e8a20ca42bc21523b521561c68482909f04e431c864508920bac079829e909b03cc2f9829e909320e435448478d4a14a4353474186aa1d02396c03f0e5921061b791b0852b0d5c14a41738a6605ca2eec21f0bb920f61da91a28353081c0d447e58a4a1f923ecc02f22a51f4e3ec87d2905f08a48a3480b87fe462a3ffc0311d951fee1b291808e9b1c2c3a6425584420952129c22104a50f861b383e08f77083c8ab44e3899a138a1c1c36507050e261b283888463087c118422f843e08ba116c21f04590a3e111828e851b088c146444386d2110a1c2c36507090e1e1b2838687170d941c5443f86d210fa220c369088112ae26784aa8827134c20944a7899e129a3a3c7bb0e8d1ee63dd87b88f531eec3d4479d8f761e723c3c7bb0f0d1d163dd874483c3202c0f0475f90161d7a3eec80b0fb91eb640587fa8e87202c3a1475590161d52007c7ad001d1cde3d687368e431ffc39047e78ffe1f9a416c82f10591e0e41787828f2721043c947ed90821fb2070c84f01c120e6427884c8ff3213c3fc47d7909e1f5a3d1c84f0f451e4642787908ecf215c3b3472590ae1c923fbc8570fed1fae42b87ea8fb7215c3ed47a190ae1e823cac8570f29209641288388ffb20943fe47f5904a1fd23d5c8250f55060641e81808fa320f43e847f390921fca3b2c8470ec91c4e42387128fbf211c3ef46d990ba1b6240ac8610db1204642c86d8901f217c36c476990b61b623b3c8550db1140640885008ecb203c2804763902a14020f0c76703c11d5e3b281e08e8f1da40f047258ec607820c0c757030103863a380e0801f1c9400747218e42003a38dc71b001d1c5e38b800e8e271c4c00744a9899e12a2239c4d108e511c6268847088eb134423a441589a61052270c4cd09c1474626b91d0a37f0d548df44ef89ae13ba8d5c4d52355463e26c918ea35f089c8d751a586aa46928f3c21122e91e2e384878aa30716148c14f5b86de3d6a7dec36f1f7945062f9914090470dbc41151e5842e1db266cc36f19b11cc61b287308ebb0dac3ae453d86d614f2404c4d7101100261aa8008885b136c216437f86d60dfa256c4d709590fce1b783f287db0dbc1f643eb86de0faa8aac22922a9109e26d8426884b136c212442b89b610aa172c35705c90ba61ab82e885d70d5c175433186aa0cc2195c35506550ca61aa8328846f089411b429984520a6214ec229053911561b88454874b0db41d2448589b21212241c4d90905120626c848085c70d5c17142e786ae0b9a150c22905410a6e114829a853f08a414f425f844e097a1d3c36d074d0e8e1b683a2873f0db41cf43a186da0e821f7c36f07dd0fc61b783f088fb136423e447f89b211fa25ac4d7096912c626b84b0895f135c25744b389ae12ca8a5c36f229513ae26a84ea89d3135427451cd86da47328e4c3092391191626c8644839708a40e5471986ae1c628c2c0412309478e2978618a3c3052478351df900a1d4e4208752a3bb075c0d351db8222) (q (ReplayFast.packedGroup 6 0x1b8c0f486ef26ba05ac3338ce919be33d41de81490c8e29f29aec6e903e2115c258535b86ae36c62ab8061046d34966928db11b3e19246ca4db18c9e192c6d84d259a3a347c3238d24a6b30d5c1f583ed0a1a006c11b53578b16208a9aac53107961d729a9c08326a3006c05b534f829e01ca9a6c53f07054d2e02b83a4a693191c303534786aa0d5c07985f305414d162c585ac879f0f3c9a1c03d06fd4d062f4829a96f70cdc5bd533f8b02466a99ec3b906e92b06560833915a14cee31e830ca6730ed429f804d071146761d6853f23394cde2a583a4a66b178406f8442a667295c25c8a5ea6631b8c377866ea65f2d9417a8a50a65b1b8c377866aa65716dc2e64473892211ca994c34322ed4c9e33d8766a64b0d0c19c8b70a6470ce4093862704fe0bbc169917726431e543d7531f8e0e48d61079234a50317c4940531d8cf61a9a98dc0af040606b298cc5370a794c5e3b693158dba120a989c5b70b9d4c462c685aca50b030c942530f825e05aa986c1930d1e12c2985c70b0c2619aa984c70f0cd54c1e38791e4a60b48041b0530382f219ec18e5301869a468297fc63705d54bf6387876ca5f7084427244738242187423951818f462042354d1810d5148a619f9228a5f3125c2458c0aa5df0be408f8ee98c3e0b52764cec9153e29e42468a8c9d933b247748c04a5d74bac97752f7892a124c51a52f58346069472a52f3a5e64bd42448be709722fd297acae3098e2f82979c493090e300425c8c0aa5d71254975448582721212978c4b9146d462e33c918aa5df4bb45ef849714e94bb6244848b14f94bae249848715214ba630e8652a20f060c0e050c79d52202c8638405220d03c607880ed03f94b9e2448a2ca5cb441477183f921b12c0626184c5096e2c02971c44708f944ee26184c5146d435689d90d4a5c3082c1a186fd05f60d7296fc6fd0cf212f493052dd86aa061c0fe5149830e0cba5b6d14916d94a560939294a5b715ec12552d9a5564512933c34f24cd47f610991fca5af19f491352d5830e4692969c2ef13ed4b4610b919ea59f083c8bc87071ea21ebc1b052cd84061be405792989997080c3a1875f19954b2e8b180cea593049c31381e10f360b4a963c10b022600a2949d293019d4b162238480a56f4adc0c68298a58714cc30c52c1809608c295fc06d02b14ade0e592b705354af607e8201035549b6103926ca57719e4353525ba4b606aa95cc4c309922c1295bc5f109614ad601d8082a56704c417152b185c618cc14f52af830604340e1477584fe1dd2956c27f06394aae0738298a55304e424152a7825e120a952c0c1017e2d128c5c6fb23154a8e1b8836f095d4a862458c00a52f061c0e252958c4e0b4a8a3d14702e205bc089915aa28f01d403d915b228d4a2e0419283803a045a93bc06501a1496e3af87a6a45305e433d92290359495e025854110bd490609788549d971e242804bad888e19125d4c25500962e96390877c973f03ec9204b8f8f121efa5c3c6e90d7d2de610b84ea963f1a3412c832e959f0d549414a5d8ea61ecc1b049f18e1a13a2237c7ad02f619e40f0846f09512476096816c9237117436049198312071a48bc25725290e765d48b1f12362eb448b826b170e27c4567820f016a028c0598a5d252e2e943608709123a246405f85b724de496c39d91610e862e3c7a888071062136c13c84e30b9e08ac25b92570ab62e7c36e86db0dbe183c30b818922b212cc1f1851f089e15641ce802892372ea437e8917014627c41079276922f2ea45c38acf14ba27c45bc9151252e2e9458f891b122e07ac7654b79975a2de45d452718f5a12aa5bcc9f1041e2b3c5c39271174a085c945919f16f149c69388acea53f0d7c0d6929d8ebe1eda94dc0c1019d4a662d29274a52f1c3490e5295852200a2948c183030a00a2765cb87096e3b2a52ec9f1041e2ea43838a5d163d2db616f829c94bb2ea45678a5d13e22db49485293a2c21d5a5b6c5b7017e2e1c48e8919014602d4059826b10b2033c2d2873b22c22eb47a887b50e1a32ec35f881706c22e7c372867304560bb42678767058a49245b6529194ba2b3c10b8ba9170e467c5bc928b24f62eb292dc859019e169439d925b1759499e0c391a0a4af2e1c26184b724ce2eb292ac215022205b291fc6dd05d12e5e0c1810d0389297692a8bad174a2ea438289f104222b3c48e8919163e02fc2db8433086e136c48d80a3016a02cc067873b22c21d0c7a888070f6a20c440b91e70f16173c11584b705da156c5cf824b22b201e492b491b8b6e1c141088b870392454448b84b7173e04448ac8a5d08b6111c3608b970b36122c8f649178b6e1c1410884cd170e246c48b91e70f9a47ec400874105da3d445bc9179102e0c5411587670c360b1491f528f8dba1b9435f527384be09ba92acba517521c144f884c30b4a479c403882d24a949c65d4870513e208445c3891b122e2c7c939927109ca20343a087b916f20ce48fe527384222e1c48d891723ce47ec3a09272a51b1bf419c9234a5171c1c5c385a50cf60ce493084bd1d954a2631886f2a50f0f7c942c5bb08254a0e344832d250317b4379527f8f6e1f14272527d8b2a097a93cc68d065d49ce19c8b78a4e32e1c8a892710972078c10a8b9f14ba122c5cb844709621b942405271970e12e4765cecb038d) (ReplayFast.packedGroup 6 0x227265bc3c50af532d628785070af532b601c9352994f13442214ca38a5a15ea64fc35506ae4aaa64dc2f7060228ea649c015003a020a646c015004202da644c3b518a131ae32785668acb14fc2b24047996e08f40234bb98a2a097a548c0d701b232f49a38cda8ec71a5c3b149598a7608fe3de8374808f011c11f8ce90a4e331a454c50d0b5908fe65b8047047d13ce279815490774cac31f8816847f22a45dc86e30dde31ac41d89590cde331c0fb81e9047e2a440b5495991522ee46638c6b26b6333467483ad12b208fc5488c251906337c1eb814914a125664548bb918d64cc441dc357107646641868cc090772ee41ce935b199a331c67483ad12b232f409e883b19062a44660864f19bd31ae6748cf518d60e743238cde98d71b8c37782390cd131460268072985f19241ce4bc18a2a18625dcccc712b24d6c1ab8ce9199a32f41d68bc1198208fc6128031009a30bc67a85db055a0aac6418cc317721a4c1ba87c30f821cdc41280730c06310e09e933a97730d545dc4c2f92b232f45e08cc11522320c154826919852a4666f935b199a08fc612804d006233a41d6853f15221ef422d853b19b611ac1c44bc186aa0a9c15282a319ea320c66186b717730d4c0df8ce30806315a548d35b06ea0ee485c495986aa0d5c14d82990a1e007411b48a9998e2276677840119c51486286823685130d54054c597013e097a023c0a906ee32dc05485210a6214dc29a83570a0608dc02a83550a0a006c283801d0542011c66f82891849127e765856685134d6c37781f70906333462183b30dc61bbc333835506ae2f7c4ac8bc1176211ac67483b306ca0d5412f853f0ace206429d87fb08220fbc24f8d131b66341c14485810ec9127e1d9853f0ace20744128cdb19a233bc65e845907f6127c6534899805e320a3ecc50d07dd1d3e6b881a11935088e06b82ad093e1d3c3ec40a9996e08ec054889d0446309224fc525055a4d22111c36526be0dfc11d88a907962a445dc83a90dd21b8c0f481f1009a30bc44c849f195a31446518cb50a7e14943238567103214ec3fd8389082211ac64f934719121db465382230bb630a43b284b30afa336224fc04d07520d5c0178c6b029201cc39985a70fea3234186814906ae349468f849f14da361c3ec934701ae343a646c02f0292067467a4c6b809a0ea46ca8d9f0a7e323429288210ace310e11c8d24913322a41e58c2f009a2ee41d486e303d2115c9ae876d1132310c6358d951b1e32343e787fb08224d646ad83fb04d63662646c02f06ae1cdc0398147061a3472621c02f009a0524039872f0a761f7c6218d8708d60364627c38909f2110a621c53f0ff60e24208846b26b236046ab8bc707be122454a48998dde4d6c0fb848306ae32b46518c9f08d62264327830d191930be02683a906aa1b8c1ab86ef0c7a199c3068457053630bc6568ca3193e322429f846b01be178461fc389088630ee38f87ca985f0ea466f802f009a052403987330fea127c66d489d913a32da5e3ca99096e2a7a548d35f06fe08ec5dc83a926b6117422c8bc7113a07a4371876d03e21ba425886ef0cce0d5c5488d951b3e363c6be853f0bb230bc614c5250ace20744128603098612f46074a9183d21b8c3b681f10dd212c4377866726b607dc2418c291b42361c2358a910dc61bbc3338357185d30a602686e30dde199c9ad81f709060d5c6148d8d08d62264617c30d1a4930a629f85250c8e159c40c853b0ff60e24208846b26b2355c1ef8a991843122c6074bc783d21b8c3b681f10dd212c4377866703ee120c6178c49184230fa5dcc6ef26b607dc241835503d20d5c0b5845d08b24aac66686e30dde199c66f835506ae33a467a8cdb197a191c235839d178e09fc5dc48a9a6b608f41ec40a9996e4d7c1bf935b0dd21bc40fd81f10152116425888a9079a354a454c45d26be08f422c81f703d222a411c8170915307c437484b10dc622a46c783fd080e356c6cc858b0b5a0fc435e802106a2045a454c6e30dde199c0f4876d03e21ba4258935b03ee120c4548c2f189230866278c431876191c602c46b1523301425b8c0091531b8c377866703d21db40f886e909624d6c0fb848306ae08e469288992332345c2358d1a91332a446028c01029e225638484b70f99222e2488497141113ee50589b70916285a054ccb726be0dfc11e83a9196e4d6c0548ca3195a326c64983cd184200b427d814f0472323227dc04d0a7e01cc397853b071211ac64f8457196a06762928647107902a665b823b0dde32dc9ad81f7090602a461f8c2f033a052c11c8c28833b028c9b08c49187e07a40fb816b0dc607c4377819d1876115c0e18c4f0cce4d920cec1e903e211ac0e18a2c815307a40fb816b00661bbc65b935b09060ea41aa835719be052444e804d00e61cbc39985a7113202a406a8199853232f2081c4d301860782054c53b06ca00cc1ab80ff020606740cc80a90e2613ec44588a9112a0e1c06184d105de4b2244cc03300e61ccc2d380d7113202a407f489da6b6333244cc0d704460d541ab80730e5e1ccc38985a71132227413f8102a6cb191c51a536385ee26a26a9c42b1ae24d641fe8d52a6bf0d5c0088013008600f40208379046e14342a68c5719064d7c61253618342310a9a4c5db26914d7e9af83f119a20ff4671535f83ee)))) (q (q (ReplayFast.packedGroup 6 0x1dc434b8730a6434c849e48ddf075637829e4c3b307723e7a9e3c3ff082548862489220a777084c9dd53b780264eda990cde91f4a0ebc7d852efa5de4c841ae53c5805e377a9e0c20b27814f0e2178468a783125c9dd53bf800e045a9dec3b5077642fa9ddc70924fe44e26b3c4931ace13928c8d19107ee10047e053b98792015c3f351bba3761392415c83f10554ede00d8082a72f03ac14e4cab995601c2396c2250e59364e37e8d92a49f082492742958a360a528c5c20f272d2db625c918a907716dc41d405d80ba2db2918c707246148e61079238a73f151c9cf539581de4e528ecc21123b106b625d81ac9ab3149c6ac488b8a82222a943c0c3250d492e0bf924aa4df083c93751fb842247ea9cdc135273531ae0968c6aa6070cfc981521f840a487a48cc21712313cd610c8f348fff0d8c3ff51398e1244e28acc4d722b14ed69da8947066e23729dac339068a23129d9c18706614aa631c92a8a763151c2a486f2879f14c41e753af8a6214f29d6c61f05a54eae22393a6a7531c142d286a924d94e9e0c484b0a74b0acc6f853a380be0e829d0c1ed03ca070a1f9c58f07e54e7e2c3852d0a3d4e7602d81fca73708cc17453999e0a0aa47b5539786b23d5c40b50cfa7364e5c9cc83b5219d4e5e9cb8e1aa7374e6c9cb8e16a73742dc9ccc3bb075e43a29cbce37075a38929cac1f303e24e4e940829e915b082c0aa48ab915622b428f538b840a083c10589a29ac712246b1538392f2122c4c8538196b602fc50b5365866a0cdc56552ed866a0cdc56342bb84fe0aea91dc5b501821edc3da87430fba20b491d80d0a4e316f428f51d9817e4b2c8f347cd8e121f3220ac0c10b6a10526dac6df0dce1ae26d5c70b0ccd36a625b91e69b2712f433c92bb25be21440e69270835b05ec0d64d85840e06aa0d6c207035935ae17b82f5153d358e38092e89abf20343dc878a8517176c1454d59875a4762546c1491519352e26a84d909ae2bcc25b8af49a83179c22a4d398bd21862698c0fd170534462608af4800300041ba4d058c26199a680c7290e9533f60408170995745bc3974c478e6e1f3a61fcc3f26ca296261fc489092e2952614c2d70535301629a853c90bb084442e46ed85f616760aa875506b9022625b8c12806b02249b08035080e339a2b1c59d0ac51b8617492aa847f00b441e403598f232cc01a85270a4a32ac69f403598f20224659938d1b164e2c6828c3f180a135c26d83eb0afa1b8469f8035047e088462346e189ae31e461f8c050dc21354376845d1b6a36a46ce86670bb2191c6144cab88ba36d2602c4d909b6150429f8c049933008408b4c4786d2175c3b2919b0bc217641878d11272236d261fc3a9270635441d88d9c986b039c08b4b8f971e0dd2610c46b17bd30166a891cd1a0102260448c9897f72bac25d8bec811302246558bfb07fa31e46b58c21180a191c6af4c218dc21bb43334c0598f2357c22c8d591aaa301461083bd076230d49c08d409843135426c84d717ce2fb45ef92ed097604445754c0589aa136426b83bf180a35025fdcd310111207e3ee84129037206c41b443b8696071a044ccab18f2358c6d58089187e4e5463c8dab0a4a1b8437684591b0a199c6c9864708760ef41d88c472702352a21dd39306ce135426c84d709b62fec2358d4b239a4e0467e8c47043e012c2b38819103e1c4c39a843b184201ca5fdc4d909ae136c60083df17f530fe9c98001000a00d40168d39188e11649c08d851b26352c2ec846b076230fa9c9c4d909b6150429f8cfd239a352a655d393193332ac1fe8c98a72711749c98d63272b0fe469c539388ba34c61fe84031a614e462f4938581ce0a7a6d7c039010536960278545070d359e8dd865698f331e46d78d6707f636929c0c4d909b64e4263cd381270a31e29c8c05707860e829c0d3811b494e3e1e69342a70336bc9c0538d89b2135c26d83ed07d6008428a84549b5f135c26d8daf1f7a31e29c5c4d709b64e2604f859707e54e1e2f4829e9b5f4e1c9b08daea70f101c6d24a9b896e2a6a9c2c26b1b5d4e0e26c84d709b60e7c1d0850d00360fca9c0c3fd1acd4dfe175830ca5e34bc49bf8a95098e2a6a9bfc4bb09822a829bec4d509b610ca9bdc23b05d14de61039377a6da138a409c81301fd4dd624e87f30f7d4dce38385b5041e4dc68f98360a6df1c148f3936da3b6173a8c0c67d23021dd29b5c70706b547ce8f987b4a6d349743525367904a20729b2c491172545061b89140a6c3135c26d935f8b160faa94fc70d23c9494626480af04061be41a29251253d4d763478193065d498637e867924c148560309214a5e328bc9788a3098d70c14174488b876e149c63544fb911613ea9adc3ff1c614d66027822ea6a7101c6f553499bb20ab46e8465f8b5a14342c485870cbe328a3f3c54b07451e363f3878ca68f30ec21f52c98d0612b2946c58b07dd3b2e30185a50ac536ce2cb83f09b4314fc1da804d070d367e1da90f09b3315049604d958a7e0ed42b34d8f89ee1c5a6c6c2d70539121631c84849b0f141428184170746360600d83ee9afb095c0c783289ab712645824d5782d609240b64d539a2e194a68fc61306193476102929e9a3705240394d178f722112689c7030ca6343e4228d078f720d8266dc70306c132f605f820f251922766638c5704d6) (ReplayFast.packedGroup 6 0x1c1c2e494b9a3de4812a5bcae7092e28a2a5ac36d06d60f5aa59c2130416081451854b1a9620ce41a28ad8a9632f3419b8b06a95f03cc2325211897a4842569cad305ea28d2a56c7d710052f4619a8bd0961b35ac5dd4add961a0ce41a28adc961b2c3419b8bd0a78708649e1484986862124a1254ab8a6634e2a54c4c309c546ee38084892376358a98ec1ed03ea02848ad47a98b1e10641f5479d8c3e0bcc13f88150f3a1ea48f8d3ad2193075418e50c78312483a754c21123e1202e75490c71016101c20190c8a49743c492552118dfa0ce492592112639207e40f87b6a3e302bc26291f09093132442454a59a2e4f4a408c49929491e8e13f88110f464c0aa53c04f046152960368156a94702bc25f8ea08b3b12442ce415585fe125c0aa54a183ca1db2a4fd0011d9106c607e81b0a4531bdc91451178bfe1bdc10782fd2652345c974505fa0b6191c82f5057a0ae444e88b8649222552762c385aca937084c27254998b56147a350c8390d4147e638491f8a92b5254a4bc2fb05fa26daa4ac39d0602269aa49c2fd05ee2c3a9f5c2ef164d4b4e96982fd05ee2782969d2d307394f9e9f38468a6c7013c9f549f793ee0c049b149f7936e0bd44fb5491a9220d0c1a289bca92327241a089f2a91f078c234548d8736018aa26c1d52899522e2458b4ca913125c2488b4889f704f427d40e981d2117aa43c84d27221182a42c017004602daa41c39100c54d460089350a9033aec1da8ee09e4707941744e359c6a3c8c82b427b818609eaa3fc2f71449419e8229067075a40eaa3ec32f053d51ee12b80a0a5734e1c42684648113022495c5479892e12644a7495b92b6264424a88b6a8ef1c0c1ae52b9a5723062044d2b901110b4608f82d0a8eb0ce456b53dfa7be51dca3a8a9ca8ef125c2488c02a8eb122454754738a9e0e9aa38d16f1b3151be78582ad1ee151b62f4829ca8d700b40178e54a8d30bdc535546788961202872ce3521ca0ed4889546597e20c0453d4afd898a12dc57e5463a282118aa30cac9159612e4568541b89a2506aa2fd45f076e0ef4704545fa0f60ee470a545da14a41dc1dd8e10a8b738d486583af21c93c8e0a38f22a8b34aa4764544f8a06513a9e8d3d11f7d4bae00f801b002208cc8ae80629d934bac76450eda1da449c1da8e3ca80f429484183b51c210a569cd8294a003504ca034adf866a0d041a18ade92bb1504800459d824216724a8c30105fa29424a5c95d12a25164244894a92bb25744c9545989262542a2bc2fd17615156381870717e1435e86b854f07ad06c61a09425253a06c2a29c48715f125764bd848712b925464ba848d12a151462968546a89f14142e0544d840a0d04a12929d034d512e1a083431619512655483451641511ea238acd066e2ddaa23c341066a2b6aa22c34106862af2a21c34106862c2aa20c58f07dd50fe2b08e4321e60ebc86d543d8122023c0fe543b8022004c064543984fe4a52a1bd4371812121c5f85437892612245ee543588e610e4986543386e20dac22f5431a822117aa17c13928220baaa16c3bb1b9146368c68618a2571924895542b83ca0b9a3f7c7ef0f6d29562468a54a853014c09d53d5823e187c9ea54278fba1edaa12c20506820d72a11c50f0a2a17023fcc4d3249619f43fc542185f60e72a0fc1ab034e0ff4942541d8c3245120aac6fb01fa131c0aa4d5386024b842ff8d5288931124240541b8c3a4c9aa0cc1ed09dd505e23e845707ad4f8621c8472a4b70e3423e4805807e045a270c22504520b920aac20109c2201440187530eb64f840aa47f98ff2204219fd303067e05e492d45478a8e15ea938c5bf24e1477e8ef8152889b11349d3459d841603f41a0859ca82b120423e81370745504e1b8836d08f9504611483710be6147aa07c6df0dd650362bc866ea8170ad47f15409855a3daaa03d15f0905501677d8eff07ee3c2a32cc449231d195632c86c70ca9500e224847ca80303240fe51f984260d048fc53ff825e4b129fec4071d5d1d8633c817b0d4a1d840d553c186024f02329c79905a513ce2798652a303133c8c053fb8e0213929fcc021003a0322936c13905d51aa6263926d068e1aa28e0d1c109c54fde78493f71fd93b5e7e98f01055a3da2038cc4700e13b4e76986491dad4fde1568f6ea7eb078c25853f386020bd45de472983da0baa38bc7290e2d47e626291f8a7e31c248fcd1f922714fbe30e8474a1731c14272471ba1721c6a9f6cde51f460eec7e7484990921ec234ac6950ecd4fae2a2838aa1ef04e41744e479c8e437c1d790f6a7d30d3c35f53598a8a4d629f3c1e5090543a61d990e8a7cb442c77683f921bd4f5e07793d6a7c708141a29176a1e31fe43d841cf835e390471683ab1c4506be0d790bf076643620d7c3af077243c20a8c0fd02a1056e0d781cd0361055e0ad81cf02ad4f860ea81aa9e9f131c9368f4f03614f7e60a8aa3091630229eec2ad1de54f6e7dc8efd055a3d929ecc84d05d54d2601e80829acf1c046b352ef9f963e8c1dc8de4a323064c1984fc5a3223f147d583f51fcd38fe2008e609c4f4d246f84e1d8e06082c977471b9c7e389c70e418183021c6a9ebc31f053d4f563a98799107e4eb40aa82ad0ca54f4e37b85ff0ca54f461fb8fa4a79f1c04106849709c94f367e982a71ed14f2e33c8766a793)) (q (ReplayFast.packedGroup 6 0x13929b6c5b70e0a4db4a914a5d84162972a27d44f293956f62c583f0ab7715bc2ba851eab73089c13755b78a1a0faaadad11521f20ffc76755b38a32142c2d655b18a060e92ad7c50d0a0a15eaad6c62f05cd363e040816e845f363c1174749843e012c0a38748ab57105c9dc55a98416083c4d952fb892e1c0497d47138442021c38954df843e537aad3c46b2671569629a9344a3e30bcc13f867b0bfe47c43c782b8ab4708640b651f18f2a1e848f847c7aa461f1ca6355a18312085c0e25293817e4a4aacfc62d08f9567630a860d0a3d55f62a5839ea9d3111ca7492c483230644abe55638072558aacdc12f2b3308540b55597ab0a1a8aacac53b0705564e358958eab23090c1ed4a6786020bdc5334d3195ce34c453c558f8a6616b2ac6d5790a3e0f8c259558b899e13441808a8aab1317942f393a6ab0f064c347832cab0b214c3dc835e83630bec0d855838a964d2aac0c62d10a955fe68b8650aadf0dbc299956eaa4f1b7c36e9526aafb0634014557b83ca13aa92fd25f06b9490e0c99242aaf31a1c345851eaaef30ec1c255758a9218c428f55738e1e13a2ab8c5890b1612b2ab7c58b0a3d55b61358c58aad71a0c1f0c70d0d79023626984cf011a16141f05569808202daab3c70f2a5155962ec84cf09a210faab1c0950051558638f9556aabf13442668149093a555c3ef87f0aabb30ecaab555b8fea1f2a9a6c4d309a24d32aacc7f50939555e26784d101b21102aaac1e508fd554e0268384aaa300741198298aa9f1c3c8d554fb818653ea9f8c21327e11846305861124e155361ab862f0de536ce04f8db2aa8f0184aa3554b843213aa8a1d143046d55267578ebb075a3b82758cee71d7a0ed41d68dcb26923ac2aa3c557074555161ce8a5589322952aa1ce2707664f6aaa0cefb055a3d8aa9fd281053554f626484bd159117be2f785eb0de554ee29a837e8f1b17942f186f28517176c06f828b0f1a110aa9cc685066146c606191b0a5f71edc3e292faaa6f18ac314851eaa6b1c1c3dd8745262554ce1b081db0f661d4c95f54998b525262a98c62d261554be2da85cca60b083c982552d8c3a124432b552b8612488aa94c62d0ccd549e1c6885503ea10aa982d30501a1549614082d2a7df048424893eeaa3f0e341ec52bf84124afa3aac755298d15b62b6951eaa471c1497d5521848e19b2a8fc57319d9547638586b8aa371b4c2e7551986021e2aa8bce49055a396a9eed3dd1e8d114e22984b4aa2b1c3ca89c42f09d154462a986f2aa1f4ec42bd5503a64a540aa86d1890385542e10794e69a83119c6a08460aa1316dca655507841e0d7aa81c335178518fe2db82790c7e532aa7fc5b70b9a18fc13c54cb8dfe532aa7dc5bb250a53ec13c54cda60a033a9cac12d02d14b6e11285130a164b6a864c54b0af534262b086569a0b04440e24a138b6a041a508c3430dfa4da497049f98f661ebc3cc87a121920b4a4fac6130d8121fe37f94cc8f3b1a0c4f586832a0627041a88d0514262844383868513f219fc37386db0ce61b9419a82fd06b61ebca8380b501661e749ca9385038a085c10a8a0f278226c23cec9d7142216dc43f89f504fe34243ce487f93ae28442db887d10fe53fc8ae9504aa0f1a0c50887071a0a284c17e868513f20cd41ad87b30f261ebca8189c106a2275c2db867f0ce61b943609151039217dc07b9385057627d4a8294feaa071a0c6828a1314221c1c34289f90ce61b9419b920b02f21ebc3d0831d04fa27ac17e827f13ea540c4d8859d140e04e438c950584720baaa81c30524795406051826ea9ff345438c87670c3a281a682c68310fa21fc68285750ade33b2682c6db0dca3412a7ec6131b5549fe38182130f16124c93f54fb8fba1e12916c2190e1e11a2083c707245a0d6a080c107000a04029bcc70526f1171e1ef85b50df2169425e86790b8e20c43d687dd0956075c20954f983da07d405054f78a6a16b2a78c36d29e153d619c8b0a982f303460b84c11605534681c83b720b54cf6017933c80bb03ac02e44498c621122a01c631280547ae2dd91ea889b1a1c22646598c62196287bc63921ed4b561a792d488df133c237465f8a5a197a86bd4b521ad42e6a6890b8a9e72fac5f284bb15d153c62a7851ea9df417474684052071477e10691dea707100c746497392e64e0c45b4973a9de22c42488972a9df125c24488aaa85f50bc322419581360c8c0778194a197432c2018ecea9db0e3495454eb8eaa0d62a74c1ed09613b0e1fa8ec2a9c7538c72f545f806e3c028f4c70523d217328f7d1ef298d341e6838832883b153c20e85c0a8bb517ca2e54e7a3de4812a72cdc3075a37328f7d1ef2985538e7c583f91f1d53868e8928c9957012c65554df809e217aa6ec04b009a3cdaa6dc52b0a4e3faaa6ccfd107ee3eeaa3fc33728fd4dde3829376a0eb383c84d83bb20e9298e17b8a62a9af3c140a38f80a9ab01340258e76a00b01340259004a9a739841d78e62a9a31c149b651f38e0e47cc905547f82f23472569d47f15a5533e1058301298d51fe180947ea99b42e42b0936ca99715842e74d6b8426082c4584b0d9ad62c341808a68a993082c1028a28a98f1c1c1b054c589063b22a61c7070b99476e8ed85caa9830ebc75f51ed8e0a47b2a5fc213297b1c2427287c723f952ee0a48f108b93) (q (ReplayFast.packedGroup 6 0x222445e891291130cfc444861d0d52145c288836b06e2117c45e85f711aa252c04094b50ab6266c102834105fa55fca3b48898d52144445e89928d530cfc28b851b0a120dac1b884890d52236c22f846101ee0e7430c9619130e0d040bd87092bf11aa619f84870a2e144435490c311911aa635483450682584449046a98d520dc41b5845f0bee118407b88cd097605ec6c2875b100658444cf91e71111233625d82070df61d82354d4330e12184c2fb833f090e14441b5837108c203dc35488cd098e258a329c6530f491aa6103833f1316243c7a786a90146166c75648cd81ee17dc1b7837124864a8c256939102ea19cc8e48d850eb21d7c3d088510d4a24844a492ad12690cfe28b851106d60dbc1b888cd08be11842fb80f7121a22f44ba820712ca184c4bf84c70df60d1c3b08971248624e49c8833f239209fc49349658a2e233428888bd12ea081c1b8836b08c2243407b845f0a3614244bd86190e0258644b8817b09760d048e048bd86e20dac22f851b0a1258e228bc5170a2122ae2da94e68a2f0dac1b8811108c11446288851712ea587494f96368a2f587428b8969253e587a28bd60d06d60dc422f93070bee184c45989811226265c33c8adf142114461b5837109ba117c2fb851109162594b0e86132c1a22f4449963f09721bec10983432c8221443e284e28a230dc41b5845f0bee146c28485170a2222ac24b897b2c3a184cb06897f121a25c425c963c92d322cc248899292cb122424588b8914f25a44b288a6ac930d149435647885a10ca146c5e10519588610a81c121a707b40b6496392c6430e0409620a17f0c2c6c750b58e0e173a47bc5b711ed3ab61b5836d06e242fc86990b507fe591c75650bf86da0dc485f90c307f23b742358ec0ac8f11ac75350b586d60db41b783712169434e20283f72c8d42fe1b5836d06e2434c23590beac8f0db41b783711d6e11ac762488f8b76223ab21c345257a4a7497050c386da0dbc1b8910108d6438a85ad0c308d642d2237c46f2c85591605791d8ac871edc90f48fd820623f2b20c6790dfa1a92b1fc8af09162602b1ec51b0a12145c28888ab12e225fc33c8a10a2db07cc37943118c5e0b92146c0df06220a348b69182ac77061c1945631a1060eb485252e582ca020a56fc997097a2602560cac115bd43169729631218a0ffc757563989da553c30c5637a866146c2849635a60e1862b19c309053958c61fb84051d8d58be2eb9182ac5b08dc125562b8dca1b6c335444586d60dbc7d28fbf07f20fdc2228e6aa94f1514a5356298dca1aeab13c0bf2c4b0844067561b8146033a236c46d09514b2e10892cb09c5237e2db91e891a32344b0d88de8aff15fca6f5623a2c2201c271496d842247a24b2c497091625b4b0b8964ac4315e4a5a499bac42264c382899aac431bfc380898eac3f146c284836b06e2186422f561bac36265ab0ec02706d600641b8811708c1586e25d898aac330dbc1b892c891a3234426084c71301234646a84b911a1585e316941290ff124c43f561586da0dc4b09c12f08fd58463099432ac1f07b40f281c4ac1b0624951560ba1b6387c1da90ba96db084c19c8b6cac134e1c42680ef09dd2476184891cac0f16948f44b7b842a4b72560c34515812b7e5608adf16f55816b028f0d05563bd2b02c2a9056a3dcab01d6030932124c52c56039706125c5285601882e4a32affc49305fa4eea8dbc34b236d57f6afd82e8a877107ca1d55fb8aa618e49a5547b831e51eaafcc20709764702afbc5530c5a4d2aaa0d5411f59161e2c385890de55006a1e940082ab0d1c0aa55f5872650be31c942eabe71b6c2fa54f58c5e4c2a5e7c70b0cdd2b6ea7a8adb068a2f3aa7ac33729e92f062828bc0abe303cc32255e787ee413290ec70f243929ae53582f52bcd57be0999558a8cf18b4a3355ed8dd61b7c33743e7818a0f9aa6dd4db1f56148c7d455eb9fbe19247f155e98dba1202af3c2ef14b529ae5b582fb14d5579631782eaabc73c241548f6eabc30db41c986590a3d577e7c286471f110f9e1f38428abbb213438c55d5825e55663168480a7f7081c25d84e2a69f13148f4534784224fea8ebd1d7020149b631c926c9d97053c6284d8780964d3a3f4d34726711f662ab82390e3208da2b1c417274513feaac87ca8713026420d83ec80df311c628400d88d614fc1b286470bb201bc006800b07121f2c29d8829104a206428085630c05110e6c3841706fe004400987d9074501be2ec853f0a5211ac32384430fc21f7c3c488351d95003e0a480d906d200cc02683b308d61fa427f84f907121f3c3a88737001e03fc052806e8fd3052406c8033009a11ac22195d50fd1576e20b83a2abb30f2c21b5577809a0ecc23595770881575e2038f6cabab1d4439b80ff015e01ba67ec219025a0c1467e552b8c5e54aaae9d2010199342630e848d1a11574610180af24e9482e19b920aab9f0bd48f755cd8102269a8bfd17f0c312b0656f8ac0ab971ba437186bcab9314b42d6551b84fe405a944c4d9251111ee28385ac83a311ec1d340d3a7e62a8a066c0cd03a2034a32bc6ff0f661ed441f882d2a36195aae3c1e903ee05aa943c6fd02f6130468e51f181824c7a366c6cd0639476e8ed91e6867b0cf48f84cf399e64a1aae2c1891976570e13581c6ab8318bc33755bf892a) (ReplayFast.packedGroup 6 0x156c1254863844a218a480c4bb241123ee18c82c90596216a47cc20f112523ce7b48f7d054a3c02477c875066e21b2475c45508c5239611482272765222610787071111238e2b091f291c3083ca6348bf8a3a142cb1a48ab923e0ce4483488da4361b6c8f2486f8cf612f41ef9226903f169439cc20f115512a61998739069a207c25480af23e225bc9438966903f21e4443887d245621b239cc73910f221f44368875097e081492592048e7312a405791f112ce24dc25f870728fd12a646588cf0b6a03041ef820f103e4812143c3392a0d08b633d9262835706ac1b588e5045a22fc1a88939050e238419a8f96850f06ac11688bf126a06ac11688bf06a223e410984b711de1a0c8ff874d11d623ec43784890f8d08b60d588e1068208b407e888d09da23cc14391fb10dd0a1e0d588e1045a03f444684ed095108b64708341040a23e4383893106ba1ebc3d087b70ebe06ac1b588e502f2470c143831d0ce608b4254c4c511e50dae1148227069a46fa143c8e10682081447c870712620d743db875f035608a411291c304fe238c26288f30e1a08b437294a105d508b64708341040a23e4383893106ba1edc3af91c3050e06ac116870d04d21ae2143c1ab045a481c25f88f32ad623ba0d5c22d12020a1c45f8205068a23841b587b70f5e1d7c3d081ab11de227c4728353260624fc1568f9c835708141b587b110721edc3d6875f0f661e644988345044a05ec2608679124e1ce4b2181ab095223ec44682ad087254acaea88e3252a23aa49fc4c923850a1e143893991c224c611282fb05fa0bbc44688fb2a56238a143c2870f6220e448082bb11ca0ce447c886f126223cc26191fa9263238433d83390e0e4c1c47d85ff12571694351428792020aec472833926d623e2116c8f9045a0a1a429c8530f72487a143c9010bee1474114850b044a238430c8343050e23cc3879307117e08141b587af0f621e8441c892711de227c472876d260609fc0f295e511c5249e2609640850f240447083430bee084c14388bf0576239433d836b0f6220e4261919291cf0c1c188436b868608a4112917725c20bb4177888d237a238a15dc229044e0d2cb1d4287a48a2402116c8f90e0e249c495822d117e0814143834d0d662394470876d11e60dac44689310576239a498d5ff12610aee47085f7044a020415d88fb10c70c2c2bc824a857708a411282fd06ba1ecc3c9883f1ac623ac936930f11c603dc15d4287845a21bc45f892b290a094e0578e5e845b23e4493886f12561c1ca8387b70e8608a496a88e506a2218c10e8225044e24e4adc80a3263e033405d80bd00063e6c2cf8f331e963d84129877d0eee1c8427b8287045924e6437892b0e0e541c3db87c506a21ac4ae288ef1b5224d694f88f2925708a41138333237e24d4472492791f208a411381e32a72239449588f3124e24d619a88e0924f249c45f8215111a4f04498c61311f5249e114822703c654e4472870702f23aa4437436b8bee08a411282fb124e44e43d987530f260dac15d88eb24da238a495c229044e078ca9c88e503fe23e410c8217111a22fc4378179066e482c3db875f124e02bc0d3492781fa2382366c6cd05a5227e0c9889e92431c0c9824913842e070a487c2910661243600c86130dca15b46d540cb84124834065436b89160daa47ec095246d23de5f78ae709822f8a46dd5fb2445204e01b881291ab1bac36f866691a318ac2ac481390260dd2459c6fd26d20d6a457d45b116622bc1d58e24919b02dc91b8039261d232626387cc917b098419848b98a8a537a459ce1b115f0ecc1dc90b6914f3a7484c81a11e31227e11482270d1e0cc244dd38b06b1224e3839370911f223c70483b520f5223e1d783ad1c29222691d94c6909701b4982475584161d5445644858e1212123fcc3a9086d1e8e2db8cf329851c5e2db87168f371c3c21b47978f76493440b47918dce1af23b4c70f28191c5e11582788cef18bc17446758cee19d428046a984c64522350c6e50d79144637f85108a371c5c03945178416531a288c5b50ff1142617b878a890b357ca4d444586a20dc613581c886df3aa405782af03510db61a182fd22710dae09088ac867f08448a942f986024f8a013c6a110050066222802706d600641b8833f2c2a118408b833f2c2e587c19f96152c2e0db41b884850a36009c14e92d523320be41b68371067e11fc0f294130dba1db4b0a86eb06de07d421688a70dca12b408c861b2c2e121428488b91262261c1ce8945041a05fc13f82d311fa1e6a284c2f906da0dc419f847f03ca504c36e876d2c2a1bac1b781f5085a229c26986e5095a046430d8485092e1c0444d88af1126227c33e827f275a1e64447876885f30db41b8833f08fe0794a0986dd0eda046437296152c2e1214013836b003222cc4c9892b05f2117c23085f701ee1cac2848997022e244c96a893f04fe4eb43cb879105760ccc35f826b22a114261b8836b067e585c22f851b0a1211b63498618867f144435488892a9e263c35485111112553cb0889971226145c46a833f09a2146c013836f06e223dc37c846d248612b449f829f0ce6472449586270f4511b635485111112553cb0889970df223dc28b88d512260d1c1b8836b08be17dc19f84d111a226040bd86792326214442587ad08da1d9a444c6a90a22))))) (q (q (q (ReplayFast.packedGroup 6 0x734114822701b646fc16682d5918a0cd446042cd8452089c06d91bf039a09ce19b8341120d073616a831d039a481c46141cd863a08a411380db237e073490388c4839b06ac114822504e63fc413f81cd0b6e24520e6c229044a09cc7f881cd06320c5c0d5831d0426133420682790e121e143c181e1059a1b62206c31d042606ac05f840d0b3621b49a788828b4347f47ab827884e7073418e821304e608a47b0440d844e252a139c1ab04e209cc26683170e1223ea18ec8d3063a06ac440898d017e4c7a18ec0af11010b5616a888105aa234c114822701b646fc49e81cd0356089405794851cea09cc4c6812724150b5616a870903ae103491a9209015e101c18e440d881a05e4436440d8452089c06d91bf10e90b560d581cd05aa08941388f3285ab0b542cd9207063b084c0d5824f11ad0b562668229044a036c94782eb18d604646b587250f5e47f2127c5b729cd07360e6824f11a606ac440898d22f23d5c905424f839a06ac113821303aa21b446b80bf0b6e45e43c28f510e86209c06789632985075619b9206839b08a411380db237e06ac462893d040e21d405f89410b6e45e43c281270f8a1d0c8fe91e7034a033a092c7b706b1036e06d8125133a221c0d585b70e0e0bb4107824e81b7049406d8205041e082c436886b05760c14185887510e621c419e888481b71bf409282ed0452089c1b080db0ce61b3c33d832b1282049c43a40db8dfa049417683610f5e147428580db060a0c2c4558619039a0c7416a887103aa221218ec1ab044a089c2db8999122a17fc80982731ff90b563d786fd024e266448a81d58c3e17fc6958766839b1ebc37e81ab03aa24b42db812681b71bf409282ed06c21ebc0d580db03aa07342db82ed049f049c1b041cd916a073449641d5835608a4112888310e616dc936896711ce21ec43a941b1109036e37e812505da0d8406d87b7048a090c0ea824f10d61edc3af88ab10e2261c43a889f057621f443682c989824af2127c361024e07660d580bf06c21edc45a811f03c2040c26684d112d626344bb9305131601b44aa41d583561b5c2db8883116a02fc08f81e081b71ecc3cc812505da06ac114822703aa05d419480db0da616dc4a08883116a0ce40e6892d05aa09cc7a541cd8452089493688e712ee266448a8491222d036e0ec81d70f5e3d4437e8125048606ac13c82770ece150c0e6824f0c4e188445580da851f248c473894281b708a46ee8f612582103418b80db051d093e43d812712ed07363d78f5103ae06ac13b8229044e05d4194824f039a21d2127c229044a49b43d78f5103ae06ac13c86fd03b21d9c11381750652049c496894105960ce47b041cd86720c5c7b041278f6a20b43db87430356089ca61896324dd049609382c9035608a411282270dfa22ac092887112162454107950709a216dc3db87af1ea207340ba897506520b9449b8906839b06ac43880bf045208944cb894903c1049609388ab059208a4112914512fe17dc18888bf039a266c37e81ab10e621944968925017e083ca8385b70f6e1ebc3d881e11ea220e40929179102e093c42982bb1245093e3d085b70cf60c74993824f0d4616842ee41cd844a08a44bf8311228a17dc09388ab0dfa089c0e6817506be0ca43d888391336248c496867b1255049e16481ab04520894113891f133a221c4be897f017e083c268831112660bbc09394c70f661edc3cc81e1287205d41948946859308a4112822724da22fc16481750652225c48f8933128e24a619a8980912f08a4113822524da22fc1648175065207340d586fd11560d7c3d78f5112ea25fc4cd8873124624b48bc831702fe405c49482fb088e575444b499b85de3dd24bacf510452089c0ba8329035621c44828915120e45e42db867b062e1d9c40b82c5202d22fe45f88ab198922fe26784cd0452247c49989951312451417788bf113e4ed468a42c98452089493681ab044e25d448f899d110e24cc2db8707041e0bbca6387b70f5e264c1648767066a19cc195894692eb08a4112926d035622ac4ba8205243e1edc3d787b11ea220e44cb914512fe17dc3168927059221cc49480bf258a04640f042c9835608a4112822705de405c7f9900f059209c40f04997835608a44388905122a02fc2db81e104f20b24161901692eb22ac37e8229044a49b40d58975228a21c448289151182541c2db82bb0f5e264c993890691570d0c45549758452089493681ab12ea230443688c3131e02fc10782ef0f6e078480b82c91fe525d62fb86fd044e0aec45f89970f6220e44cf899b0d46166c13780a312e9266e33986791335267e37e86a52c8219cc4cdc67b275624ea4cbd1fd2a0e22024c9c7af1ea21edc05f820f102e0b3c0f0498f8dfa541c90f886c90a724cc4c788531185263e4618923124e227c4944975898625d24c5c42f2a3d261e114827f1ec12606177951a92ff1474114850b283922ae45582bb06860d1446048e784520894473497b891625f24bac1ab127a32f44404971842a34124b4c7b70fba4a124b3c229044a089c19583290dca1ca24b2c59b04dd258e2cd950092975214137494982320b8a4a2c0230a320fbc25b84c50986260c46b9259133924fe114822524da147428585190a2646f418889729273184c33649378c364c9a49acf0b054a3dc2498c5cf00ca) (ReplayFast.packedGroup 6 0x48224b5c0bf19e5251605295150e1e036c13491e5290a25124b4c5a523dd251638780db0a16008c28c801723ca0dfc3098353113e0fc4405484b8e0e02fc42548698e1e10a4081c1e708d1029606d8333035602942db810310d202fca85931f080e4822465c407265521e6262964490d321e408181ab014a16dc06d8333241247f410994e70f6e1f741fd9284908f16dc10889f883b31a944ca4103820602940ec8847035602fc2db80db066625bc383950b263e541c1ff8968908f02940ec86a7835616dc06d83330d4b1694a85457f80da1eea081c10301b615fc1a888ca8aff06ac0ec80bf014a16dc06d83330e0e542c98f95070f6e1f741ff91f683b3040c05280db10da0764143c351110d076637c81ab0b6e21c40ec87b5105a1694a6141d981b60ccc114822506b64b8417682ef10d646f44394103835602942db82870afe21e4440887503b2221c37c81028bab124430e82ff27a5040e0bc81ab0186134c06d833304520894102835f0f6e1ebc0818f51264e046413c861b059e0bac43941d982f206ac06d8333040a21c4383835f03b21edc3af87dd283d15fe0d580bf014a150e06d8333015e4c7a254c567188601ca143c0a5113e065c25480da8157227c1b58988814b02944c680db0666251490440a5850e25ac8078915133a220c46b8203035616ec269886901b60ccc1a9889f0dfa263c4c192390f6e1ebc3d8867909820294055875f0f5a1f747a888390ece1a943538b9f108e484c8f591b10a8617542bf500f92d60a1c46b80db069a250448a817909da220c46b8203035616ec06d8333116a0bec44d918b0f6e1d0c3ee81030f7647ac090811f00da15aa7fec3ab1d7d22360579648850f146401180db06a20fbc1a5888312d625044ce82870f6e1eb4446886f13053fce2db88929fe324440b54f5780be4e727a7c0af19953c6637c85ff05fa1a8c92e936a9d5b130c8ba48f985fa23e273ad09107f642aa70ec1d703b61b3270dd35707e2164c35f4d85842a46b40e04d6b853e45126afc80d0f7254626a9cf9d055a3d82695c0c70051346e0ed81589a2b0bdca3b4d09831225c2682c44728324b12679c21122c918c623e92a90c620a723b1c763070d33b6289854d0a9633160318028997b0c149df427b8b7609ea65dc6f90b4a4aea56fc76d03ca4b124fcc4c32c0d267e1a881c88ad74f24a5345698ad613c42b4499b805e346a2a7c54f2a21265e391935888a311442f480f4930f0bf4a52932880330064a4c4981803256ea4bfc0192b3925f600c956292f70064ac64975803255e24b9c0192ae9064600c819092cf0064948456d803215b24b2c0192a6d258e00c92488c230064308477380321dca4a5c0192639245e00c891692930064975493f803249c249ec019273d042600c8108926f0064963492b8032451a396c0190e59249e00c916682e700640b94925803233b2491c01922b9244600c915a8f2b00648af4029803200a228fc0190a3d1b363d987af0f321b323c7c17904fe0adc3c787950d9b1e84366490f987e0e72485d5171ce5242600c85830b2a5672483c51d0a1614642898972920b25ec4ca48c581b60dac1a888c491df0d2c08b48bf89de0d4a455c1f122d9225e37c92989123083c1b042878dfa0a1a432c345124d218e2db90b4841b0834adf47d980c21f62429c6ff1a11212634186b88f8f084c3e34123824654922cec7030b390a5628e82948f3b062c48747618e12526a0e8c55303a11b6610995a888a70254ab4418d831a114a1f3c5bd07cd110e1df84428d931bf4424467d89821d82310c2f327a91676180859c8363082c0d842958c660a522eec6fd1aa509ce26193a8839b031ca41412785ea387206dc127039a036c0d585dd110616dc1398881042652f490494e7096e166c43e879d0e9a4eac442848910f517762ee8273041e049c0e680db0356263438494bd241248e425b80a313061a0c0c493ab241e1d349ef45dd841e049c2ee45099ea2205a18cc20f0e7645847a887b5102e1b241b04127824e09ce0e6929f01b5049e06d81ab06320cd44888871122a084c13985b7024e531c176893f120a0bd42848891073a0b5448484872a62242a18cc229044e036c8df81ab10ea2504483820f0b6e049ca6382fd05de0a3a16ac08110c509ce10881ab0b6e02fc113952323da201c2cd91612c3609ba0e6c1cd10da09cc0d588d70b6e083c18c42738452089c06d91bf039a0b520ecc0fd09da21aa0e6c1d9039a036c012801704e621c4276886b022e103607e8ef884e70764114822701b646fc47741d9835609cc10180bf01b607341148227237e08940ec926d0c4225044bb817909a219f439287af081919f6114822524da25dc090862789da22d2206d50706b21c0c1768311133107661398229044e036c8df840d03b218844a0892d133219f438182f70c3e541c4fc827f1229188610185dd835616dc18cc127240907662068273039a0764383831883b306ac10180db0e1a08a411391bf128224b44cc898302f21c0c17b861f0d06541c35e87b30f6e17dc41f87430ca2156c3b682190f7601940ec440d84e6036c206859b0bba18844c186830e99188691881aa8bbb103413582732945103606d86c10c26036a18ec70d19750c660d582272ba252144b242cd8b365742139c229044e036c8df8272839b)) (q (ReplayFast.packedGroup 6 0x2ac00f828306664dac3da882d04fe157a142c285048a142a2afc0db066606ac114932b2bae48e215dc0db06660d4438588c30eea2124467428f8a86007a055c0db035609a42db82870506029400f81d9066602ac1a688c50e160a3c383936b0576212449d42bb8f5e06ac267817b13261d9c33986b8815706ac2db828702320a0c00f80bf03b2036c1998229044e157c4998947041e1c1c9b582bb01561edc3d788dd099e05ec4c981e10ece047c33988bb06620c2ca90917c8abf06ac14180db06660d8e9b582f18f6a20b416ac6f9059f1694995428782320a0c052801f01b60ccc0d58999125e16dc14382cf1286227c4c284cf06d61c1c9b589a10f5e264c9e542cf850e0464052892f13320a0c00f827f035616dc06d83330e0e4dac8c587af0d9a0774167932713420d442a188d885a302bc91c4287835602944cc85b7003e036c1998287128605e446c83510d4a2682143c89f057626140bd88d8850b08a44694119850602940d5801f017e036c1998229044a49b413388e7050a26644bc85b709a2083c383936b259e1ecc3db87af0f2604640f08175062e05e418d88d90ece186c17581e5038603dc15b4119844a08a493688e712f2046409082e3060a22da142c2bf0356239c147899905760dac46c92cd13410a0e0528229044a0bb41418311237a0bec45b4283850606ac2db82ed003e036c1998225041e1c1c90287b70f6a1d0c41689310f750a0e177892c850346e4985421d8c5a19aa052c2fd0356007c0ec80a501b60a1c121824504d2099c16882d50b6e1bfc1428281043a44bc2e7882b050508762af855d04390a160d585b711f20d941b1856110ce3eb47dc83bf1fa50a0e37f82f10ca2157c2ae821d050306ac05f8920843b0a04025821c850308947a2421d845208741138f731ce63fbc7ae802d010e16041428d9905020a0c42f42858ee213dc39082850a0112a63c48d99057e12a2178c6411fd90b560d580bf01b60ccc38195070f6620fc7f182d50ca20bc44aa83bd12410bc617889770922122445a898d0bbb10bcaa542f18c7a036c1998229044a49b44c5830d131a04bc9048857118d0b5611482250c3e1874496926d12ed0b4606d828704ce09a41228243014a18042fd8411043a089411382d11bda3fac7ef8f411eb239bc025858107fe3f3c7e184171f6a0d941d985450ec50b4620886471cd63f8479e8f551bd20ffc2a0858100963efc7e584171f620d941da8762850f036c13482671f0e39740bfc4071f05007e1148225050e007c442817f10e649b417291bd10f6186c435849105fe0b444b7417f82fe21f4441801f110a1bfc0d585b701b60ccc179861f230221d406d833305760dac43688870bfe19e426088b282ff007c4428287113e05fc43a42d181b60d442ee888682ff08a4112817f10d60b4417f887324da21ec2488f8082ff08a411291bd10e60bcc469401f850e0764473887302fe227c43a82d105aa21dcb15866d048e45f40b7801f0a26553c258844708b20e9421b88ae85a309fc0ec80db045221ac178896f203e09a41a8901d110e1a6480d417f850e21f431384cf11ce21cc0ec80db066606ac11482272c5619b4472824710ea09fc3ba817f0f4a1e9c3cc924710d60bc408f82d11bf2403480c8271029a0782313c8e710e60a1c0ec8627048e22044b7962b11c525be4368025002e21ac08b80fd1ded238e114822722fa0cc443a88d384fe3d7a440c8e705de21ca313c28703b219b2143c88301b60ccc176824526d609a43d987b70f5e1ec43cc875f10720a1c44288e7061621cc435862710ea227c1b5834b10fa221c43682c982f60b22313c86b023e1ebc3d087b30f32076406d833304fe1dd4a1c86cd10fa21ec0bc886d0a1754a436d93aa850f1c1c17681ab0b6e076406d8333050e0c14439861f0a1621ec3138887069a21d48c0887d10921b74682462781b60cf42ff8875113e0d2c43e886510d9142e26894390ece21d444f836b10fa19e444342878c7a036c114822510d60c34936887b0c3a12442ce85dd050e21b20ecc0db0a3a142c0ec861906a2036c285851d03b2186405283330c4e262447188d310da481c44048d391a623644c7899091a71bfc0d585b701b60ccc2a188d312de48222a1c1ab017e150a4c7c4c52c8a06aa4c4c42f13e1238e06d8333131a4824463c98d098a235a313c0db0a1614740ec86190d66231c06d83330356189c2db870711c621dc4b7d50b080e48e2471c1ab0b6e036c199896f110a238c436496f8e0e06ac2db80db0666541c3db87b50e8620b43dd8863299601b41de88b7297e46ac4c4462781b60ccc0d588831332255405f95ff0e060bf4982898900da189a463c0db04ce142c28e81d90c32144c2bd83330452007c112801712de2624276808306fe4b6c176830d24da0e949c583590f6e231c4c788831e9e235a463c0db066621dc7a788c6931f005c00f8083287e3ac444280af11b126260d58881132226344a785610b6e23e24a2c215241e044486949058e0a173a0ecc1d9128a036c134850b002e0dfc21b80db0a33099c3e941d9928a0294011851905aa0764309896f120a56041c689890c5a503c97181f507e210b24c4c57904861974a0b496f92de036a482c0db066652fc2618905117507664a2898d1102184c0d585b701b60ccc0ec496f8666) (q (ReplayFast.packedGroup 6 0xa1a209c4bf08253e7e07a80289ee71624344851e9eaf4a2431a851e82ab05544f24f2b9e0a50247f14ed3934e0bd44f04eb59d6a3a9c1d88eb29d6b0edc7fe4eb19d623e7c1d88fa89d630edc1d58fb49d5f0e4c2ac4e95a90237220aac9bf140a26b40aa8a029d171a3428f4db79d6a36dc0a58dc89c8f3a5c74583fb1d2536f675a8dbc9c233a443238e948f1f18dc319851e89f713ec3c74dfb92ea06442594a658c3e29926fcc5930de5374e8ef820c8e031bfc3808bea9b3b197433186f29b173f7c7d283ad1f6135ee6f48fdf07763e9265ec3bd0762370a09dc02102751ad643891548d5f1abc35a86f2996732f40a78cb29abf37ec81383b9205534fe69f8d5f2166192c8524d5f8c92193c8544b27964e0bd45244c5b98b63a726aacd5520f60ec48394d5587560edc8434d539c8e4ef471183ad1c59316e84c83fd211519a64b28668911f223c62d90729aa33b4c7464d4b9dc250b47574d3fa06640bc323902a99e71564492436786ca0d9c83f4ce7829e051c7954cbd9ba6052c7084cb3828e3c6a640cdfb297640aa63ec22b008e21c417085870a3d31e638586ba98df07bc0f381c498d31b9436d86689027052499e88130f86002c39b899a932b26547804c65827607f262fc5411fed316e84383bb1c15315629a9342852f0a5c28f4c4f92ca219a623c6b10f19310e7cc83bb1bb930ee1598f9c983f155411b4bb592ce07f25cfc0e700512dfe9c3829b026226425bdc9250d712b3e4b381c4951b115c23f425d852209740144a8b85ee0e724e4d6030739270604e81fc9353028401449a184b216624cec975095926661598fe2932b0acc7e940d3a7e651a4069499385ea2ed24c8c67705d215242bd469f8d3e1a74890498fa61a02a24c6c79508fd2616aad849a930718b4a0a49798f4e0e724bbc97f10bd25be04e80990d85255618f832304dd251e438829c9287123c60349419fa23f3434f8f90927725d42594933909a17448a047a78f4e124c2468b9292631bcc35c835506a524be72e8f8303423bda496c4c709722b92493c18f1243062c014491f9c220ebc84148dd807e05740b0887b11ba02dc0d98860922b02741f84909892a121247cc357025a07f2473cd5f279d23966a98ef891c7122424b8a8a91bb007c43d803f021202da46cc12f02d9235e0f78f5b229616f421548d381e617cc6c648cf8a4a45a2463d2ff02621152462c1b303f9230e04d81fc82a3081417d815091830c2c0b748bb87de0fb42c984b0910f07f44b38886916f22dc45d814f117b052477b48bb9bb6052c6e848b7a9ae37a201ac0351ead22d601a8cbc8a9f00d42a7489f806a2422446c0352a7d221e01a93be910b00d4a004587806a161a441c03516f5220601a939290fb00d4a87487b806a50f22f7c0350bdd1e3601a878c90ef00d48a14875806a5532361c0350d8521ce01a93b08cbf00d432f4871806a4a02436c03525b903c601a80f090d700d45674861806a21822aac0350aa91cb601a872c90cf00d44934583806a160a38ac0350e29094601a8250800f00d400346f3806a1bca0fec03503f9217e4b2866a90573dac1608f3c903700d40d993be8c0f149440d8606806b00d467347d58a4e0dd2006c3b10a4a00323d3cb8309122dfa145c46b05151c4e02687128f4b311c26c47a187621a923c7c9b3135e12244db477580224a0a3b1c2ef13511cc601d80811869175e2eb933e83b3076426384b915911a9e2a583a68d4b11ac26c8c3b266919ce01d81168ccb22f41a9464197de07ac53f4631877a01cc68080fe89b700dc8eb44d988d61cc226bc49309122f8226ac02108a90aee4e489c10972270a0fcd47515d907ae245849517c100d60f5803505760ff49be81f883d707ac01ac4d709b64d8401a83ea83d7135426d843303d50aee26a84db086635520fcc26b18c907ce02682ba83d735ec1fd8d54806b141428684d709b64e347de83ed0c82004c00d837f0cca0ea40f58035080e317c6408c6518d214a41e58c79001a31ba01ac64118fa35ec1e5803501ee118a0f5c64103d607cc22e81c303f236746598d8b18fa354423581a11a9507e60f981eb038607e426a84d9080e317c6378c6518aa31a49c7846b02d6307c3188a8c8c83190469f840718b51906200840318f918c62628d4a8c4f184c8dc441382f60f7c20587d50fb61fdc20986cf0955180626187cc8bf712dc8ba45c9868a0ce4513455f85fa17fc2a1c5a50d9106c637e84c9015e06c21b5c4c327e10aee235814901b212743f8853b0fbe313a147c0c5018e24da143c631026611fa142c1cb24850a0e26184bd1735076656584c1173506ae2db85c8803f007c438801f0356036c48f83511182150c48a41ab803e21c400f86a71229046637e9238815708a41128305237902962619208803f007c05581ab11ae080c08c892d050e0a0c05281d901b60ccc114826904ce0d643d98793050a234c4a0889f06d6260c446899c850b235c06d83330452009411380170486091418588b5022e047c07e8e2727ee3bcc03685691032175c15e946f12161e3c99f41ab823202ac49682870506007c0ec80db06660d2c1a8820f06b225044ce93230f5e25dc3d08775050a260a055c7070156036c0d58269050e046414181d906664dac3d787b50f4220b414782bb0abe0b54499455f81b6) (ReplayFast.packedGroup 6 0x7a40fb8170a347079c8d1545b8b6e16829d1c1131295170637988730b8144b63c782e89c8343dc1cf93a30aa60ba26cfd12d1b3e3902a2bcde9076a3ec2a1fd2790a3d50f60f192789d331e3c1724c198a964c822c8c5910b2a160a304cc190922301a302c60909ea1812680cd01020138467088e98a39b47341eb54398b6e4b72a19c4c1141d37fe1dc83ab1bfd47b62db91eca85b3e541588fe2a853497c14f4823a6ba208aa11c29d039657baa10d30d0396561a8c5d18b2071109649f8424a83f531c1b08703182950765ba8339174d5026331878d28114e76986939c9caf101472b541b86860d045765419a02e0984ac35417876e3f3a92cc34524b14c969929503171143365c08b13170a1e8c5be4ec388d615aa755d0cd1d863aaaa0acdb519e5504ea3d8028a81b3f542f08f6aa02b16dc2da8ab0851b443c80a90fb051a4092a04c6911b39500616c831f03f94dc62d4937091cb581447253f38d621aac79253dd8e22161a761c4031d854ca60f69328896b064425a53d592ea12c20dec6ef0dc6199a0dbc1bd036e07f280cc6eb2031475628191d4a7a70a7ca118880a79f00a492fc0eb24bd3abe7578924a7973bc40d18f3e9d631aac2aa81729b173ac46c553c98e1e57029e0c62f0ccd419e9ee8f5ca06b40d483353bf93da269c24589e8a77b2e8c52d848b17294ed62c38df8a767163c1f553b1a8da17a48c0c0ef01d6460414d53ad85d64e1c9d4c84d08bd4e7e2c783f0a73b4e9c1a94df98c26563a2c7c58f1bf1055e07e8156a727184cad250c19782563a755ceab07fa43029c6c2ab1ed14e0e1809420a65f039ca5750f986ae18bc2c348a98a0622a2824c663265d40fe76790f907fa444281ad035207e0eac824503587620edc81a537d898a2bb2931c6cf24c519a63858668a6f31c2c35e503383ce10b27dfd0331ead3c961ab8fbe9da34264768819f1e494dc62d591f2a6d351041f783ed0d1636729b2cedf033e3ca25dcc6ff2ba10a861918bb905414d8637286db0ccd4d5e9ab80a8a6b336ccac380a8a6af561c9c451f38e1647ca9a7c93f08554cf637286e70ab14cd636e91e49f431e3c4b1447b8a2a11ea732cf631df60aa47c54e619cca3e847d383fd1cc13e861fa83f91cd939967328fa108063f02997c65d0b0e25fa7bdcf7b1cba0fe47bb532983ca0702409c3b910250976113825c9d970ecc76552ff84164bfa65dc4bd19750f261e49582a64f0f3462a41338266519a0e8c05f03a10636343818ca63b01fc03c9303803e00a22aac22b0aa911be260846e8e9300bc3a4422f843e08ba451c8a3293d0dbe262836ea5ff16dcae746ed84161bb2975d5f525514b762629378a5b70854a8649178452245a963d5e720b90a5e0c58296a57b4d748a052bb812e026c3614995932a3df294cd29906860d1456552a385563db294ec2e709c2248a890d121044a0b8a537d2f114dd102620494ad09c509ee7a887db04f64a1412683dd0b314a665838341174d258e2708962a2070ffc8815291869a2134230528985f629f2943c2ef28ad256e1d990349163417481c840120b1228e4ad94791162124c451528384ae0cc2534d28314b20bbc534528385ea0bec5b45281a65e0bbc17d8a60a0a30fdc828429781b60a5c1975271a36207f292fc0ef03f949761ff905095b32b649b2834116e92b669b28ad8a21b0ff48865259840a4962537caa114de19ec92cc6fd24bd056e94e815aa49b4e647ca40ed83fa03b4a1450cba1964442925cb5d16462d6c58d833d1661492637b85ff0ca148f6518848f15e90a5e12c82970659433687d90cd07f23b423cac795090148ee19b8bc2a44f489c6e283f71b9d489e20283f91c65483e04d825e81e311840788d40a41b2b0c1a28b88804f1bec01384e29eaf3d5c379520b92ca53f27a9cf691f923eec7a9828d1f2147ce4b2901f0d561bca8f8c09d07d947ae1028360a3cf1b9c35f51df8e060d6a4b9c6e512e5385670a83b11c1524b67079097076642022aac0470aa91a8e37e86a324ba4b8247bc8f7125a2bb425d8be8a3af07b40508922a3870cbc0c58947065547061ab8923005207f407782eaa363064448a4c6590c231928c9c3d928b1464631a85589fef04cc7fb4eaf8c6a3aba8c5d38320b146061aa81fca2ef184ca8e516d872a00a28b4cfcb22cf05247805165922200a4003816c91730d9445c515f9fa2399c1ff8fbaa2bb14dc1bf5027a0623a142029026a2b713143e6514b8a9218ea8a3c5c9146d450e031896697632ec453e82f714c144e656184c517052ec617a8301176144be53f8a292c9229da890c78f05cd36f63c7923c9b6f36dc6de415582aa27fa861c78f05d542de2cc851e82d307a40fb81689fef112c23f479d9fee1e7285aca4529122d6a745c52f0d5a21f2344c3310d123a2a855c095085942a637586df0cd54296344868d130141eeaf88718a0671bbc0fb848292e716644b9502f8d120cc280cc6e52031407e4b28666a03b1bbc0fb94c519bd406e746904d07fa416280cc5990f1d405e3479190a02718ac11b413b803604ea807d1cd1dcb57743224ee19dc219247724c179602305a806cb01156e13245ae4ffd806a0e927fbc6e506420baa7e1c8bb10153efe3c786f2855b3e247af82ad1ded3e967d294e5077653027d2cea71d660ed46e042878396)))) (q (q (ReplayFast.packedGroup 6 0x12642468a2ca6ff126424689ae98930b6416d8327115607f21ddc2430776091491d8c4904d2036c454847b26fe56ee82492c2a6ff09a413283bb048656fc122923b28ba2b04a0e845f03964d748a092a904d60ea4add8430a477579cadf83bb04864dfc1ed8b79241907e60fc834524754dfeaf395bf07764dfc38793072bfe4ed4b01c355158157feadf937f2bce0eec13482650e1e199c31788d526c206f498391c315814dfe9bf83bb2181144630f8510abf32fcc1a28ae8abeb16d42db9015068a2d1a9bfc3bb08f6579cadf826504d209ac11c84672bea479410b811122a2547c36e937eabeb4834560842f26ba4d7c73043f987f23eb2af8cf991f2a191c7ce55e784d209ac7c58e5f08063e5a8e6c42f239929ce19a834314e557961548f00a47b48f424a84871459577639581cb08c156feadf826b2197432c7e655cf9a5610b2ae2c3992551203e2db880eaa070734938542f974e27b45d1950316354f6638186fb0e0a306a695c0c51a5546fea568115039141d62c3841d0de50eee122826901b616a42d5920b27b227c4a1790750d6209a406d93d904860994135859b077646fc1868357048a54348c9d1931f9546feac891be877709a406d90750d624f641218245219e54341dd8cc6a37f0bb4182818b1f223f348df9574ab2304444cf51bf95b2131456bc33515ad062e8df9301031651b2ac0c2432b0141d69ec89f120e950be12293d92b21432e7d184031ccd2f2e5e595a8a0eb0bb4135824327b20914ac090cb08ce117c13486a1047216a42d582650b3650bc18681cb022246fc9c6839d2aea124c56c9074a85f31ac764942f175a4d7c755542f9d9251641cc942eaa4b53049c2938ca7b316a42d5824304d2036c9ec860f0d620914a9284ed061a0d5c9f9950d127e0f5c2185525aa4a520aae0c93f08615496a928436a7b309a4adf84ed0e1a49ec22f86a1061a1af40f2868504724f62adfc245048609ac21b843307ae56ee20b8e608f231b7c3c855b9a57a21325e5c335090a2f2aad4c4852b512f2e598953f179556a65d1953f163551c6a3887bcab3b1b7c2ac46a18dba1a82acbd38b23dd5386a70935ea3230e648c8558d8aaa0062624ccc719be0ee41db8c48aaeb2c4c5c2957513c9560e2db8106831b063414c538da71a3e42ac0c24507b522ce19c88b2aaf310cc4d4c391083e105c4d443f987f239caabac20f2a7d2d965288b13170a4bfc5b2556381b616acaadc9250d79553695591550be317c48a44b6996d22c6c52c92ff174533ce06d85ab19e50c9e0fe83272851474649182ea99e71af43738cf283231a0c8e884ef095a248c0c881cd2519523e19583290db6523a757c6e71d5d507619583290db6078c3b647ef8fde4fba5e4c33517912f36a0e8343066a2f32aa3c12f090254c636e9530949f293c19c8a5eaa7f16dc8f7553985062e9aa9bc189095d54961ed952507ad54c637286eb1ead54961c78432aa43455414e812902d5547e0e4919f27094a8e9518f96aa3737c41558dd89da727bc5668bab16ee080c7695517815e0332a88cf09056a3fb2a87c6471cdd3ee67a28da51f711c8e39194a6a82f505c7d1550d8c1e1aac2a7801887f30fe47e35503a59a2b2a9dac65d2769540623281cb11c94e369c68fd2a5474a8c7f454e59fc60aac7b554df8dca1bac3778f56922b162c48a5181a3020a72a6bce6b08063f72938c58b083649c2a65cf971df2068472f54c1a9823e42a63c8d5128e2392a60cfd3056a3c028d3c09f064a097a6c2ca17015e2c122c9c59319b1304e26184b70602304a529c39d0602294a3bcc7791c46101c6e04d75822230de8d38d849173178445c46078bb2181a1ddcc37077635d2a5ec64b0c9e3bbaa5dc3e30f1d52d65dd839d05ee2da2435c86b1bfe50fa5ddc2ef05fa2eeaa58c91100c552be3c79222a34f02d40598911234d4a1e94394ae9187025c46154af873a0bdc5b2543f90d650fa914c0e711013e96316866e9da702bc91447638ec63b4a6a9cd531f4a101c202960a9b030d5498693b2873f0e7c1d0850d1b01352e6a594af1b9a0edc6e054af87720ef475954ada2a2450e0e390ad228541164ad8e039c06411481d54a5803a032492f44258852109406383a4a2a701b410891530419317e29f8c5ea94729fc17a8bb2a91b1bf4acb4595864a1652944c13729190b061608a4c92a32544944839ca157023c8555045875e4112a46c0c72919265e4cb8da4a41b506c90651d78986009a83ec1f523ad41e604c81fca0a3414481bc2fb206d3a1e7438e939d263a5e201840520d93a4e74b84011d253a6e7528e9b20fa101c83c5051873a0c0452c503785fa2a7a1fac3f5206e10048285041821a06cc01a802887eb410483683f520a5527e10189b2a9372a4c5508489154d526618e8d40a90b323440254838c1e185c28f503d816a02cc4b15037a07a0fec81b548190f602da743d041207a101c7434dff84b2147a4adcdff12b637f248fc91f20ed51e691e8ae6998b02844a58cc49d9f44547678407222151d682e9059080e3a32826d04d20ba0fec82c52c7a58e40e28a3d4b10b92125c56e45c98b92451c19b8a729e270ffc82646919c02052478945958b2a1a42720d5471c8150b6a168f809c2f0ef470b477380861dca887d0e708d6443aa34c54b0859227e113889ea8cf) (q (ReplayFast.packedGroup 6 0x408e9288a22851714d42d695a50b36116461a95712cb60a2c95190219cbe0ff47fcd07f2122423481087a11ff10a2eb34953d0515407e5cc849114bd33ce367810695130de422c8a890dba1e54a7c8480951313a43b683bf2aa90a2e81190a1215e0a2c8424a27951213245134b7383821c3413483bb0d7a27c437283cb077e08e46794a418b6a16dc52041c184d607041348b7303914046b188fca9a0314d43ae899e83832dcc1dd81c1086e0994134826b05da530468095a518b62b0494c935d0f9a229ca304d018776070421b8b7304d25304132826b003e14d42d4934306fe004c80682ed048a0e74b338d0126024d748c489c907e240fa680cd0115b2124cb0a500d848a482a5b9c3bb03821e8e29a875c838309a4135900d03920eec29a87a30b5a16241328269201a452423d8b73038256942cd8111270a486c9c682ed060e2d9c44a8b68a01b0eec29a87a30b5a07045b9826504d240342319011060e072a808c00915823e42806c3bb04d209943d18b7303820de423d85350b5a166c22c9571201a039cb198c34a01b0024560830706164e3484c8ac916d107065b983bb0f465694132826904d6007c29a859b05da0efca7b8433293a22a423d842d03de49e4183830b05360de449d95cf201a07044728ac116ce2da425b8f96a01b166c08694b315823e5c60b953f20192dce134826b16e607243d182650e220eec29a949d0b5a2f2c560824508f656945779327086658340fd92250b0e0c34b2d82db29da58d25b9c7a3048a11ec1dd85350b5a527438895a504ca09a413582ed008611645e58b730222043418695cf0c8a5494487903e96e711ec29a85ad0b1222a4a4e95a50b362dcc5774bcb8b120d5400487e523852bbe560952515dd2dce021801f08660efcb0695cf051e0a5c7fb8ac12cda596a577d66707391f961ab82db0b0d1e8e00f83bb0a6a16a412287a30e16407a3d1c2690d42090c2d4826504d6007c1dd85350b360bb43d181c90fca0c148c491a12cba23941ce8bb9090a122445a95e1254d22d658b8b9516e648c456347e584d209ac3d181c90f221a8412282390b520eec29a859b05da0c34a5992eb0fca530448795a88fcb118c1df855928222394487955a8f4709a43c886a1048a08e412185a90d260ea4132801f0776166c176804308b222d4182816302be0444085918f179649c41ec9503061e0d54342935d2386453449b83f107223f343d196672116426c84f90112c5e1f923d1d66f17720d045778ab716061e8c57d566f89be2bf42629015a02a47baa81c299271a0e747c88bb909122dca938c7910d42007c21983bf2b9e073467986e324e12f2e00f8cdf1f9610cca8195ce916b0eec29a8459008609a43c882450472090c2d4826504d6166c176830d06ae4bac45a80e7186a0b64856926711021bd45e593df216a13ec99588330f7222425e5c043003e0bb47e58433039a221c0ff8bcb1f2959b69ef90b50b6e565ab35c93308c52b2625b84c51591109e21484270b7e0e925b3cb9d16ce295c97f8b1890d310bc43456699756284c5c8547998de02da91ed23d28f22b8c2458a28accf425c84d8647213d599691295a52c1a0864987816b025223aab06d60d086d598e01080f5089e0fc2b30c21924bd597e26289ecacbb072c231565b9d3e423c1fe90a2a38349e400481e303de063c16d8063238159668a68028ac9f213423149e182922782aadd4b32b514f769ee85ac9ca31c34aad48a79ca2229a976c21902d52dce9768b7295e30efc9544739938e2c2439c8af0ab9f007c1df95cf0865591e58490152b2d58c618686451d9158361df9646916b0d5c350801f05d658340f681e503ea593c0e388b4ac1b1e4435085592c1941de18f83529aab3554b1890769da72b345d584c91da54b960dd81b510c1484601d92e4945f338c0d08c82944f28ac5139211145d595e16d83210de55956695842aaca734ac219565186aa0a62b27c01f290a02cc820564dac9a2b32a86c6b12a19585eb0b8ac0ac9b2aa451192ff157d03a622f80e908a9592e386927b0d0607a44395645955e12fc59c564383d21db2b1fc949238141060dc9040ac6b2394487548bac06330aa44c4bf182142d685a94892c6a2922a44d0b52912522ab1ec39d13da125c4d34285850a0a6ab1cd0ad22a2018a064c05b019139460d181a51ca152c635586b110f903a607484668e531e3c1498729234944e6a5880289a032dc489c49e19a0201ca288c9e113ce278c4f7851113d558de2db8b1a85573dbc7cc82ab1fd9173637f85ccac6b122424b8a4297730e7458d8acb17462ee44f6561f93a2280491889be8d9317fc364520f842e071c8cf920ea39b47341ed48c78a1e4504463561d806200dc6e8556f88f622a4299956f293a10b2b0cc0b3016a00a2084c0b3016a08540848ff0ac2f00fc4028c3501ca0ca2addc47b115256ea89ccb8322724fc2b0ac48515b12dc65b883371585584690a86451b61583600c89250be929bea598a6eac172f04861830c838307bc0f381c095132a244dc87391549581e1ed841f07ad58161478391082e51ec49b528d81324a32affc84d2bcf4e4422f55bfa30e4b0a9d6d37f015e28b291dcac7015e27a21ddc2432b7e091491d93ed04d209ac1dd930723ca085c85691510392043443686dd10ae0c3411c93ac945b) (ReplayFast.packedGroup 6 0xcba4c5c08122fa007c244898b2bbd0f962e4808104a6070413582650b36007c5dc839d17960f942bb85350b5634fc88983d71582581421943e5810207042cd801f04ca09ac5e5917d2346364c1259113046610cc49b80a107ca2b247ee4d9384ca08f4a5785a924f22b04a5f4bcb810245f400f864b0c9e122408581131796262e2bb823d13152f2e1fc911f1dde2bc491d498ba1ee52bc93c88b48e732f2ca4a4659815e49ba2e4c2530382172413286592cba451232cd1450cb2072c61a804308bd1966040816f22fa1ce22e4c2530b362ee42e4919922b659322e4c59b04a62ee41ce82650382007c040816f22fa1ce419485c91b26122445a86591315364eb0a902a8b93094c0e0808102de09948be87390652044c08591a30b362ee41ce826b003e1724325864f091222d432c8ac12166427c2bb823d078a4d1466249c78866265232cd1c50cb2006239cd1552556468423d45c997720e74969821105ee2c3c8f68b6a8b1b4d14755451191524d146fd43f9803e0f5cabc83da84a70a2c1298511003e1634132826b07f201fc11d85c908cd0fe628889c70516094c2c6826b0e72099400f824b0466119cad2966b0c8a41ec1bc884d07f200a24e3c5110aee4d142c6828b04a608f44e38add85ca0b8c56dc6dd2941271e87b966a8b1b094c6c9851123321634b2e87388b1b0a2c23d88a90aee57242c4858d052e00244c5cac11ee90a5e14e829705351ce6145914504ca0e74a0e8e0c8b9b0f5c1ed842f074d17261e695a509d241f491f43f9a29a4d743b684e903ce10bc9af947a84a7094c1458d930a221cc433980e504ca091c1948dbe84a70a2c6c9851111521dd42e68adb04ca094cad2884113162eb49af42538b36094c37a86dd07f213ac1ed81e5008630d417343f9a90a1724a0e8c350086538c1fc949084a75214454859b0eda13a40f1842f289e2b7469f89c704a61ce256ec01f29222b04a1f837707f30fe47bd4adb8eea0a2c454962c8b9b364ca42828b0a2211ec2cd85772b924d142c4858d15b608f42e686dd05d20b940f680e328f9173627483cb0b992b6e9a29485051611ec8aa9199283a2b04816902907fa3a122e6cf7b292a538c1fccbcb05620fe22e4c42f0b922b7439c89c7254a02bc91a45c99a7e2b6c2e495f50b9a20cc3dc94cea01b41bc832864720d539464fb80af15a538f611e90f69c5f450422f4e0d958234fa6dfd145158234fc1ce4d9399fa020410c851108f60a2c0b791a328ce45f4003829d23561b6c1968ac10102468ca33816f000e11ec14e8171003e45141ce8d3f0aee57249a2858d04d64e8a288c4ed0b5216ac145826b1b261c3400f8511228a49ec72886bd03ca143c341868523664e14a3145118e1a166c00f839d24f627c472886bd03ca07a421785710dca1b9c34186851a7e38446df922905ce59340d280af0a2136fe231884d05ce59340cf81a51e29364e00f91990f1e49ec72881e51aa308d41744d078ae208d41254bcb873a252c37f8aef2ba22d961808a3895df0c045114a558dfe092c6a8822b015e20ec554494b8602296a496cf9528163c12434c4c929111b261c9847c85170704145826904d60eec29a87e5260e1b223f2c75d03911b260e0828b04d209ac00f83bb0392085c134826b0086044485681c716f247941868243047206141df86dd2c7d0a2e1dd828b0a6a0dfc00a875d03820994134859b0d921c3c3f295a5293a16b4454847b21f22f2c14e8ac111ca553c387837f00224d0c1228b652a520e944968431085a079c3b647e5877614d400f85a920191b261dd828b0a6a0dfc00a93430eba07041328269003e091443495a5293a16b4454847b0d9208640b59189025a24eca90966512951b2611c830d077614d413481c105161d741bf801510d216b42c495a5048a00449a1826504d6166c1768a5524da48643f286f51c5e3e546c986c9138e38f47cb8aef00da36fc1fe8e0c95df2a9c6838aa28d9312645778aa514661b2452d4d93ac3e3e5cb229239015e0ff45768d9315c938be9068e2f1ff3512c1ce4e2fa9222bbc7174a5588f622a42d6949d0b360bb41d28ff914aa53044728431053e10b40f7927894ab55d41ce8a55280d3fe6560935d11d521a638686bd24f613b443486e503ca3b4ea82830c9c7b082c1018a34938f271c50d923113b938be5b9806d093238f46e483fd1c5d341e8f792510b6e2aea5b9caa5068a28ca577c5610dfe172c9c58d0690d3007c38686bd1ca227c434191cb08c610c4ae2914090b3080c0578858851721a4182828a92970024577486984d60994145801f07762dccad28379129609140e0821908f614d42d682690b360bb4121823925da548422c941d2a9655c456083bf085e596c7fc886925460ff472f48699da63e5a145cb7308f60eec29a85ad293a56940e0826504d209ac2cd82ed05161c3c87c886917962b0414d8239048a408447296692c9a13247cb50218e1e199c31688a92b4a11643ba965b074e40847cb4ed3aa7a59a2145c3bb0a6a2dcc2d681c104ca09a4186823905161914578926d09d650f4426428b84ca0c34135801f07762dccad28269038208e41bc907d0486091414584e90dba0bac61a966a8517007cad282ed06f241f415f85350b5a166c1df842f23822b041458463109a2394b2d839d116a59a47698491134e))) (q (ReplayFast.packedGroup 6 0xde40b7847b2b1e092c115919704ca166c1168db1046e0a5c02c80092ade2b047cb83d305f6289a1e9d64d097e2d9a116c1c9232e57b400f862f10ea4f24322939b122a1bd421183d3158208b47cb82fb25e108b6a178ac90459108e148965887a72b04b2d40ed96323c6400f90c10b5203b409dc571290503b600f8f1916324304745824b00fe02042d4853304d609940768c1323323dea076c01f1e322c648608e8b049601fc04080790b5214cc13582650b3617248d880ed0dd61bc41e983eb29c24a342278d052c12116c74c899f233231947ba81ff188e511a076c01f1e322c6486085a91d16092c03c807f236209942e480810d621aac299826b0b364fcc8cc918b078e3efc21180190ab21bbc7ba8f810276116c4cf944701da10cc93d81ff188f24bc80a40ed885e106c10d80ec8277166ca7084ef085e04ec0ff93df2a7e42d2211ccc1188d06968cc964d034a3e0a1e9c42308320f4a5b6d07d0ced2c662bc95ed2662007c9b88f1904d614cc9a28e60845b4ef411693bf10762c645908b6d16213c660878f118af219b2777c26b0b193b46609832729c13a2e30786ab0d625632116c9ed14b208245d38b75179a08b24c9c3011325206e0f8881a9d0b4b645784869898a21a2150c09b05411b2631a86c89c9b16fc8c845978b2e469a717c70f1f492e7e1148b9e96ff17a45bf49738dd625ca70dc6b31d15374e24a8dd298fb08a463e481b83c6206a706c0951c3537ee1a18f1888df081423746a386861a8a6eac077159d36fe14690989b27092c6d883d8993315c428f4c3f95e230d48a24c3b95e245548a24c13a0fa44b252acf7322911e3e3c78914834b29540d281a31c992da60098c98951304540868028914f229c7684a559e2240b40d08e849317043498e4915a0fa0b9a324c14b029e375209dc649027656f2077c29d053603bc8d0488380ca1cb6115824a8c93245483c95bc87f30c149ca4371a70a45540968882821f0a2c08741c18456011c396410f83822954135826507f219241b8810f0382262c5b48919042e0e742cd801f16ce071c48a8f7b16f22a241e58e11201a12f41fe901f209d2da6087847b06e22da49c2826b0382262c8a8933505cd2da613581c125a2262e1fc839d0c920dc4087847b0382166c00f898b270a304c38c8b691b261f32609cc3f0db256a24c5c26b04ca0e74454859b2c76061c4c5852d038e07fcaef95a887f3043c23d8371228a4e14454801f038209948a48f730a6a1b6c0c392792b921b94135915523ca4514073915105d208ec08a83f88c93043c0e08c1304d611ec2cd8649042e4544a8f8c3a96cb2d941ce4649873a19248288d938986239c52f4c138382043c23d8371228a4e14454801f04ca09ac8a4935d0db63dcc29a91e520a2094c7cb84c318262a6a1b8c371038130ee1ce9199292a252c17186ff045620ec5b24af195e230dc61d8ef8986f0ac41578f0c95e33dd44b6cf89056a3bda324c39d20a252544a5821123b625b432486cf0b6e475c590410f8516043a52ac01f04d6044410a8c37236a441c03e888780ee00a242ac6dd29bd043e0e0929f0382043c222c081248d043e0e0810f10aa09ac2cd8dbf0086116435090ad22a212044878445233212145b44445921e337c00f939b110e07fc52a95a8821f070442a826524ce09ac2cd9145088a3614a1692ab021e0f341e58af106ae1e4412590b527be13ec914822b0dea20ea42ac1c1253e07041358dfb022209941358d931bf6070493386a122a257fc17391991efa10cc42a890f29ae40ea6fdc99f0381043e0878215270a4aac14a8185038d29561ce905111ce29526dfc4450381364e0e0826524ce4ea48a24d859efa3f4c1588f90960b21e451a4a5594b647b451c49c7960a12fc607482f878a10b21f2d05707ca417a2e4d35d122a4c021f2c64b0c9e447a193c78f0a3e24fc2b88235071e1562129c2b11fd23eb42018e7283830f9412981c10b92451419389c729da0994adc8462864f0f9412981c1228a20bc10d85c906ae30d4398804314aa141c2bb85ab04960f6c1eb871105be0b842199075083e0c9a52ac5c904a607041f291450e62341c4178c3500860d5c52a847b27ba4e14132863926ba38ba52ac5a9286120be04083e50b92094c0e0913f22fa0994135914501ce044c6df85c9010244fc12981c107ca09948a28a551b26044c0738d0704d604b40b881ff22fa468c00f859b131616a48d08019295e55444178809047a02841fc83dd06e6558c37a840915b236147424d938b92020489f83e504a607048a280e704d609948be81131b2636fe2bb853507f1364e2e48081227e29541f2825303824514a168d0722fa007c4c585a9295e08f4aef4a558b92020489f83e504a607048a280e704d609948be8a550aee14d408983f894ab1724040913f07ca094c0e0914501ce341c1358265025a05c40ff917d2346007c2cd898b0b52468400c94af2aa208f40898809126e0fe4050837307ba558c37a8a55081250b457fc64b0c9e3fb252acad91a7e2d6c50b8b052ba230524c5c47b0e22527443593848813102439cc4c5096e2bfa1f2c253038217242cd826b07ca1ce45dc848517720e74487963d092e53b487b8a5b086608ec11e8a5487cb094c0e0808102de172412981c104ca166c5dc839d07ca262c7c04bcb9ee6) (q (ReplayFast.packedGroup 6 0x462a8fac6dd2c5134066028d00a3cf1c0c3284ced83de060c67651d78d0a4fa28e5c9490619471606d94aca38331a435c51918b6a464257fcaff2bbd46ee1ab81bd061901760c9901700ba07f2624cc49230144c60e5930d256d040e8988102a01721b48054d13892a1d82252c43109d5076e40381db23e90c6e090848f257d060610584910c3a0c04689415986021bfc30e84910b6e02fc104812109a2533c96787b30f6e1ebc3a987ed03c21d9c0ac84730116129406e831b00ce01a40c051b18df21694a974103885e0e34a938103085525a62da8968a34f082403684990e060c04a999304a32303041048301299e44ee8f787b70e861f749e380cea26310bc1c686df0dd64f9a895d2fb2a311f9e1e287e689c3138417285e90a3d17062c785c0a23f160412a5113a972218a883c0a3113943665338a98a1ab436486a503ba0ca41a4200903aa20b1b7c8f350d9a20a4ff486c50d1a1a244523b9c16f04321dca882c40308023b8a877c54b078a576a56fc44715be1db437293f4a1bf1bcc16d888ca1b701d48be4fbf80ae48424aecfbf12ba43ba859c399090538ae1dc8e2aa11b123c57c508ba0ae2bb2715c3ab1c55405660a90151bd9421ea5b8aeaa0f30de40225075837e5212837c6dd2be541ae109820b14b1417e3ef8440a0b3010c8104c1f8de60b7460f5057899212f4572502ba0320baa812c34514511a762d291310d3a44a278dcf1b25ea4d9278dcf1b1d3e06848514d678da6359a810c53106fd1bb6a2686eca03f56c41bf501b9bda0524784501587663ed24e3caeb15c6124451447398e72271a805d42905d5165643885950de53efe29f8545201518ee35c91b9282908c62a082308bd752ec80c447788ee154c2f5863a9f532e242d28b848d771a1438686ba9f4b48348d28b709f3f153c1d24f7b87720edc6f64b7196e22b5e1a08ad69ee753647d14ba1a44e2e8278cd27d09590a36812905905460a3263cc68518f13b9e560888e9da351bc7f74061844a01840144bcb81b62f2a759c09d07dd3a8606d892526f13986a5f8ae69c4717a40774e1987364aa25c3c6e3170d38569f69337115d2ef617782fd17792a2e5458b6a985f0acc6174e13abc63e626e0cddf077a3ea2313c62729f936fe6df8eb31dda10047734dbf9b7e437c20191329b7f101c20290da9afb244449b816c9ae31b246b848bfa61a22fa688c64f2255304e2928c1298cb313c7f585291fd9313e29285231fdd311e016819c95931f345d1469595921a5261dc40707fa441232bc5610cad3056a2b83bd076237823d0cdd91bce1e846f04c138c8e180a150c1fd24be0a82198c1ed06a60cc4113825712212fee7b495e51f2123de70a83bd0766421a044c8f701124bcc2468c071a222ffa5fccbeb1806123460a492197f2124c244892097f32fe45fd84bb28a52fe65f384871801248657184bb17b11a5649084bf1735170e2e1869484030804a4f4bb98ed60b6cac34a658c3a29923a5c8290e952e867118e1907fe37025b6c02108961e52143d2a9050d2d9ea878e7289ab13541f84947aca2251a58cc8bb095d2c1e0da811696032e642458ba695fb1a241a94af783422b4a577c06f1b41137e26f839c85070a0ca9c4a81899a13442698bf894df09a40044a2780ee3fc2509c6b7051524865648aca922b1b74ace48b592ce3e7a141c283096e2e82434c34316b91b264348b01160e12f457d45c9865235f4490451194624b9c51a422d845a283c25e8a1889bf27b424489e888271bcc2ac897488130f946c2839c87a74c341f641c1821a0702193caef073908b626184b71429064695d8936831716a4627410f9f063e5c1588fe8820f3a1461d914506aa21c2076c38f269d002600483bb0516117429a8243048a09ac00f81c901da16a4905810707b254341ab95c70619041e004828b0776115c00f82450486117413581c901da16a4a4186c90c1e14d490586ab0bee0dcc17682650b36043c18680ef031613b48c49225086612c449f960d07ba06441168f9729960c9c9b581070f6616dc41f8abb156e358c559432795fa2c0a116d39915b2511c38287cd098a137c25b840923762bca0c8c39d116a2ee42448484821f00241dd83bf0516115c00f82450486117413581c901da16a4a4186c90c1e14d4905837906e608e417682650b360c149f98327032216bc21994e124f607fc0f19301021e08b4b2d8ef907a6104c25f80fd1502284c54b4413ac8e405457b849114650f4e7508e132142003c842422dab2e511a087d59713de2e345668b9d018202bc20940eda91656ea004c0ed00120f0c29a83cd010200f403c823b04d6099400f822d021e430422e84570b52183c76880ef2332406ca7091b1127e59549a781f52cc508b607680090786091c29a83cd010200f403c823b04d609942cd801f2bda3c44468939316da465c309860d08ba115c14b81c90a22453c1e98dbe80b3003c8304009803e002408790c10b52520c745857104950026076853504d609942cd801f0af24cc4af68f11232e092c9b8845d2b4a115c454958f08f605bc1bc81c9133a08b42e48db1046e0a5c02c80092ade2b046408a27205917260e4816f232e57b4317887527924e6c48a842315823204816913b14dd08b607685792662007caf693712b4a14d4788845711522674135845d0392) (ReplayFast.packedGroup 6 0x1b6c3325107a32e57b42cc50dd848e09140b74809901225ea142c64f029e20f2004c269001231520c6c1cb050a490c0c64d719ae213242618ae69ae34df45f74d298732567a527ca73149d346640e882518252d960f781e703852a6e86e8e45075e43d2483c4c728651f5e2a394690af50b8e09a82e28c07130c54d45f5a6ce180a254c7bd0f861efc8b78737095111a6947910510cd07ee37181e908d1022688385f5048607a437181fb08d202243eb85f524161ba40f88459120e12c437486e314de1ae46b841fb8fae17d437881fb0dc607a43b6890711fa5832483c1f706ae215c18640898dc607a43b68c050fae482c66f81f70dd21bc437181f10dde116424086b909623b2408896031262022469447d78bea482c37186ef048a199a2fad20b265a17d490581f70dd20d5437886e303d207c41ab86ef0146116466f848109621db43eb8081022230149558931228a25e23ebccdf06ae3b241e687d7161a34622fac0470456092c29881f703d205c48c286e308d2337c90586e90de207ec0f886ef08b212042588ec9120e15c41e0842b1f7a327c2fa851f0dd21bc41358b64a417028c22e889c83bf077c6cc51f3873a0bdc5b751c78a3e221e11a94ae830714cca584109803e0422048c215003e07140e491890122060c01c8886a3170854088830b02da085400f834b236e46d405a8910a2db0444acc812b042a007c08491b69893061caa68328960f03945834b6796ce39aa438c8711891450eaf691f2851308a4144809f279d433e13490cd95e20e7285bd38715e123be07388ef255541ae286850327e647524e0c22524be2704a0994289383089492f82df138200a282dc92723413c4e82e8f131d1940ee36e82db128d220e2b080bf2a6a220c31f4c69930231a27d0c0a3049a09ba758c45f0eba118a745d53108f937560f381f502d91f663ec92149a03068c0804bcf80ae0f0c0414bc784d2451250bc3b91b0d206e3ba80510022206c0dc886091471dec3d583488f2b10dc82d444b8cd203cc225840b2075112e3348351253e228c05a80b3142e2f1c06d928f20021e542258029072a10da5e3c0f30cd2102c4584a178cd20d449478a1696cb098c2cc4a179146028c0798669081603bc94f8bcf1d9213ec1fa88b1086620bc9ef8065133f574c47048a381e619a42058e86905f0f5c20b83da81e703cc8cc83510cd227d2079c66908160d4406d86c10c2e4a3c9cd8791046a249435f882f016a02cc0e0929d005203cc230483b96ca0bf417d8a48905f0d44334928f0816036c4cf9151022a0b9c21195fe8f2340f48a882e88e7b18bc81e91510ced19a694f8a6f086e09ac4cf873d047609ac53793b7081603bc1dd85a90b560d4406d803b1f42462c8cc86130cd11cf6135835101b603bc2d585a908160eec125873d04564a7c53784370b3642b47458d850f221bd41ce906b139256a4a4a8b651076252a3c8c3510f2203bc20583bb0496166c8e395630aae433c21590cc8e7b1c2c75886688817102c5378d0088170d4406d87e30a6e20bc45180b50a7a583c20582151baa215a205c7e3114614dc29e840b077e3f2c3f185371146184c1a8853d08160efc94f8457105e583c9478481142e45640518fcd27be42d42db86d920a21cf41fd91ee942f228c1a887e30a6e14f43098457105e583c947848122b2102c1df80a3253e1f5c7e5440b86a220bc3f188a318de14dc22b9159251e183c882853d01de036c20583d908563ef4131823b0ab2249485b440b8fc6228c22b915906a220bcb07928f0902184c2fb929f22860f7470686f508151f5e9ef84fb216a238c8ec440b81460dcc39e8a170db213944018807101a1f5c8b087b9178e589405f878b08162d9425b82fd16a92f1ea4a8484942f1b648288bc722da285c4d98181141145b636c80cf017e29149c0818116912f1e8b087b5283d1cf61b984fb216a02fc896873d22c21f5c3da840b11c61b64828941e91c712dc47192a1178d450e1a8882f18de441494f960c99db098c93348a3933e20be22e87e28c1726cc52292cf153903be1a8860b01de1b0232ac82f085103be305835101de09bc4cf845b22b236cc30580ef133e117440540ef848a0d44305928f047a40f4676852f01b6228c2b889250d7e1bd405185790ab64a7c077845d0caa466481d84fb27be42d42db80bf0b9e20c43a1912d8db2033a32ac0b3016a116c3ca40ef86a2182c947823d207a03bc676852f01b6228c2b889250d7e1bd405980b50af24a7c8cc86549d4340045b6916c8cab17dc32a84571a1f3e0c7c384011eed19562ad80db0caa11848c288f28cab0e7483586550f2a243a32acd0f0ca903be11e860b06a24a3c2f48263048a40f40774ced86a2036c45180b3016a02045d8c91110ad22ae36c83609147184c297857b0a9615342a495af0c160d4494f88a3133e4544ac8845d298a036c122912d233240ea451d29f086e4ebc05980b50a5e15ec2a5854d0a92182c1a88245048e228c81e88ab022222bc5d888b09157583c67681c49147152c2a4821511464342305c35101b616ac2d48ea10d621aac004860b1946514443e8549115607a4ae1460b8c162602750cea1016a04544cf4ea1a2860d442d5856f1d41450e1358351001240841dd8ca30a96153494f84370b5216ac06d9151225a091c8a182152332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x388270bce17217905b600f821516f2479408888d9128a1b6c36f816f02da00e409581291afa25f490d8d41079a129480f90aa9ddb26048cb40719b4201340384e8b8e0655fc70f4e858d021ab49394c1f846a08cc4928c1e8d7f4a3c2ac86be945b28b44e342ada3320ab270dceed077a3b8a705d08d1469382611d8c6b010523362029008808f011c4664d9d808e49f235fc0470d7d270602389c09b2b011c8a14469808e11a20c1c047030525be023896e9acf011c97248c3808e230a6adc047201534960238e8a8b83011c2e0405d808e017267ac04721bd33be0238f9e90e3011c4384ce9808e500260fc047183d1656023859499c7011cb2b42a1808e0a820c8c0470321104e02384128317011c0c54cdf808e520266ac04720813346023950c999b011caa34cc7808e531a661c04726e1330602393b49973011ca044c9f808e50a244fc047113d164602385909913011c9cf41b7808e06da2c7c0470b1d320e02393b298ff011c9b440f1808e03c2357c0470d5d31d6023904898e3011c7ab4c57808e4592612c0471c3530860238ffc976b011c6ce4035808e00d22a7c0470a9d2236023888c910b011c4424587808e161a440c047110121f6023887c90f7011c43d45ef808e17ba3c6c0470f1921de02388768d87011c3614873808e21ca32fc0470cbd2186023886090cf011c4334583808e160a128c04704a1001e02380068de7011c37941fd808e07f25c7ca6f04dd2e1e1de90e895ff011c9e9802129492b5602388c304bd2a46104925294c7083c2da80c122762382324c6491c6903160628a8894bb21fc2b08d6694630c04a3b4a2f8cde15d44bb4993a3ca10ca498c047042a2ed248fc219125522b64ca934111e5227631692c482af01b40ab483d802a0a4494e4555882e0e7a112c533044a17a4a55851f0d561ac42aa48238c8e30823c0c60d13011d3e48f874f07660eac704474fa0e60ee470546f18c8e3c32377d339191212446ca46e9ac22092a371c04318690a8e15182af1de918c63188341068a2dba318cabf06862b521abc34d0d750d560239661192507de57f95eb1f01077e2a081de83e345c47f541e980ea01ec4934199904609ba044d0c10515018683d8060808f011c0f88089033222740fb86e906aa1bc437181e906ae1bbc0b6845d022234941ce8e8504d224c2023c1f10332022441e889d008e08ac37181e90eda40745e7824a83e302240cc933081130224121889d08ba320c548819919d230940f88c57145e011c025863119bd07c644e883d263106f652e88ac8113066441e889d19d2090c61281bd180a33bc04483b519aa33342218ce307f63342044c08919060664674804719ea1e0466f41bd98ae06f40f8928283f70ef43c041f1907a54ec44e41bd837a1b8cb2141bd913a010c01e8041033220f40fb81e903e2337c0b581bd038607ec3a4d08725ee356c51841fb913a010466f8199037a1bbc0fb81e9007a010c0b5883d1d92120422381f1038607ec21b874e83f706646388c7f18ea191c39c4199932620f444e81f10332335467787a304d210dc4898cc302d2580a0ccca63048e264c44e8531107a011c1aa835703f609146608c57184a0dfc3ae801519062a441ff8cd10152110c65c8ccd010e0d943a482a50331298e41e843719a9264e44e883d275d22664c98a63150d20f666a8a6f170e22741df83cb079a011c115824b19be0d5c6748cef184a33342918b8f190622640a4933b10792e3e44e845d23752e1e44e81f7079a07a40b5808914de2e3c1aa81e903e2071c5c38ac119852e3e0f4889d079a07dc0b5845d14de22741e6946703d207dc0b58c9f07961ba40f88cc7171e1992663c6e90dc61ae25c7c1f710ae46ea445c88b076e2e3a44eccc7113a100c671528399de101c67149e1805e278293ec8730cdd47ae38391eaa4e30a1cadc51299c8a44cc1de91288c6300bc0a486308f03012c93886470f012e9607d8ba4a4e30ef44cd47818f02233a92fc41719b108be2a0822ea463428c85383fb211d387e1028cda95370e4c1eb47798ef22a6c70f84051b9509e62db8278834b03f41a082bc82d309ac296823d01de16a42cd80db0eba408400a81692b96091457892310af6151c1ce854924be1c3427683e10d0a220417281a4a4bf10dc4538ac3159a2b2c55489bd041e124c8f6523181b616a40b4870b0ade48c20b4c52d0eba31546fc948324be09142a581e902d249ec80e525f9bf2060a921c53f0762159a35fc51f124a161c35f51199cde101c8b89119088643ca04cc0991a560fba91fc04d07660e1a859c8dd216548eeaf7864505392336097887b119942ce1e6881b25691ad664f86b4a0b7036c82d481b8112206a50bc031142d2db600a8b6c91bb022446e41f3876607ca38ac0890e2940ee375903a979f00f45e740f385da03ca31ac635216548d60c792828403081c10048c58372022446251bf9a72582a47dc0db237d0c5e18b88fa96ff0cccb0b4425927e1092394c52f16fd147628e8728a08300fc820486b81b621aa8e1c35523851f9629e87e4a463558c36052298a664fca391c7231b49489e1ff92d6a4330c1ca7a50138e1e19bc9e49012993315dc64c52118dfe1be45fa41ab841e06aa1d1c48108fe154c1d1415184160d04a7581508ae718542b9866c8e031c043848beca417) (ReplayFast.packedGroup 6 0x31642368cc9151a077435185e303a507760ee8d6e8bc720d429b83a92686178c368cc39077a35da2f1c3a9106a14dc9a1845709e619142f186dd0d971db410c830c8bc719148c7830c89e70ea42268c4b1b460ecc1fe8d4d0aaa3592226c3a9077a0ec461885551865077641a853707524d0c6208d911b2e0ff41da8d5d0886351a0e9c6a3106a332429b845718b2133c26884cd03a62ffc36b844d22b218620e9c2ed0d46332441a853708da0ea41bf801700224d0c22b845d18b2133c26681d30dca178c42a84f3181e0774acd81c9152a45ec24c8ae089e712c425681ed07c60e8a0eec4cf099a1b4457d41d38d46332441a853708da0ea41bf80170026115c22e8c590bee1b5426781d303ba1b2c266918f090211f40f693a10ffa303c54a8afb093213cc0d08d908ffb12c458c839912e91b460578a0e8d4720d4664853708da0ea49a18a8d08ba3164368816f0d451b4666488350a6e11b41d4861306fe005c009934308ae2a3422e8c59099e133432e866319821b443fe9559274222fc6088c0d0d9216947f348bfaab207b4a7489751a522c623fec4d1099a301c6018ae10b4a36b41de8c4c8da320d429b83a90c264d0c22b957325fa4c1c0f181e509021ff4257930d117e110c56088f71a4d1a8e41a85370c2618341bf801708ae465c4b2850d0d4655cc71792fd260e10c40f1897b0ff91a8e28686a3133a0f8c4c18a808d4720d42fb86d1099e13343514965906a14dc309837f002e115c22e85f70da2133c266897f12ca36743878adb0d4730446068a95173616943514adb89a2133498693a729d24e745e68af519ca068477c4a8d906a332423683a90faa408400b8a8d0cc2196c306858f13012a3623683a9199231643ea9021002e004c41a853708ae091c546845d09a235cc22182450af656bc692816f07e22b847648adb2c964eb46058a0b15f249446044ae19b22101c6cd4a8d8b1656946fc81828fab421c62c41738a5e162c3ea93450cc205cc3558872940f1b6ca74494fabee19ba3fec4cf09a22bcc0578a068daf2bd40578a0883130624489446d9992335c630883509a6133c26884cd0a6e11b43fe8a8d15c21b5c5f18bd317b6253cac4818912f624fc0e1839920651b5e9d08835077e1b5a570c46d2742134c26784d1042e070c0c48ae1077e10bc8f2931517ed2b8641a84cf09a22f6422b95e923c92a3623693a1106a133c268844315c2085c0e18f5b031210bc5468bd895c311b422193a1106a1b5e54681c90666316436b84d1099a101c601950b14111ff66308cd708da31640e48ca90ffa35841ff82691b4d1ff641a8537271e31142218d4908ae132a236c8350a6e31649c78ae1077e0f2c572845708da308c6188c3d2aba3172236c46d0996351c3f4d55f1a89132e8dd84ff0f9655846bf446d906a14dc26784d1099a329464a8caf195232848dd87e90f96174c3fa87fd0936132c31e846c95cb316457088350a6e4e3c62c83bf106a134c26784d1099a115c5728c23195232846528c9518ee55dc64580d5270e0a1c9868bff085e2fda570c8350a6e4e3c26784d106fe115c00a801715c22b946118ca91942329463b8c8b0bd24e1c14e930d0c8a2f6263bc4d3099e037cabb8c9508860ff464b4ae583423644622955f1b052b8641a853709a6133c26884cd15c22b9c5718ae51ad20e64221899c98e730e4aaf8c6d88ae35b2633cd4f237633e41208c2c98c3332422e883498bb4d348dd8c4a98a7116c41a4c1d8bc2037c65347d58b16060cae4471d876e1f521d6c3ad0e3a35624c2c5890b0520d66978cd3106a314c83d8c7b2286335c67b8c6d18e60fec630844318ba261427f8c77079e307241acd2f20f6334c63d914319ae33dc8da8c670bb255946368c730fbe1a6441a8c1326aa31da669cce124fa450c66b907b2506110c6698cf107f63392941ccf7130a333a93eccd72286461467544ff89a213340a483b309fe46ea929c0b702be058c43d51bb89a61344aa951b588b2450a89dd13b19c9450e8a18cc8a2cb014c02888c4a287339483d913b880233c2046c09501260232874c031006e308a697cd2f20f635ce6bc84071ae534be67284071a5d437e298854d0af535a697186dd15bd2b6e10b93a70db61db223fc47f15b611f26a7c4d309a24d8a697d07b1b3641ec6978d3d19ee35a46a790df189a26146d6853121d1261626884cd0762261286fd07b1a5e34f46b48d4f19ee134c26884cd076601341c287cb0fea126c24e8647029236b49aa8cb09ad341ec6978d3d0886437c6b450e9a0f634bc9c78d3ca1bf41ec1fe8da69a4709246914d2fa0f6340e2018da6930b191c4c2934c811b340c0468d2e986730cc1fe8c44a11b100c6c883ab1a911c7638e934ca0f741ecab6908799ca0ff4669507b84d229bc135907b19ca31642018cc898c7318c6b984031a6541ee66b853506fe004cade84372ad65692839c70f043941261d6934ca083134c268804d075e0e1280ed5a1086d402e537825904dd40266dc8ddf080a37ba802c86d193d3a5e74b8f769ffb12bc20d8b18944f004400d8a269fe32384a1384149f3f085400f91b51fe1024608880909eaf083ca664931803e01ec03a893082db3884121816c9c57044496d4e218222566496d812b0211385e80280728e371c6c70b83b71c55385e70b83b30762)) (q (ReplayFast.packedGroup 6 0x191422581c9022a499c8eb8423003642b41b89105251e4a7c11482390486091412e82590a3e0fc41cb83f72189108e114842284bb08a48e5855904ba147a226d1632a4510fe6769391109a102c23043f782223b221e8c26b2b2219a21e4d1a92c1e31bc49840018002203a1d7c0010b850eb60009292862f000418b43ab8002216a1d1c0010ead078600081e087430004392439f80021d1a1c5c00110290e0e000876685af1acc35686f283bb2e7c94e41c3a74208540b581c303de24c20e9c04b0a8212a20a5c053256903561d183a0811b4c94b1d920c80170c1c4a340058a5e1e3428f4001800200146c8800503a610041358d9a8003001441a8d370a6e001400081d31a8e35bc06a8d36800b002c0028037011a0ee426884cd029212743fa87c106ea14ac0e9826b19e102366138cd7048e074c04682d7027a33ac002800b006e134426683b726ea1c72046c001199d002e002800103a620d40058d2d1a8614dc29e938f075230c422b87e88017332400281d3106a14dc06a808d07520f0c63940058002074c41a8005001632746488c950a6e03561df853c80173184002c835029600040e984cf09a213340058c9d1942325406a82d7027a0e0c65783b703ba1274002905f0fe10e0e64e8001192a0f1c2a595ab0792325caea83f7194632c206ac00b194243a461180d5077232bc0ee814f048a323a06ac00b184643a465083b703ba03540a78c8e85af0f1c02b8dae81ab20d426784d10ffe1ef48b787df0882307406a8c8b28da0afc16b8382870b14bc2a58cb684db007c49b42498e2a237433891652569077626884cd04921272005ccd70016000426884cd19d6333c66e83c50a96077461380310772092424d863d194644ea124c4cf09a21fc43fa87df0f8210fc27a837483bb000466783c503a600fc0ee824900ae4ee438a801f02c2107c62b400b83a600fc000800b199e335c1e3805703ba3efc38a801f02c235f20eec001199e0f1c226400b984e0edc293803106ea1ef43ef8835099e134466b8cdd0882307406a8cbf272213cca3640018002337400588350297116c642400b8016052c1d68cea8017002c664414b906a0e140ee85e7029635e4120ca6f0307090435b818301b624f2120d5b3115209020c1c1830d56160a0a5c83503ba179c0e9839f029609b406d893d048214342a488a92b261aac3794241927a14bc65189850a3d052e1c28d9b001634f41d581dd09a213341c58c4d048233fc6a787cb0fea314c658849d0296348a1c5c3851b360e2c0ee439f83ba0e141e88a6f1b3631341c5cc5309fe32c20eec385000207721c2c2470016000441a83851a6a34dc616845b09fe32421c2c52b08020e14000838b21d20dd43de853b208231121c5c83508b6360a1c2c00b070a34dc1d98c2c870b0ebc1d58c4083bb074c1358d888017002c046c8350a6e14f40e9400b906a000400583cd18d9002e41a800108ba115c6508d7f09fe30f2000c1d3106a10e400580010a6e35bc22e853d194a4e3c1d484cb1881000600580011a6d002e00081d309a2133400587e110521fcc6a781dd070a34cc6488cf909fe0234616849d269a00e402a813d1a760f44041438580161f8441481d3106a14dc1c291850a7a4e3c1d48c5c870b20d429b800b03ba1f8441481d3193a13fc61c853d079e0ea49a68d7683bb1f844148001106a11746a78cf9011a4d346338d3a811b0ecc1d88c2d048234ea005c00109a6133c2689557183a110421f800b01aa13e42e9838b0f9e1f2c3e487270fea1f440ee83b1070a074c01f83b3106a1174685808d0bc630b21c2c1d3192232748c28cae83bb074c41a84d1099a126c0ee8c91193a322c29b9185195e4e3c3278c23191e51b46c682bf0707366464341dd906a11746998d0b0e5613cc9c8400189a6133c268839f07560004220843f000a0772000c4d309a21f8438f88290f820e0c1c284f100010e7e23687bd0a760e7a236c4cf09a211b4aab8c1d088210fc00284f506ea0ea41d781d3194a3104686803f0e2a178e46e881b173d11b63f08829073f41046a79049188233ec1208d9683bb002c27a89590709074e62c81d308da07742018ca883bb1b543ea86d703ba074c41a87fd0bc6162cac988bf1b460eb46a48417073e2b7c9af48bf83a6100c62c47fd8faa20d42f1801f02e51b5e0ee84370dab29bc2f146d18dba46aa236c7d508da178a351cadf0dba281a236c46d106a116c41a81dd0b16564c29981d306e6133c26884cd2b1e0eec6fc86b70d565384537887d01b6106420b922918e21a8c5ec8bff180240d42768a668d4720d435b84d1099a4c3427781e324f62e4c5db8929178911b60ee88350e564e4423684f28bc7074c62c84051a0513ce41a84d3099e1344266845b261a19145ff8bf7085e2f62236c8350e5607740e98c590752116c32285552119113602b92b483bb074c1b98c6283a72a3441a8cc90a6e11b41d4845d18b2133422b93430d4607740e9816f0da21134764864509e62c3469044f3877a0ec461884431865113623683a9199220d422e85372686074c0b78c59151a07743518457089a13cc32285e3077a31146118af71855178e6d18caf15ee3482226c46d0752332441a845d0a6e4d0c0e9816f18b22a340ee86a308ae133c26891e503124e8436e8481089a3004ac58d2083a7) (q (ReplayFast.packedGroup 6 0x1c2c4244363a41229148898a9c85832a4c2438aa0855b1c0c37e8c1a81632a8c5f8806d143500ae1e5853106fe004c21b8357079614c41bf8017048a004c8c2875d26860a9c2bd854b0a9a12a421b891f055a00ac218949505823bdca4883630eae3de4a6e8e5d1f0e0d94578826106a60c3c7a480b10442021c5d2911e86c70d8c4f944a9879614c465a837f0026186421b8357ab5e15ecb25927b08620fc40f387d6855b0f2c2988cb52b5e0a9c1bf8013230a10dc156833324e60d5c935861886af09141e58531054e4614ad7837f00260ab419992730eba10dc21882c1002e247c1ab8af1241a3fe425491a7144512a6298918507961d741bf8013086e10c416082ad048a15ec2a682a72b5e0ccc9398357241a2bc400b891f196a0054057865f053a43dcaa28f1a855b0f2c21b8531196a56bc153837f002646141568619184a49ac93942ad848a0f2c29893430af615348c2875d06fe004c21b84310582005c48f85490a8e32d4ad782a7002a1c4c2548e99055912a6578829d102a43dc37a876b0f3612a43d2ca2d1c16271a3cdc8b708451dae49782d110751c4e12283cb0a624d0c2bd854d230a1d741bf8013086e10c41608017123e4e2c2a48547196a56bc15380150ab6161c057865f053a0a7c174835703ea1f5c1f8876b0dea36dc51c8a5b0fbe49d232fce99233239722c3caa9159a1286107911286c727bc1b189ca858315ec286818912260fc40f787d6854f09141e587d105820f2c298875d1dee12840c18f0d06fe005c3d2801500264d0ca7b95af086e247c984862f053a3bf46e88f051dea22dc1d982a714a112861e5853106fe005c3d280110a964cdc2bd851f0c5a1e6c2c342c1879614c41bf87a5030600449a1875d230a2214a7b865f262256bc16093370c5a4c2421b42c182de22dc00a843709ba4c1c984862f053a0b0411e882a8583005414e816f116e18f401582c1114a29442508a2927b6242c3ab90670fe203ec38942c182de22dc00a829d047a221caa18dd71bb60b046ec482b9e563e044158a4c910f0eccaa18f371eca0b047bc488587961f423d2c3cb030632d4314847b0cfe10dc9848a1307c1013e02783b30f4a266a06ac41f01a9216e5c08b7d15860f7c25f90fa8ffb1ff47f748359e0e30bc7f4482999d2327a40dd171226517c614c85f10539205637983211101023e0479478901f203c25f908a901f415c5f447fd87f63f1a3fac21f24ad153e439854f07ad1fce22b847e8fd302048be47e18d3242623efca5b0b4a297a0bfc17f1cba091c1e693190cda07dc13390cc8fab14dc9c7417fa64e05fc7c341838306183c23d47d184d205a23e4c6b10de51f0600f85030a1a221a3dec26915e1103ead3840f2485056e264815b243d1d9e32d858f00091d5e6ed93a51ba11a6e88d869b22391d1e1e8928e8e4f326c5934725a14a465a0e8c30b245a10c40408769217e15e478891d308ba07441eb46d786ee2dea36ac1e321a506de9a88053036d19c65e68283096e130c5e445ef88be17bc07446698e063d5a2f3c2d722fd178e2c7925e8b873dec6e044ff8dca18b467744f9997a3afc1d98dcc89eb014421644f3885607d424141c38222070a228c4510c3111be060846e89e3004c00d896f0105134e3798975191113463019208899f392478583ff1dfd132e9bf89b7091e282a254d06920ca101c74843f3807e494ca42439788023f321b8c0b500890aee15d8907142a12ec50c41b780a206da14dc967110908c610c88f884530e745658489158d059e0a3801300360084461905b270d051e35b8147069a4e4494841478bd20d3414f80150a6e1acc0b3814709d210bc1bf41478bd20d3414d814705ae0b8435986ad19ea0e5c12582290a6e099c9c78ece845317a41a6829b028e0b5c1b8806502ce14dc35986ad10ea08a467a884d0c8a0a7c00e8021002a09749c7823086e30f0cafd423186664d3c0f38d7d216a4f7c27d938b0f76480490241678bd20d3414d829f028e0b5c29b802127ae21341148370828f14dc2f4834d053e0054114893f06fe1acc57f829b109a191400e94730dd60e5c075825d028e13a41ec937b02ce086a0a3c2670a6e17a41a6829f002a08a449f960900420fcc1bf861307521acc57f81ff05362134322801d28e60e5c15f80eb272209749c7843309ba13b40a38c29046212a426584cf09a20ffc7969125001e43d2268d0ff1e3e003c87044cfa6b63912265c4cb099b0ff42038e328997132c1fe84071e42003c87144cb87fa101c88044a9846210fe61d8fdc846310fc118849d9d8e3b8c24dc3fb1dbd08c61188dc31d86371a118d4d504621dc434b87351336393c26c8e52846308c4a538ebe887f392c6dd8e7d1cf607cc73b41478c8a51cc2d786eb05d208ac0a3843f08da126c2038e4689373814823906103e63c52236d0632096381c0f98f16887f41a474883ff209d051e41d9495017e205c3c28743019e03440578423028e053c61d8f28884728d417e8a22872f17a41a6829b272214dc35986ad04ba08a41cb893f048e2bfc21183cb0c2621f2211c6b309d244fc10d43978bd20d3414d86ad0d66156c9c8826704ba21d467a8c250796363c4f8884d0c8a0ccc9c58ecf216a444c9ef437184c222ec80c425d86a2185c30985e9087e42b40e4872b27220dc422d845d22b2) (ReplayFast.packedGroup 6 0x49941374977a4c6539a435c86b00ef01dc8be49758df652a24b7c53f093d1e5e2db879692cb10bc5bc496387a21b024acc90d22ed251e0f98e88879f0f3c32444ff89fe199a49ec11118dd24de9c18aa705fa297a445c2b31e15149e293888a925f3ad4aa4492986822baa483c0bf0e2f4db4a91855b0e2e200247bc0bf041e1c1ca8391130f5e156c38bcf510e2e092a461d38314b60bf45514885817e033c3a1883110c519ae8de863327091636a4993eb0739162e5de8a8a8b0f27dc39380d315a621e458644d384c2483a1b1cc8910150d5e58182d5156d05ce102820f1379005e0b988c3022a044c01d8043007e005c977938b05da4a043179219241a094c984866d1ae2156c44282fb06c5094e30a858d0fa5005e0b988c302260bb401d8017002a004421884370e1e161c11e856f0aea25dc2de8253250218bc43a83110cd61a349c34253918610c4176801702e6004401d84370b0e15bc387857512ee16f408a804304a6099413490f90306062c2c491c320e633bc560874e84a7004401d82ed0b0e08f408a8113008600fc26941739186044c176803b008600fc009801112a223dc0b9880b11860044009803f008600ec0898115292a23dc21b895105da09a41ab824b0e36352ca2e9611015e0c9c22d825286af56bc29683572b9105ce21b8431022a044c01d8043007e005c00984170e3608f4269817304ca09a42c596012b7a4d74ab595c91dcd23de4a891990fa63aacade8bad1c29230e021803f14de1f4c01d82ed0226004401f804314de230c8cc8d07022a004c47b842f10160fb45d685cd047a134a47bc03f0086044c08a8a6f002200ec17688c3292a20ec219919929da229486a48c38af20f6c2c3877988661936417880a8b0f404c12544d3802e004440587d31d0e43bc2c38431086e134c20c87790c9a15bc2ba870f12ee163c3b383e30c5a17ba326d49500da108c05794d28b0f202c1ee8e870fa6156c9c58579292a20ec8cc90d521ee2294217806b04de0ccc461864d247202bc2c382ff0845230e05f839d117e02bc067873b0fb64a148898bfc917f0bec51a48a5a0a2243c9ef82fd05f62c12269c01700264a044a88431086e15bc31785750e1e134a443c017002600445444885970a444c58948818c5e15d443344d38832134a436c8091a81208e12c832a8fe7057c0b181fc829705740a547d594de10da370d15d0cd9181e46a85bd0b7e25fa27ac62f12c511be306893f0b05018687b806120010fde37e95852c8106461de90c4831f05e49564083996a478a029c249131648da028c2431f22091c02887d50cd90146123818f08ba34fc02883cd07860ea422c9081213e425484d8d850a7e181a028c051031e00240c892b480a300f40c7845d08b2091c69f80db0036014c02b805500a226341fb824901050fde1ce9145285a0fdc8f282170dba21b437040838106091c06d803d031e116402b801b131a002422e8d3f032209bc237930d01523c62237c26f2712229491887a50fe648c436084f507622f545ef8a0317ea11bc5f344f5a1120fec83f419181b601d449b81910e2a09ba0c7c247007a063c1bf85371029020e041818f879a3e42041c03d01b6208c1e793430a0a141c29b80831102042c14786c302ca19b469f839d1ad6063c0c9892707e213d2440d3430a6e2202041d3430a0a208c4428083216636bc65693b709ea40741f84083a68614dc4118009110211649a18505007a020c9db84f507e24c349394823910a221c9c747f3a15e421485187f310464282452d0b11d460ffc8484887910a106429b88810a6e14c446a86df0dd6002401e90b3048610dc8d591e501064e6c72f8e51206240b41fd9028910b221444382491101221e98c88858012427484c84071d3901f603a807c9103091c12188149057230c13748159a7e19b486647f3a1460ec484242a59df23dd41528f6089eb015c27a47f1851e37523f3c3bd119d1a46a3887fe8c9338d432486908f931aac3e4407d92de24da03bc07700fa249a3efd4d11f011f4636e86e50dd64524440470388ba3bda32fce0307524cdc4ad447f836a06ec0fe44798af24f221c4d2fd08fe1c0c537838908f2197c22d94048cbf19143b686dd231e0c34322876d0dba463c8cc847908fe1c0c53783f488f31204351810317820faa1c4c4eb08fe1a8c08180f70fa247c41c481fd08f2197a3e8c47f0e0629bc7e2479b806e4f123b5c333172e58640e34703877e13aa23fc47f262e04bc95486a3020629bc22b92fd0ed5197e32f84ea8daf0864987465f88fe0efc230448189021c0c93d81e52366197c537801f0c2e249493481470c2613b435181030dae1dae8cc830d0e273a1c7de83f48e0749ec0f291b30902197c4f883bf0fe5120693d81e52366007c276929f0d46040c5378b690eea0fb4381861708b6520c492848124d21bac13085988e0749ec0f291b3003e27c4386810314de2dec8dc837709061f9c29c46d78e3218e4a82465f803e1c3453786d708cd0a9e10a8111261d00ae01595d90e1e0f2c298824506fe005c2b789770a2a0a9c1e5853106fe005cae042a7879600ac2b782a7086200acaec870f079614c41bf82450eba087400b89770a2a005497e846303c625ec22a42a7879614c4015856f2bb24c1c153837f002e4614309889f0b0642941a9826e8953)))) (q (q (ReplayFast.packedGroup 6 0x17941964625848a363a092cf4f024917f68f38d1719b517e630e8e8a87830724b078c6f08c20f0403180db00822b3a2ebce99233116fe1078205138916e62da8ed5242d168e3cd8efa8acf27dc56980d314ce1c9a292c1f503ce03bc3e98245047a099c6ab88b1251e0ba42c3447199b23dca206c5b70dfe173a1ddce01005637f457c8e0708023812023c219008d0e8e1a6926a851714942fe849e841b1d4c3f6883f0eb24884026828a83b7084410681db1ba50b069f093a6831f05e417d82050682047c13f86cd06ba1b143638653031d0a2e37e952d27de060430e85250aca14fc2fc88190f1214ec3b286750ff616e41c540c799c6072a062c0c7018a2d920f5c641058207ac4a1408994de0a2c1dd845d180a14cc206801f0746159c185830508ae070c0448cd10d6e16a41bf8d25114e3f2c00a8471045102262b3830b0111159e14585670cc633022b3c28b0776115c20683a32021151656080508a63191c3f345139586124c56544fd9f9637947808fd31f9e07ec79c4475924e0cba238d46d17f5103621b83a3874655cc4f88088874709a453780db08620a2c1d188a918ea02221d1c5a909da184ca41830d0b7e144a1a3c34708190d2629883c12191054e0a986130516184c00f831706a24de218bc6810cfe31a212ac1112c41054e30987e281bb1c1c18b82f502a61ed4a838121041e02fc1d1831301b9054e05f870722c21e0c4168a910f7609e499588630b46077a06ec31705f6175c0a987eb0e7e03720a9c3170e0e1d4c3f680dd22c21d0c3da883102a6541a06ec20f017e048417d85d70742022c7a882790fb6088417a8a9124de1eec056814f00ce0d2496087710ede45ac12a918309fa47dc390872301ba11c21a4c6250a8a11d20cdc5a51146447a0a9c20f017e048418b82fb0bae0e840458f5104f20bd4383932b05aa218c2d1911f0a821dec3bb87ab09ee1e241a48d990ace066c24781528baf1c1c39d87af104e49bca83932b05aa02bc451933e862f02fc38385b7041e23848f792cf1eae4c1444987b30f5e168c03687991ea209e42a081df0ace4a5440c83170bad05662ce8158964f03dc05181c8812f025c04f842c9633383c84d83bd212d2c1609480f496074d2c8be8c20942f3bdc6e88ef1142e3c1257fc24702dd2bee08888c0879304441e44af994de060a26cc1cb109a43dc95e406f876601bc26c497392e640648a5495994de53ba3f7ca6f12b11d6610587ef19b512ae0bd80af263634743ac86c50fee12aa57bc0bf0406487c1a28af58f6e23dc3a1927694cf080c442c0af1109125e7a88fa104ed0a4e5028bef092e0c04533425f8a2a0a4c12f4af387822a32343c6870d163bb2572cc93256a359c3394ae19966320256fc32f267a2f2a350c0db0dba152400286a095b714b44044a9388fe1dd2546c54b19452a2e2a48ca2916719b41ce467b8cf622ca540c4c91e9d2836b11951693eb091471e498f897a59023fec62d232a4eaa34ed3cd1ef9174e72482b31ce516161078dfb0d9e47ba263c0f706665682118d17d234608c21b3d21f21e2484a14dc817175209da116c01f053507c600f80b3016a2ec20dfc111217d06e652c8a23098e297a05cc98f1b65014e11c80b3037e036c66a80b9016627d40df80db0366044405182ed03720c1c219843708220ea42bc8a810c0e014c46883d708ba0ddc1318809189255340f882831f2e1f345e641f1a54619c41168f330db20d643db874324de265c7c641b9817202cc4fa81bf01b606e4088803f172e2a24029830d2ca6252205cc0b3037e036c0dc8111007e4c1c3b686dd0db6098c8a480b9061a474466a92712bcd02e601f80b3037e036c0dc876d0dba27d41218a8b08620efc80083a908ba1b6c1319149253e09ac12286f5260e06cc08880a301ee0c3422c91d12c7e22ec9c280b90ba61a740f887fd189e317caf88f4b04420d9c7a5849f0b0a160484947fd9cea42c20f8c1f1141a191c3fe4a0d873a0d0c50647fd8ffa3fa2506cbd107391a761768f95149e1a747ab81bd0242283234ec69d149b0d0c5264a8ba60e02cc0df80db0372044401f8b9719aa2a241868d2b12912a063a394fc93eb09145bc81bf01b604444fa8307048602cc66a919293eb06fc0dc8b9701b606cc4fa88612c3127d6088830d048a2de40df80db016633541ec8f9104c609ac62489f5264a2f34527849521c9299e3e38bf2944f007c513416b822208540b58f9f016a4ca252ad2b1244519ae33582e8949b0ce45bb4a3190ee436c11b4a2da3e60bbc17e8bbe943714548a5858e94330edc7c0482990520a724d0c30b1e21260e61280828677141c4c1418f8676063a346c68d13410b261a382c8933718ac6ce40ab8156266a4b6cc3712d903b628180ec8a3b145428e48238d1a208a156c7070559285610b92ae8953184c2544a13828e34e2507c3d104b920f6010883c9417082c5184025804a2db23e0c3050f8127064e09180940f573c21b49c7a782331a204c66d0811238e26e88e292430ccc7d245c589ba24821d7c5c5075d144e289906a93370c148e3415185f605424c6c70b238113e627c8e9493170ea470a4985a86e2fe22e4c0db14a916ae06d85c881db143c076418b8b56062a28ec5070a39170e2e18d7a930714542f48dbc92f7099c684489785aa225c41380a31ea2) (q (ReplayFast.packedGroup 6 0x30c0799051118620eca1c84228187030c15f85190c06094a28ccaa115062a542e38a9c87bf143401183e91339030e0118899161a034c39385b50c924f6496e80c315a616e40c283dd07be24ec86c446f878a024c00282450ab62de411e84250acd060e00280830042008c2978005196a08f4ad78093078a09140c1887d0d0a0a7c2eb4183878a024c0028c250a5e08f4ad78023048a466474c914d0e51024e0498245048e0eec234846f07aa115c0c1446f81262de44f8824508d23e041e28247077615ac002852f0bee156c2bd854908de06e45148a7d0a3208142fe92e30c3a29d2237c45b08dd14665148a7b14ee29fc10285192422409433e456b8766410a28cd12f14ee29fc0cf81a107ed11be2348093048a091c1dd846f030713747c0845d1dee410c0f99054812709141e28f81000a146404a818301263b24537904c81270254049846900460014297856b08ae500c23e8a6f12e5060e28c8095048a091c23483d503064b1a2b5c52f2b5e115c692451988d2004c12282470a3211be1ea818308dd1466122852f06fe29bca3a4469800a09141a48af908de0014297854b08d20f14122802307ce08f428f84b98bd2175a234c0050a96006c35389f515f214bc2bd834907020f14122855b018211a44ac446fa07241742028e8d08d3025496340c1913227dc06985b50182105478187db161a209c2e786f509d1109627484eb0dba3c8a129d0072222439c887856a8373091421240058cc2196c00f82450ade28bc2c781b9000a091c57c83c504a611742348267101511a62bc845d0cc2196c00f82450ade28bc2c78af904de52149838311886e3dca129c613003e15e4122852f0c9210c421b846f260e42941a98ac115c1089e4118ac0837315bc32d8661048a089c2c88a2e800b007c2b7865b0cc20914002858f145d0016002801f062212e4234851903721a4c11e8579048a160c394825283730f14122855b03724dbc2db8a3883731a4c26e81b926661a1c90d4583842242942c185af13f11466002846909721a4c2bc83c5048a26b44d38fcb090e094c4d789f5026651b225cc469003e00142b7823d0af2196c33083c5048a156c25c86131372297c1088a2f0b22094c39490a522920ccc2e044b9803e15bc32d8661048a28bc00283c504260c44234801f09ba08f42bc865b0cc20914297855b0b1e4c2c52f82530e52429423785190ba24bc2129d14f11e6117413382528623196c1e2824506224c2c5524311878a00141888a85136a291c2dd80a5078a291c00286fb0ade08f42bc8af90666189424b4311878a00142bc801f0ade08f418892090f9a0ccc31243118a5e196c2b78311154a091425c8a970d0e11ba234c579000a137421b43118c22219a002c245078a00141888333048e2a744d988f714890c46ab98267062211a22e0caa52226292a234c57908610c462b78af90cc2007c015880b08321d9a002c5c10d8a19d4122856f15f20f142978469260e00145118a5f15ee28e2002c6c70a5e2be42bc856f0d8a11a4983823d062219d400283c50ab6083c1778631222628ea234c0db08d11b1e06d87808d8b0014122856f047a196c1e2852f0d8a13843b146c5800a08f42bc83c50ec60c462c882450a5e264418881ed24f21ca233ac0050ade08f42bc83c50c4b196c122852f14d6264418884e103da1ca42c89278800b09142b78af90cb60f1400289b5148e02fc9858aa50dfa3d5c24b80a30b5e227c1374497817e22447ab84970f5d00162bc83c50ab600144d68a3f041e3fca002c3c50ab600142d78893260e4e2a002c245048e15e406d856f15f2196c33083c50a5e219c3b3889f000a1a3413793af149e357a2e0c3c5153a2be43098aa113661b6444b8a448a3329049bb4425877622f47c043c5848a2bfc12383c50a320444212856f0b82116caea93510749170633a86e70a3214bc1e28425047a54ac395801f04c6099c2e0846f0c491706373801f0a5e11bc22d865b0cc209142e0914f1ea519d628c852f078a109411e856f2a561cac122917d003e044413186892346196c330845d0ece219c21682670c4a22bc0fc8f908c4b553c21a4519878a14bc11e8111084a007c12295af0af6091c0418c25295e15242a591a30e564a9c2768519086a23f43eb4519a29e25e47e54425848a14bc28c83c50a9615ec123816f0cb6198400f897f0c1a116c8d5858f2baa10dc212957c8a33091457f862508ba2be411e85191ffe233473c4653ab5e1a042c145198a320f143294519848e09148be8111078a007c11e80832a561b1c2c186c50a3118961e2824504561894123816f22fa044433a80832a561b14363c6e70e56007c332856f15f209bc2c8897e8d8b091412380830ade19848d1801f0ece10b42184675878a1894329c4ed086d1896122824702de11742c6caf90fa514662b78af90cc21174373876710850f16312845d003e14bc2c68571124a2be431283c50222183ca4191050a32166447e826e8a33098c8d7880a878b09143f482610af214bc509862504ce091411e91bd048e468c2c6845b0d661ab443986b7003e042c08994830a320f14b098a1b1989190630f85fc8b1b15e43128111003e091429785710fd234e42c6826115f9163631285790a5e044412287e91a7208f412385e5237a3dd42c592d311ee16322f2c6191582) (ReplayFast.packedGroup 6 0x97e12f8dff053d066e043819a86934144461806f107621e4a4a4327805629bc65189f111510bfe27484eb0dba50aa15ac2fd150d094e264897683733f047f383ff1cd906ce1a98544834740d4123904483070ee47c0414d9eee3e0c2018e5c827724d47c341018cda0f9434e839c81a7014c40240c1acba2392049cdd1056a37c2041c08314460bd455f408385f60bbc512406f864e108c17f88be8047035c28d4005800a01bc04980d30046020c1e58a6f048e091406080db91fa3f12060d009029e3a1a002c55b048a0f14002823d00460e1412380c1010629bc1e580d3012601bc06d83a9020243dc8cc802301060f2c53782451a1d040636c84fb27be4e0c7988f7911264dcc0a640db885e116c06d81b3016622ec7e240db842e04548e2406f810615c404980d3004629bc06080db078a091c00283850a5e0914080806f124a116c947926908fa13ec48793df216a14441a088f680df024c069802301060f2c06080db078a091c00283850a5e08f4122806e8203024c069802301060f2c06080db078a091c00283850a5e08f412280ef00df116c06183bb1eee3cc47bc8f7f006201ba049c2450046024c04183cb14de343a076c4011f05024e069802301060f2c53783a90182091c0028385047a091404980ed1bbe3beca6e82af13c2068c7d340ed916e03b46e88def055e14ac26d81a31bd503b6b0e88b701da1f0c1ba852b1c2e3c2c39982af0b4e34047f340edac3a22dc3a887371b0e285c15793cb0201024e7c58f8d1f363774018852b01260dd2069c2451f02020c53780c1078a001406980ed24d604ea0a6c5b7132d04ee07994b30ab6230c82890b90b6e20ea076c0c1010629bc069928f048a3e04002823d078a466417282e902624e1a069c2451f02030406d83c50a5e00140c14083804600ac12280831f0200141e28023048e0e149908950810700141e280ed2332034c002852f047a091404140ed81a604ec002852f047a091407680839322079493d80828277001494f808281db04ec12283c50046091c1dd8005070a17dc2ad845d12b603b40a681b917e2224c2db8b3e83730914011824707760534002838508ba256c2fb855b0bfa19043698893175d04ee12283c50046091c00283850bee156c0dc80ed00564112076ca7d14c2532432040d3800a14bc2bd85492b5e030406d83c50046091c1c282450bee156ca2c8ec9298a349422d84572c1e52cc06981b912b60f9a069d459233103060608023048a001411e813b21ee0f2c53783c501da034c12940ed804603b41e286d9048a001411e813b21ee0f2c53783330ab6444c393825384ce3a1a09dc0ed066600141e2855b02764f7c36c9113216904ee002813b01da0ccc1e294bf20a104ee0768333000a0f14122855b1f024f7c9b587b5105a218c85a40ed800a14bc5098023047a0f14122826715ba2be48cc80c107963a1a060c005130502de4d38a3911ee296a049d0fd1d9500a600f948280472be404990d101260f14014824715f202dc07980232ad23b3a049c3c50052091c57c80b701e600144f8823d048a024c22e80c121ee161a060c64920a2243c21180b98682481a049c3c50052091c57c8093016e03cc00295af13e20f541c080b909f6229441d40b9803e091c002823d078a09142ad90f7079e030205bc245077622c41228f81000a08f41a4845d1dee0524017845720aa410c0378ff481270f1401489f10db22be400f8247000a09140498f8111620d2422e813b28b21142049caf9003e094c04980b70fa609bc22b80b8816f008c04983ef15f200a400f8253220a1a841e280f313e2091c2978005047a091491b845321a20f3c2c385251d9203b4270409395f200a400f8253220a0f1407989f1004600140499237016e4d4402085870a4a11c44fa8655084d024e1e2802901e62be412387d32b6a1174453809284a714bc002823d078a091450985d68053091c00f802883c307843c282788053094c00283df0a5e11a40148a130c3209841a9844903da40ba234c24507763e042348a6f08de052477b845d116111be014826107be00142978a13078a17dc2378aa3146a2a9c8f587b11072219454c901714e2132433d446f805209141ef80050a5e284c199823d078a17dc2ad846f0dfe12e432888450f72477a25cc61b05ca2992237ca330bf22a3a234c00501051146002852f0af6152c1e282450bee156c7c081b9077615ac1f3ca7d0c8229821efc0050106091c002852f0052284c011823d07be0f9c1a4845706f211749d08b6500c6109600f88b487cf099c01443df8052099c00f83d50052008c1ef83e708fe017c54443e7800a14bc8bf43df80b62a245b243cf800a14bc1e783d52b5e151c42a84f2879f152c1c6857a8783130c8ed40298052036c129c005078a09142978183847a030e69c8bc10bad00a600280290186091c1ea808281870914002852f0a9615ec53788b10053030c01180050a5e115c1a480db0082060c9d7845d2c1e31bc123823d0782018c0f184510051060e0208023016d030e2c6845d08ae2be4123824504de072405c88a72b6a3c4c049c2450c9200141e2824515a627d411e84250a21008e0c18093004600141e282450a5e030c11e84b91931030e2378469078a091c0c183d508ae11741d48093000a0914297855b0a1a0f9c11e83df079e))) (q (ReplayFast.packedGroup 6 0x2fd41498a7e87ef26b424889fa8707148c7cd436f89522ce2106c0051c5d06f61068beb037a2f9425b838306de054c5f8820d17d61f3417e8b8486df0dbc0328a01041a2fac3848213037a2ba4a798a0c87072fcc2c7820d0b0d0dbe1068beb037a2f9425b92090b2208345f581bd17ca12dc90483330f9a2804384838315d205ec1b78b8487070bb4079842323510d3e96a834f141e1b021b3c6130a510836106836715d22fc41c18bf309da519470f87b70e862804057926f16790e0e1b38ae9040a08345f881bd17ca13041a283f70bfe2e121b3c16d14f606f45f2929f17e619e41068bf1097a2e142ff8a10843b0814b248367068a0ffc930420da60e553c53d820d08822fca106c6130e1e2804ab9954f260e2ba40de8be5097e02bc10682ed01121b041998ccb0f6e226a106c61312724c2c10e802b0c5203a20dec01f095a06f45f986830e1a08348bb92fd0c2627c404481e30cda10c44cd8ada841b12b40de8bf3253e2ba41c18a7b0d462f745f8859d170906f61c184ad0d462f74500858d260e29ec5f884910dee0484180820d098e06f22c6c383088229ea1c1c4ad2a9e05b41c1420d97e21bdc53d820912a6255ca3295070f661ee410644ad895a16342c8cbf30b1f0d0c5c2458d895a0ccc5f586830e9a2fc44738a7b1a120e0a256cbeb297e161c5f984ad23fe054c4c24587814a2faa256d20715d11106574820b0dfa1a4cafc835f0f6e2a045004383895a2ba2169c11f0c460e0c2ef82d2850b32ac6cc40ff9f2201446ee8f9501fe3e6c0448f75029e14d40158a6f1f321d7429e83bd02de1f94a658a2881ff3e540288ddd01fe0ecc2c68f911f1a397c22183ff1f1d03fe07f84410a6e14f414244419f2200ac7ce8f970d3211047ca80ff0b361b047c985d91f3257c46098bf5106e19b43c488cf0b1d110622084591df1110607f859b1f2a01446ee80f70292115c7ce8f970d821a642208e5f0392532c2c38a37077a05bc1228f98888311042c8458d9f2a01446ee83bd1f2246147cc45878b361a640d086c103922bb2220c0ff275d0a162c38e5e81ff16347c883bf1f1a3e642918f9500a2377407f845d08b257c42078f9281ff3e5c7cc8f9500a2377477c802f02920a147ce84571f26036423595a703e61f3c3e587510e3e03fc25d8440850b3e647ca852300a2377477c802f050a3dd42fb81fb0446118c79988d31ec116467ce8f991f2a01446ee8ef9102a07ec2c7c2391e6516361e58f908b0f101c7cb458382923be223acd3f116500e600f803904c611d22bdd0b7055115ae03d821900ea315a0ecc1d921c9144e22e8fa2896314dc50944ad895a0d045c244ada8aa2804057923916790eae057929a871715ac5f742c3841e02fc57a835e854b405c5f3428d80ca05ba113c0bf07160eac3c382c3102d01be057806e83b32e1c71283b11c6d062e287823522a904060ec810101120a34152893903ee0e72080c1d901120a3400f81012c5642a4385899b031504060158a6f180a076404482a528a22a2c35781c902021924453816f144507665378c0501120a340ec802b29ee09a40e48227102907665378c05054a09a40e48101095a229c4de8acb04222b4456680890b362aa447b85b7158247a4ac381d8895b04045378c0504d2072404482a5114e2b344de8265291e2aa456088f682030224146824702010a3653780b7980a0a9405b86b707a2184c1ce828d13e23f2c4538512851b02dc30786ab08ae007c29a953b086e10c4009927b127e078c0f384b12b7a334421640b7980a0a94044828d29ee4c9c0b78269104607245608ae1016d0a3614682652b4a301413481c92b7e2b0462d428d84ca56940028457180a0a940449573232e12b413481c918b6229ca30828c854b15ec04482a304d20a922bdc45d0af50aa615282a385463bdc1548f5e8af702245e3416982d215ec7b7852d04d6396c9a28f6707fa3db20b4c2691eda29bc2bd8f6f0b0605a47b1458384d6100c72d457b9ed215ec537858701123d7c1348f610b1a160c7b1458d81124c9c3d1816f116e0a8c528458784d6396c2c18f63264e37641de8f6a8b07100c7b6457b84d6396a08ec30b023a42fc08e857907cd047608e8043007a05ba08ed0210dc1046e08d811d0e4115ae4ff8bed1706445c5ed43cf9cce0f3c7e84567a82e3f2a2a4c65d0cc61ea42c78cb88a8f07f423f907705d515164aa81fc8a630044583452fa88a5122295c2d927610d8e83a8b6906c514a61a68c788a4b37ec28cc34319e514468078db089e7223c9408f7489d352e42e544e1868a094a26dcfe71cda10147d344b984463fba23ed49b25f21822238cbc123aa0fac75993d488df39c42018faa88d34f243178005261111468b893e48893305480a8fde83b701b40ed442787be0e1453786c08847044407943ef870a0f7c7d18a6f07de117421187e1213d0fbe84e845d08450e161ef8fa307de41641c243ef87de3ce422e808907de116421384230486117412284591f963f4c7e78fc91bca14c42ec8d18884f0224028909f213a3fec84c90950a521a642ec8245213e599c84d8b190bea233a211c69f0d350fbe11c845d084636141f7839c884718f486f83e487df117411e866c87cf117433643df84d20f567e882671cce0f3e2038fcc878b148c7e843bb9602297a1c2c45d0811) (q (ReplayFast.packedGroup 6 0x99400a801f011211d4028866d073a023411282410462092c6d8871a811b06f458989e5011a1bfc166929f1585090605b8265002a007c0448475044a01ec0b680750b5613b45604225803e022433680b7073a08947c08499134e296c4418a38844b0e74044883b292a220c4614135846e14c443b40b78112007c00a8bc680a300543d18100803f29bc00a801f00a216a4299808915f21a740eb80150d621db40f2912109da4664135814c80a343040eb93070a6616b42c48015262209a41958ac104d6022423d82411c5e29bc9a288a9293a02dc09a873326963154028814d2502074437b842c826b36c411b823b0022006c1bf86a709e502de04481d708f6430412093c8803f117405b4015803e005414e847b03ae04d400f8015053a143c0448225043228c209ac01f002a0a74287850704ca0a64a3682690b9204d40e5854c844b007c00a946d03964a7c2a64135803e005414e85ed0a0e1454287946d0532072c044864103ae29bc984821919462c0c12581e90a0e09941348ade802b04d411e81d7026a007400f8089202629bc00a953b003a1484112932e826b039c04480eb14de04d400f81cb0e66118a09ac08903ae568c649410f93323c1200fca6f0112075c1e093c9003e0b7c170826905d208d40878535081252742738c7c821f075c04483c127920b7c10b801f05c204d4132826905d211ec997829f26ba043c2e1880e85d3075c1e0801f01124f24170826906aa007c11a801885c317a496182250a1a006216fc1d701120f049e482df0bd249ec96142df83ae49ec170808903ae007c16f822b07824f2423d82e9011209a413590cf0f7a20541f2920d2922512405780bf0c7e2b32174c42720090b8604481d7026a08c400f82e107824f249cd826905d211ec1aac67f07c10ba6044826b0f460ba49f6871b0862107c4e0801702990ba60448951029904d611d801f83ae02241e0801f06aa18cc36e82e9244604d412592b518aa119a1aac62308f602240eb83c103c607940f382e90dca092c1aa829f04ca09a419746338eda075a311c1d724f602240f282e90c66188a00fc1d701120f049e485e9258627c4218801f0c4718dc00c454d88be1b8c23143c1811211a40448ca3151656bc2a682e903ca49ecae4410f821e0f041ce442784d231ba19fc33f2a45075e3ea81d687cb3844a5e8ee08783403468891350c96449a0ebc26b21961f541f287d50a6a075c044859b14de0024134874d0eba05bc324840914be296452d89a70ab60f021f2c1d706e6109c044846307ca58ac134937887cb0dcc213826501122654080839d07ca2bcc134927083af02242998a6f086e075c3a483d10d6e09ac3b1875d18aa229c3118fca8ec729bc21b90ca8e93075c860462382de1d220ebca6f086e001429980892bda09a4135862308f64d140eb875d016e115c62a81c9114e40fc91d816f2479075e2998005011257b453784370c463bba0d4c1a903ae4b2a3a8cfad05663bea0cac21b032a07f23a6c08904d2361239fc0ff1f151cce002824a8c231a7c30846bf823a0f5a312c2430bee091c31280f7132a22ca312c24707c917661338e6681a74e34a6080e701a50e7e05f839e84a3392c7298ec31c9d026604c825089572b0c5c089e5097e12aa2d1c5cd006a0f5a2cbc20f138510a688286be87e716dc24b416bac3a168a023c26701124414133804702d6283c646903b0bd20a74121935104c6416c0208685048a1bcc38683f325520e3421983da87e702241cbc4371f4609761cb8fd082d71a142cb404782d609740238c8d270e08e49368d1e84bb099c044861304ba115c322830d251e463a12ec6130c2e05ac646938707e609141338089251e098c121823924da0c3495393ff04ba3ef4920841727da2dc47c8425da61e079c94793ff254e441412e86250b32176212ec43708524fb45fd885a82d7184c12e816b06190976044825d047249b20b5c267048605aa0dbc1b71b5d161e04a8c7f1782336200fc01f0b0d12b600f84ac818b007c062456b803e15aa12fc01f04bd11c600f84708187007c0614729803e3a8203bc01f00ed1c9e00f87ee862f007c18b433b803e0cea392c01f2271018600f80608e3f007c440407d803e01f237dc01f10d9181e00f86068def007c3f846e7803e21aa370c01f0e491b3600f885e8d8f007c3b546c5803e586235fc01f0d7d18ee00f863a8d5f007c60f46a7803e247a0f4c01f03d1026600f80988d43007c861469f803e249a34ec01f1b291a6e00f88088d13007c8e84687803e1dca33ec01f205519ee00f8b7a8bd7007c2f54675803e2a22330c01f0f1d12d600f84b48827007c209465b803e58fa32ac01f1a55194600f91be8c83007c6664625803e3aba311c01f1985186e00f89a88c23007c3444609803e52ba301c01f1e4917e600f8c708beb007c83e428f803e0a3a2efc01f1219176600f95e08033007c00c45d7803e26022e8c01f12fd173e00f897c8b97007c4b3456d803e15b22e3c01f29e1170600f893e8b77007c49545b9803e24922dac01f1245169e00f89108a3f007c28f459784c60caa2c8c2fb14a5083610690728b1f391c203925c806f00dc293405180a235522c6d1f505d1161e29992c3127e1f22263c05307e512f62cb9358895b35d422544419f6e3d0c7ed86a51ee1108e13390088527) (ReplayFast.packedGroup 6 0x43dc1158797168104ae4659626825328140f88065037a04a44b58b40825313746b8817103e204e426e81d724aa251408e81290256173c188417183e201940b88bb3027206f43828a0505da0c245c4918b0f164c145e19325032107c60fc829303e20c2626e8d70852707e426e8e2b1ae107e60fc82ed0f9907e692381bd0e0a2814108896112be482419981f906562d020b8c13909ba04b418492551ae248349044055861254ac096862f02e2247402a803b1c1104e626e8bf50aaa103426b82930272152c576830524a915569438553968206f43828a05042216dc05f87cd1eae101c8f7440d857e28140de8bf5268e201c416916110023d441088b41017e09e4b13840d01a2012c6cc802d0ee21cd489580728a9728140de8879168114d610583610f661d4c68d93048a67126432b45319da6112a0fecaa928fe2c4202dc05b03f914b62cc851e8a43085c94b450d974e16945d144f18d3e13c2282c221004513ce55085a5153913c691992790a3d0b861708a0289a7222c7f743b3876643b224dc00702dd0ff61fe858f20d90ece24d83b321e5132e05784ca89673edc0078fda895b02f406844a585b6165208cc4fb08fa046485a44a19b720ffc6f143fd8b1e391c1fe9052893b05fc1de8f8089370ef41d88e2888f70ef47f042b58b220ad452940238292008a228d119217906be98c81ae8767390c1d9912680df01bca4a443f85f63e020e7c01f248e1b620e1c14d0056399a0bfcf7700fb3df4004cddb079a05fc0a590b30012073c278938f08b2141403e83f12692070c9868a9324e50f2e7c28f891ef200347bf41cf9bb600240bf81cf2166163a0e7cddb00123e1a02cc59b28ea101c2c7845d0886115c77b8059208d0126024804b1dd1067604c8a6f098e202c21f8451005a02640e7813d08ba11ec20383ff2a9644241df83cb21c206748b8447b88ba114421f8099039e131c537813d2a960efc1e581af08f6311c886913688f7438c1fe90f488a3114404c8a6f098e39c2228c099098e29bc405809908a20f2caa54451813211441df954a88a345c404c845d039e131c22883fb1d9a3adc00684591d89114622e8eeb1d7a003422c8eda887f0264263816514de114404c8a6f02ca1334722816514de13349ad41cf94de131c080c43f0939026604d80070112073c04c84c7020241640d7847983c20ef422a8c3b220644a222ace1b09363b1a0f0c1e108a3372c6e283fb1b9d0786266935b225106be8b88e6f10360ff48854101811209140804099aa96001c22a816d11fa13b40e7809b035e0dcc3ae84590086042c2828099013a0fc40c9939d15821cfa0d7c0890432129486a9009082e0ee41d981af2176101c75341cf89da05b400381cf098e0d4c22881e101120864aa584a508361fcc0c9880f09b5115636d91aa88a3078400384c70112202a198c5bd0b3107860e78007098e022410c816d0eba116402184ed0216141428391ab094a0d4c32a88290db64c3491a880f07e206e20e7c007011205b40f0845d039e03fa0f0c007098e05b40f084ed241907860448e9a839f2dc435d920c812f0e7496982f7015e2afa003d54f0432026c0b8812b002a08c4aa584311e6a05b4003875d0086407c34384ed2356141c36d86df272e0cc404b90ab04dd001e2768219013605c409582312346552c2188f3502da46ac36f8007085a073c47e92870299001e8d586db0432026c8d1800722fa05c479a8b030ac6140c28791d5096611547584101820211420e7c01503c2073c2c585a5145907be6a9880b0aaa1f4a04dc09b0d86059410c86f70949026e0b281ef0ad6026c0f488dd02da005413784ed06a511d6581854b0aa619ba226c56f0c5619ba213c5790d7d03ee07d81a6881302fc0bc817705350fde11c8f0e865b199419643f384ce0c721f2ce6f1ce639246dc81fb1cb10f0618583c087c31b4c44943d1886e17621e0c6130e160054b1586b887570054309870b23725474333867f0d02175a1bfc6130e161ae42b6898c862f0c5c30980890d810c5e309870b062e1af21aac70707e50d3e17d87cc86571d042714327825a2952174c0151fc10b96621873e843b12fc10e42e1a6fe0fda16fc20307550b361808758858f0c1c23c42c5828e388a14cc03b251509fe044826e84d3235c229405b83ea016a132c351095905a60b48f7084830f441a74225806a1b1a0f0c65f0e3507663558e8481ab098c269405b80b603520adc34502b501c61da8070838707bc7fe41a585f60692030c63900c106ae2b7871e834709141d4816d042a044421b82432312566c0ec80350386262c0ec8041203d064613f8e1c820306445d040b7858a0b1c0f0408d889a589200fc205003d014660c85c2803f084c2cb40198b562b0200ac1d700a2156c00f8015011229bc1348265228a0234b1590a908d24c2438791c30c5218ac00c80b7037a2c4c4f29325094102de00a80510a5a29bc00f808d0112040483980b7266e119c00d86a7260e1dd205bc01500a214b453780b702031d7408040b780a20234044801f261218ac123862900320994387826908d242a4b1591c30e9e4c1c560408d80a229bc11e80150112328c5468a8b05ca02344548327034613b48cc408d803e01445378015011209a48a2839d04ca156c2cd81bd1626279404681aa80a329bc13481d7016e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cea070c2bf1c5238e47188ec319060b746fa4059857e39bc02c8dcb1b8e370c1fd8ec31b8a36ec3d486ae80b300bc02c8eb91d7a0da41fd8eb71176320c0358085004240ec16e8e7f1d0253542824059805e052429182bf18a214fc0f9872f0e6e3b6c29d916f10420fec91f8d990aca53ec53189a480270094008801513e2137408f8f811bb6004c22e83bf08ae3bdc23680e100b2251c74740e180223e0408f8ddb004a004c22e8ef7029249ec0f1845709de0054276929f191a0e8c133857b1f06288c25f8a568027004400a89890e260fcc0a640118e1a0044009801501c205341fa8267063a3832070c025002600541d194870e1a1db40f280110c1e185c4f884310b82184c276929f233201bc4a88add0e32448417392150ca64a3c38d81b7125d004e00880250c2e184c27689f10e1a4a7c22e853d08ae4d0c3b6801503c60e8c277938b00262dc44a880091f023bdc0a48a29135a29dc25f81248027005401583730862004c20b81af03c212741de806f08a9004e00a84f9076601bc203849d20e10046012860f0c2e27c421885c10c2617dc276870d253e022412283a302a2117429e915d08ae4d0c3b6830d0022004c32281e303ce1abc0ec84ef24d233bc199842d07ba038427c83b3080e367c26587a481c30c34322938b05da12ac0708a29135a22840ac812481c306f418682bf0c8a0bb40bd82e91fba101c07080e882f71e9407e8251015e0b820a8c025048a0224307861713e210c42e086130bee13b494f8243061a0afc11c817b0666051c133826105ae108c936880b0bd607bc1ee84ab02a2088426d8159837a03a425f8b3917ce27f45ec8a77129a05620bdc0250c2613b411c929f061a022412289f10862185c307870d24d20c7421485b9082e3934463880b290a11820a8cf2f1eb21a447a640e995d62b8c0c08a28804b005438686b90cfe1a0401285d70c4d0096386876d03ce07944f88151085e1ae433f86810d820e8c6da91b9109213b494f826704c205ec01280e9005605f420b8bcf04963b4c499854c804b1c343b681e703ca078c4f891b909060e641cd8025082e19ec050930306fa202a0bdc23902f6063c241839b1dca08da0c7d21502fb10b41f884d516d2118a0bdc5030c6a155c75884d50859054638686b90cfe1a0442484ed13e24a7c21883eb0902177c074802b077e0ddc31d867b02a208e411a919907f905c61e58f8682a33234a4288ea828707d429540b78b6e02fc05b822682733c241598fec823f0194076c17f01da29bc7c340eb8cee245c07593852571046e1f18432812b092c7e58095048e3c047e7811f0c9e050a04ac11b0a2604e403ec24904763ce408d80051f9e090c7be807d28be149c7e5407d80ca3e8c1238fcb1f9e0254327824300f9047e07b80951f46517c38e87bf0f12047c8ce8fae823f015c7e680951f46047c2008fd0823f075c537954b1b5d02561358fd1012a3f341fd8fba812b3f2c13583c5023614dc04a853d07520f0c22b8faf04d23f2445d853f248611ac20895951031046e08f811a8287090c7be413994de097208fc26b04ba3f4c7d183ef07be0e141358247078631947e58fcf1f5e191c921881d104a18146c2816501a5046e7e986251e0103e60d183c881c303f438386ec817b032c53f812917de553c05e8bf505fa2e2205eca05037a23843db874301c204a45f780cb14fe05b45768099051a545a024c0490959000e05795171eae02ec05e80030a3503865a08a05037a0bb447087b70e8604a45f780cb14fe05b432c8aec8197032c17d8b888197032c07c8bc28197032c070830717662e240948bef0e1e063c8f28aec81f306f45a085b70e0e032c0448a05061e03e4576834b092d03e60de8a0516824b3c06580e1060e2ecc08f88e10f5e082405f83a1011616dc5c48f510e0e25844af815102ee01a414d85812ba10386065813d17ea0c34070849117c204a45f786a317d228140de88e10f5e3d443db8743041218e4954802507023fc45eb8e19168202fc13c822b109e03e40a183a102ea05ec57682170d8a10ea07cc7bb1409032e50281bd11c21ed441687af1ea21c1c070820912c2257c0658ddb00d2050c07c8aed168216dc05f92cf0742022c2048581265503e608d834b01f1046e502820901c2032c6ed814301f20c3c03481bd11c21ed441687af1ea21c1c4b0895f168216dc05f92cf2656167c1d0824d01160a6c9ae817d17d103e650281bd0e0e4c941618b4081972e2400a8a05037a238409e8065192605fc07c9325019603dc2bd82671d25032e032817f06e604f43db87430f661d4c77b80cb15ca028c81340f9827a324c5c4812917de03e477b8673256a085c0c3886081f304f40948bef01ee03f45768217030e46dc4308dae81c3038450281bd0e0e14d2070c1bd168216dc50288e10f5e3d4440b87b30f324b3c383820912c2257c44991ef0a4615042c080e10c7a077c169849e81c306f45028b41259e08242db91ef0b0223843d78f51102e224c2a08523017e1edc3a180cf010e2e2411587b10f661c1c033806902522fbc4b0895f17ea18840ac8bb31b322f843b884f70d4649b4390811b0a022fa413e80f902fa10f40704129825229fc50281bd0aa60bb4a51813900ca053c4838b40827304a40de8a0509ba04e40f5833f017e2d0209cca05037a) (ReplayFast.packedGroup 6 0x201c4068f5122c21ee41b082ed0b1604b458e926f0f76028c0328255288e45f44f78b1d017e4c04126827504561ccc2c64091873a1c244f782110ec2138c24981bd012213145664151873a52fc9048493037a1314566814d86a20242099c12514b6004409991fd0f6e1f1409b83ab175504de4f7821112e904ce199831717560d14526918b15990496008870913de084409e80ed073a04945ca93bd09ca201c4069161090a1ee4090813d0e1227bc10882ed14d62c7405f87bb2a0e0e7c8a98065066605d40de83171756293458f8f111a0e1742092c0ed073a04f400881d702660494254889d175a2eac0f681e5026e29ac4648acd0d8a071c199836a824b03b41ce813d00221c244f7821103ae2e7425b84e310021fdc56482ed14d653d4954864521ee3b945d584390aae19e411e84a72bda19b41ee868d0ba103b6473801081c318b4962844729d203848a8925b0b2500ee4f983c914be493c59381da802300ec1768ba313da083c0088b83029a2964076833302a20e742b083c91636221456540ed80222e0c4f6820f17461c1c1af87b5105a04941d580ed073904964f6820f17461c1c1af87b1107200440a68a59086e075c5d3850d24a232ec84e8acb1736099c863401193da083c5d1870700220d7c3da882d024a2e9c16a8b1a824b27b41078ba30e0e00441af87b70e861d7c01d82ed03ae04941a8834d15962dd4057951702f201940d3837f01ee05bc828412597461c1c01d82ed13da0c5c82883c916360b44565401193da083c01d82ed17460ccc0928317296a41443f483c91b1e2c6c56c801702b200448d08233122d0496199850d25322f3401d82ed03ae0f2452c905114d20494370862f19ce45249cd888704ae07720bdc5b7041e1c1c1af824f22261ebc29181df0a1105666c78081025a1f043358c6b0dba1bac125855b0aee444c19986e682a30ccc18b929923162f3201dcb1b02a227b45d188e10f6e1d0c01d92cf24de0934051827f13da14340578351159505464f68ba311c21ed4416870726562c6a01dcba313da00ec58d85b7041e238444987af0ab63d44396881681db542458d403b80ca047c0bf837302a203b401d814d14b103b60768151823e2e8c1ce806513da3e043d389c9025e495456580af133d03b60eb8f8101da019408f817f17060edc0a889390a1a41c20a8c24701db3e0477b8ddb02de052452c403b81da04441e0815113da2e8c47087b110722e0c4448b8b25322e9c5659035232e19b43ef85f7082e21945cd803b11ee2c6a01dc03b00ae116c25a415193da2e8c2ad81111596080cb1b889281db15e45d189ed01da06fc565893924a22e9a076cf8114b2047c4f68ba311c21edc3ee80ed03ae05440a4866d07023bdc20a845d171620bc1fa41518cda03b408f86bf07ae29640a48702829b2c6c4f68b831746469c1ce83ab004904965d189ed041204f4076905114d2049439d91611ea21ed49028333062e4a6458d85b7102e08ac39e412593da1eec58d40e1888e22740f684ae8107003c67e8a2c8067003c0708033260e5242019c5b7041e00cc2d292cd23de0b1c98380828067003c31e8a5f058e2dbc17a92ff259e298c019810317210386383800f0b6e038405f95072a164c7c3db85a5015e0ffc3ee8ad123ee48742178b9081c3269c4f9820b0b4a093a012c707004a553c06ec20f017e1c1c2db843706160374a8594c324ea2164199883101461f1412a8ad112ea2b2a06ec0bf0a1a04747d1840508024b2a012c0bf0b6e009403b80dd1f52454c28640dd84120374a858b83066627e418b80bc80ef009405f85b7001e01dc06e8b89259a4c1c56140dd95221d14a6140778e0e003c012863d017e3ea40368a91260a1cec1768f51041a45e4019c5a501ba2e62012c5b70756083c52f89f9259a29649838a2280271cac46a86b4802301dc8d2400fa53e13b401286130c2e00444c4927b002a07fc0f2800f05da4664a4a806f056a004c356814715ba4484173822b0dd620ec13d873b2535004e27680250c26003c8cc82ed24f6079400a861724d24a3c6a885b8801f004493d81e3004a0054240898909da4a7c009800f0066116c0708c8d04ce5262070c0250022120494f84ed0e1a262400a927b03c600cc22d86130d96079430b880b01c200846a08683063a0fa40a380290c06154435040e1802226243868025002a202c1228dbf253e13b493d81e30066184c36582bf0c2e0fb4a20844f0d5e4c7480480e101d3136c2038e3e81c33eac02cc6911e8500ce230948516d23f0a007c0250c26004427680130e1a1b2c122927b03c600544c486170c1e27c426e83bf08ae13bc0078267220a1abc214400f88ae0efc1e6845d048a00540078fe10066101c7ee40339cde3b7c6e48ed91caa3aec29183fb28d6036476388bb19060fac042802120760b742be8e83117239f2007c457077e117415f80150752003c78580331ca6393c76182391c9500ce2038f1d1e4e3b0c1fb400f88ae0efc1e68245002a0ea430b800f00663b0476e81f31b9d00ce15f84b31c8a38b471d84cd1d86320c16e8df6801f0efc1e683730752016401983ff080e0384007845121c243ac29188bb19060fac1b480d9010a008481d82dd0afa575c80185e10fe9003e0a4840707fe00cc15f83a9001e314489190ff0e5e320c8b782dd1b32)) (q (ReplayFast.packedGroup 6 0x1b64756401185fa1f1a000c08300ee1c1c008803b004e0094000800f11c2541c9c182f5058e18c2041c07700760044041839d0122464406840918f6e1d0c0488001001e009c00880dd15a1034601d9383073a01dc3838011004e00941d4800100660342041c7b70e86004401380250002003c0418ad105be54545c84083804a000438787b5105a01dc01380912362544c562403b804a00040078083073a1c3c076803b14bd03b603b8083073a009c00890232a9e0002068cac702062b12041c63d004e00940088001001e01dc0688a5f15a2020c8f587b70e860376057926f1641034603b80270022408c03b8001004a009c04880d10bba2b12068c027004a00440008a6305ee33f455f409180ee49440084077804e0044000800f17562b341a280dd243d009e012800112ca009a019c20f06c21ecc41f87ed0ea6124409092212a5a0b342398755009a01a42ae83870e960412013c00102da003c0138a5f01a22e42013c00102da009c0198b8d0b4a03b2019c0330022207c01986fd0022083c000816d004e0e744a5835d0f6e1eb43d987ed00ee2ddc4378b9d000205b452d91e50d461b6c1608b9480ef0d2c03b4033800205b4012800f01222e345c885a501da00cc58a40ed80222e3410782b523de16dc58a4091800205b4007809114be0346000800f175600448c88a63073a0bb417a846916dd024619c8011066600040b68025001e01dc5278b772322298c1ce82f500660b1c58740778002085c8f286db012100960128001001e0344076839d2a9e01dc590402581da0e740688001001e0044089802500224944554411381da009c1ce4077802201dc00040ed8c7a0044068820f0002003c07680bd234e158452f816d022614bc2db95351126019417682311459044e000800f01da034405e856101a20044000800f041e444c59040ed81a2004410780ed022615842d284e88227034400880ed16261c1c178950681db18f400880d1041e0004007834501da2b0c0b689511f5254fc58940ed868a0044068820f0002003c8d3856101da05b429785b72a6a224c03282ed05ee08c455f40ed866600440688015041e225c51c40d1837a03441ce80ed14b6469c00840ed81a203b4182812d00020264ad140ed873a2dac000800f175605b45668011041e0d1468a80dd95021eda068c0012a9e00040078bab004e2b341a28011037a296c03686fd041e2c7405f95070f6e1d0c0684027a60e0002008c001004e082c4f7800f13e6169400889bd2922094a008c001260e004201dd3c303a1009e00880012a9e269a008c001001e27cc0138011134e05b426489bc8023009c1ce89ef0002003c4f986f9027a0054a4a803b002226f4a4882f909821ecc3d789eb107e1a8c4f484910c3a54b497483af214d004601d8001001e27cc10b91e50db6004419c89e301231aa48cf4011873a282c09e9495073a00444f7403b827a52541ce89ef0666282c008839d0002009c1998a0b0f661fb400789f3137a0d4c26089eb0d4650d44f44027804e05cc000800f292227bc4f985a512ed009e000816d292a269c1ce89ef0a2e004629989e5000205b44d3820b001e27cc4f7896512d2279a000c0010022009c4de40118022081c0008091248a27cc01d839d11ce269c06e92090f9a0ccc19b82ed25a6278c34289cb0b6e21fc4f28d8f0fd20564089810b065e08cc12b930281bb0004b2f403b8002004492289f303ae0c5c2548333120227aa013c00101220044013815313e6272c2db821313f1009e1ce8001004e03b44d34027812200044e585b7073a004409e821310fe2794ae68445054e0bb426f848480030244008802700760e74473800106a2025c05180b50166037451c83c90b4e090c42b409786a2258c50787472b22454429840018022024401d839d000204ac06e80bf0b6e08443828879080e53fc8f691ef045608a417690f7012d04ae2628aa881bb1c142db80bf2c4e3d5c04687430c9e20c448240018122004401d839d11ce009c38291fb0f9a0ccc1768001015e47640fe885d035228e4342806501ee46b41978d8f086e098c7334001812200443e691fb04220004554403b804e00440eb831702a612a4199869523f5009e0088091004e491443c8b20804f037401d802681bb0044108809115522b44065c5b713f100ee008821101220854088803b05da111446c80cb01ba16dc1ce897910fe3ea48f640cb886e024400881d716422c4c58b85a5090e445201dc01102661f32013c0270076024447087b5105a1edc3a180110f9a1c14095403b8022180459040278022084404882ed00761b3c2db883b1642032c2d2802723b617dc2ad866c8197130c008403b80220844048803b13f22b4201dc0cb066600ea065c01104220244a5f92050f6e1d0c06588470f76053c52f40cb8022084406580908077004410880910076032e4fc8b2080770bb4008821101221c1405f800109860a0c52f89370076032c17a857916de1ff439e83bb04761c5a099c28312f6431a05bd197000a58aa000d17510023d443e2880d0b6e47a49bb870523b225ac8bc881703360c4c18a839f000202dc0a0864306061e7c6cc4125871a584a048c12514b600440488bab248a2b3409991fd0f6e1f1409b4133866629340c38970812304cc0928a5b00221c244f7821103ae054419980911002) (q (ReplayFast.packedGroup 6 0x561c4eb41b1858e273400082ef0e1e056c18b89df036247944dd41b18a8602420adc3330e4e056c05281b1069647ec2619207157906c6199872702b6029404889df09860d2c4dd93f104e60bb42fb8f1082b70ccc39383a90c7a02440ad93070322277c4dd85a5040a094a0c9c4c90122169433c922b24b2274c17a93c30049064604887072a0e1ed44168191157a46c4a8a8ab08323024438395070f6e1d0c92882df2a2a2d1a0bcc0910e0e541c3d88839157a32ec55a91312831056e199809116ba276447a88f10b4a083c27494e70d9e16c42d9948d05160002048c09116c20eac0488b61001e2d6438489db02b60ccc1a6835100662ae40bc8ea882b702445b0800f16b203cc0ad8ab9022224f4b07893110ad056e5af809116c2003c5ac80010e120bf4a1287b70f8a0d040eb93fb27762d4c244928f1a0a2d2a048c15b1572064c0488a470d264c1c5af800103224b842ff87b30f6220fc41c85d516961a8c4c78b52832707c45ac415b8122291c4ed81b1000102463498091164a0c140f7801116b208c40488b250d2607bc0088b5919fa01d403d91ab0dba3822048c1ff02b62d7c17b869300222d640b68ab927c61ec441c87b30f320afc00085ff012221945a9868f03261a8c5a5929504fa0cb20ffc69313b6083c0de81ef00222d7c5ac82f70c3e05b455c93e30f6220e400085ff130e21942468b530d462d2a0f7d54f0d2607bc55c924516b107be8c5816d014a2d620adc9db217e06fc07b8ab9015e056a0eac5610bfe0bf409940a58066029419a8000814b029401981d5157a2d844ef801123fa1edc3e281ff017a06fc2bc8a4b03de18b46d48b5725c64eac28583930d1617420ffc0a523fa1edc3e2803303aa2af400884dd1a2607fc52540a580660ce405241ff842a0c2c0df811100aa000421b88ac802300440ff41ef93be2d3c2459522806707bc59a820100222cc41018aad02da28f459b8b330dfe273c18091a7165646442d28b2d0a4a040c0198b2e8407273c599820124a22cda100cb3303de2cd44e7800f16620844079800105fa1f3452e8b2b010238842628aac83df07bc1d58b3683df08040f780008403003c59b8201260e2ab2100cb3324a2273a0f7c1ef166107fe0f88b62825f0c5c05c40f9801e075c48d40b981e602e459f812f15760d4407c412fa40e0d0400040b981e602040008e2101722aea079c1ff01e604bc55d40f3801e03ca0ffc00f03fe03ce22580f30472121485a8241109e0c320ffc8e7144204be000883b23f100460fc81f116c204bc0088000825f07c44738a4b0926122405e8b4f010204bc000885705fa47e455e41f993ba000417e81f923f226ea0fec4930ec107e64ee800105fa084c0f889df13b613740eb8a5d19b6025c1a889d10f6602cc05a8963251e20fc39485f71ac627520f8c00103df0d0c05241eb9496494451041c3800a00ac04180dd04ce07ac0e184051eed07ae3a884050ba507860378e66835f039c0d7954c80570014122802a821f043c7c0402b805600020edc1bd0b4a02f2015c02b07be36120d5c579048a0014854962b048e156c4fa81ab08d221d437a800103b6078417d8f811bb6123c0368a0883c3125421f41db83b62a7454781e11549076e01281db154229141a182c283b700940ed8a4b148607861a18487297d076e36c931326da20cc0f587b9068648120ecd52b002a05bc088962b22fa07640e580ed050219920ecc11d08bd071e0e382b11f5a0ee46f841c7838e37720e8c4371b09071e1dc873e836f047409541af8fa21e4202ccfab00b23faa0d6c4db01d211ba0d4c90720a1069e13785f10fa240f206ac21704c6035428a951e8337075c360419186862d820c7c34313bd061e04f880a82eb58e43ba4159886e1f4a0a8c10b0e4904ae0a8812b02b205d4007816d030e00047fc95110ac2510a0bac7f902e9061e1d4817501f214dc0ac8151231204840becd390bc905d60a8812b02e73f3c7e583bd1bc905660a8812b02b22c62095c245025505660ac8ddd1f320ef41da8e9f2106005422190a707fe423a0accddd02a20ea40b78001048a3e641de9319125905461d48099075205061b98137886e0e12099c3e10bf904b61d481a30f2900ee37c85a5099200ea01ac035074d04ae002808281b3036428d4121801e10da089c4351329041671393f7077a3caa076d145000103762698f8681a30aa400040cba20e1742048cb5f16c22ccc19e8b2481072bc4000403b950220c44289202804f2a9c0078a9e804b00944d18091136600ec8ad8027069100ee4da8091136600944d182010076237c4d24027810626e401289a30122080401d89b5136645d4401875b10021fdc0eb802713620c5c3098529066626ac91381ac8123003c4dc8083804e26c4012821d134500ee01389b1004a268c25d84c11366003c4dc4027936a009c4dc89a5004a268c1a2922e804f003c4d981d7004a268c2548001292a47e2012c02502a626e401386d9136626d406589a4804b00044db803b1372009c4d9836d0f6e1f14012403b804e26cc4db89b50e0a03cc36c8cdb0f6620fc01d89af09f64ba403bc5f706a2258a01dc0f3004e26dc36c8cdb0f6e1f144d989b523fe17ec4d84027804e003c4dc8001136a4c1c4db85a51bf5009e00789b9136a169498394950a320002012c9b51366) (ReplayFast.packedGroup 6 0x2241a8862723722da4344830c813b02740a8400b91aa002c00e84fe81730d4c98686c8815b36941c3804d1be5029e1568360814b160c6ee409788fa13ec44b93de8123139c38840778cda032c22d8645108101b638884e7071200d2034c20d2399019e9c889170e55001e003815880ab026409b403b848e05840b2814b002a24e48cb80550cda1cac01d8049806605840b285ba8077044433281e906a500ce38a882a803f3a4c0bf401186b24dac2df40038076000c9c180010122145c3d9883f003e0044007803313762aec55e91a70baa2abc559810323222ac2019c03b00064e0c0488517006601244ee853313a10126008800f000600ec0248b63234e02f2024c049002200ec00193830122145c3d888390f661d4c00085a5197614945aa8b3f0d460c6c5a64033802200ec0019383012200cc4ee8a6312ca2d12019c011001e00ec00193830122082c01989df12d225944e940338076000c9c18091000200cc2d2852480670044007803b00064e0c019809080930044007803b00064e0c00080910a5e0d0c0c78b63234e2d04019ca6312ca2d1a008c03b000604f40368091002227648d38b3b003e2adc9c185170f6e1d0c3d987990416019c05180ad014e01a403b830d1646047c024803280ef00ec001813d00da2764048938314c601dc5a14069807600041a180970251019e01d8003027a01b44ec80912706298c5a1801f156e145c3db87430f660004066912d00ca01a403380bb00ee0c34019826510d101de01d8003027a01b4048801113b2469c59d801f156e4e0c28b87b3107e0004a768b490baa060403b8128806700ec001813d00da23d4008883f0f324e0c000830d1646099430f8123024e2d741179248803f00ec00193830122145c3db87430ebe04f4036820b00020d0407e801f13b202bc8ee912c803f00ec048800f003e02e44ee401f801e000c00080fd00764e0c04885170f661d4c2ce801f13be2d3c4088b410206298c5a3401f8002157c0484003807602440708003004a01b4522800f03d5000e070801f01de00cc10280028067003c2978001012226ec55e80a5155e33f4555833d02f200ca001c0e1003e003c297800101de03cc00788ff1206277c048870705fa0d6c3d9883f0f6e3d3c00184bf10a62d5c3518b4e81e70244070801f0002157c077c00f007602444ee8abb017349445b1401f8076007c008cb5b0172004200fc0e1003e075c000803b01220bf407780f303f200443e38489024a04b407d8091007607e48ad8a63156104b68ad8aae81f7020407d412581222acc47488ed000503ee920838d024a46e422b845b21ba0f5a079c00101c203bc17e801f0122276447a88f1156e000e47087b70e861c1c001817711c21edc3a1875f06821c1c05780fb000503be17e801f0076024438383a90ac203bca1287b70f8a07f44ec81330bee029409480af07a2066a077d27f156d0386000803b012203840b680f302520d44077812f05fa05342b0812c825f04bc5ad414d807605b4079812906a2342400082fd029a2ce444a8b3a829b00ec0b680f3029a04a60088b5c81e7044410a816d000200ec048869303e22d6c4ec80a5167602041fc916d24950386000803b012220ec0128a4900da29140078a4b0b4a1612052c20f03a901b6079801080770244036821301c2054c052918b007604a48ba880d0f7200041a192e123f60092094c06d098600ee070806d02a602948c5803b1496242417d800081c301b426e81d701c20d9c094815b09862af20adc06d098a04a603684dd03ae03841b3812913be49144dd412980da13740eb80e106ce14bc8fd40e180da0eac052403b80da13740eb803b13a2038455792450252184c2948b7123f612ec1b740e1807601b40a980bd098600ec0368153014a462c51f834f000101b6070806d13b202440ad93071375056e2d2820509c101b607080910b4a00ec03681d7086e00041a183d5213901b604880e124a200ec0369307155d01b604880e107564c1caa781eb00da0244928820f0b4a1c1c000852f05f64b7c29a8ab5091e1a8c55940e180760eac04880e113be2d7405e820f240a553c3db8a4b0e8601b4a8b930715790386199831716ba4c1c19983170a5d00ee0ad8317032606c401d8b5d260e14bc0c8403b807606c400080910326083c0ad8317068648143d8883901c24c1c0c840e199762d4201dc1b10002064c107815b062e29bc048803b037e4c1c5228b5d01c20bec1a185a5169240c41838b2328424c8c019403b836202440c9820f02b60c5c29792050f6a20b40c88b5d00760d5a0d8c0910326083c0ad8317014a06c447087b70f8a07bca1080910c0217ec5ab41ef8362056c18b80a50af200043178307273619bc41e811f229a4c0c1bc8f75288a04541b841b182b60c5c052857900020bb417d8f110ae6503c8cb860d036218bc9cd8875107a02ac5259245229a288433a86c5039102ae3f48b1f015506c600082fb05de056c18b8a3b165206fc9228aaa8327056c18b819313b2084c4ef809103de07fc0df81b083ff056c18b89df032627644dd834504e602420f7c19313b2084c0ad831713be02442fb89a10363009400092e10f6e1f14756419382b60c5c4ef85790e1e0b1c4e68001031e06c42fb95671342199c4ea80250c524c1c10589bb26460d1c0c989cf22aa)))) (q (q (ReplayFast.packedGroup 6 0x29410d80c9060e54049d8813f28d9032610d83d7061a1c4416c887b08ce2f0420e80c910e102961768c8d014a0c1c387946d138d02969c580a3014e0294a488ff9017e19a2054d38b07ae239492680a901ae197433185e31f89035e001830d24da025a054c8e5085e161c7e2406da27e462403695dd2a0101b60b58e131cca0ca4560804b9bba3ccc0e98374803b011400c823900960074007806d04360c5c00783d7000209fc001824d015217a40a18167018e0326b0380c8818f151464f40a981ae4932036d13f008a0074025801904fe57748c491a50152202a00ec04b008a00641eb958105da01b413f80c7000604dc10d80f1060e0074192934081e3050c5e0830d0e22107456a8bb90949031e02280190002399403680c681af0bb4186926d09f64b3c9ef40c785da000c09b80c680db012c0228019000244fc46095dd23aa01b473280c789b6031cac386c8818f2b042018e5e80db462436b82190b450116133801907ae560411c804b00da003c30986ad0d66051c2a780c704360c34130800f008a0084936800f0c2e00a4078811b0bea19f2063d5810d5a1acc2a7913f0c26003c2308617005211dc2f385bd086501b61a9826100960064022958107ae035c07a831f0642007418382911782475430d8461083a01b4063401d8bd20c34a369423176a007486b40f58472006402580d706a60984a0c80f5061a49b46a081310f3903d600c80452b02197433180f50042086c1eb861501e22a6c1ca861081eb544c6418fc481af0d4c89f91892bba038ca0c80638d92136a027d541080a3b42025c01908cd0086b03843280330084025804f04c6099c00c80410002003c882821b02b62fec0a18cde803303fc29b8ac1230e18641839351191a51b400c404f80c6012c010823904fe093400184570a6e0bb406b8613061a013c1df88a702960532027c645220a4a3c07f804f0ab203d4805851d0a3d03d60078ad901524b24471810081af03fc22b853705da2b0498680d701ea1b247e640f589d655cc0f2865081af0efc02781370d91018e0258021047200041308063079d02b605c8fcc80c70efc001833308ae4e2c0278063001e184c1a6830d109e049c27d93df017e093c203931e80c70ccc22b853727160bb41a9807301721974031404f9bd63cfc7ee8f071fae013c7d9406388ae0efc2fb842f25fa1c3c0f181e503ce3604050806306f24c0c07a827d05721e4c3d9835880e719440f681788097000402588e5047201cc13184fd077e49c42314073847213f4000804b11ca04bc00082390042012c47280730d8204d4496400d98ca02b40068dee818344f4713890b01ae04ca025c26704c2008411c80010096030410d84fd025a04be183965c825b04b41a6964e825b0c3416d83530e220c8467486f3084210ca060c4fd00e70ea4176842f024e0f94096807301820afcb2e41279fc204967ee84071cd5030663283e5015a4d4c6f740ad829204bc0ef8ef080e7406c7ef404ba27a31941d48ed11e56389c4859067024a0c3c1a9800f02a2459c09783bf024d008600080c123124894460913f009602b4131853701fe05f4007845709de4414039946d2682008458f83f12c1a0f3a039c00f234a2c14054837900e502b629b80ff02fa003c22b827f058a01042298b05220a01ce5038bfa8097030422b9189118204f411c83a904ce0984258804b01c60f3c89e845707520efc219841100e637a43d08dd680e75374039872f0a7636847db80ad1f6505e68c6835281b30ea41df8433082203646f78de9001b37c46f0800d1bcd0366a6e80730e5e14ec6d08fb91f623cdc0fd8efc809744f46f68f091e823d647378fd9043e012c043836901b104960438e271e564fdc88f84fd0efa1ddc1df86970e6a1e2437793da818344fc11c8001018204f41338261024a003cb2e8151a27a4fdc71384fd028b0ea41df843327b610445774125acba0d4c8c493f71c4e038c80b86c9024a3db209fd60727f10066020801901fd02b62038e62811737c434c8dea80e316947e8402f875237a4782813f028a00bc7aa8f3d1fbe15047f080a5029610cc20880711f620efc0a84071815a01c43e783ad0efe022c189911e82ef009410780a682d33a9439f4165837a0d544df415b991a01042298a0682a320bc9e84135843608e41768711171e09340a880a50866000c9c59147012e402c944838d07ae04d425e841926b2106c144837b0bf10546001860b22b6053601292cf146502960528f94814f009405f80cf22c21ed40534137801e2e3c126813707b603fc0a6814ba2d2379209bcb8f049a003c217806b029639ac6dc8e5f026e05365b992cf0049052e0968101026b04d409bc149099d04d62508dee8267049c094cc651e7a3f7c7f0895d1f623dac7f18f55043e0d942ed8581093d049e632901b0292049c0948ef51e1a3bf411085810bb60d944b740d781ae37b46f486471be1035e632812f1e7a3f7c7f08f051f623dac7f18f5506ca176c06b8581010e1fd2097d01b02921bc2096c025015e28cc5318a2a82533d547ae8ef304463d1a093cfe102d212e478541259fba3fa41118f0682470dcc1ec83848207100472b40fb946204d2079c3bf0fb103beab9800f0a6e55ec32840e3801e482c8d540e19bd6101c6dc40cd960e091408b866501c61b949b08ed28177) (q (ReplayFast.packedGroup 6 0x98411c80730e1e170c224802f0702002c077844308f24462005c44900160412039c30d057e018c18682bf001e0d4c187806b010a000c007833305da00443d987b70f6a1d4c3a1882d00e6023ca848a1f0afe2a9a047caa51616287460d849902ad01ce176833300221ed4416800f055a000c2ff82cf016201cc6e840859fda37c47f78f451ce63d746cc858122e6466a039caa301fa2c2202ac07300aa189c039863d001a06f4199801d00020bb405e86f90472000c45587b30f5e1e4c0428dd11e163c2477882bd056e148c0ef82cb075d02160de8d31108e009407e89be80e7000400e8239001a015400182ed061a01cc1a6884f1d923c142428d3080e71c040de82ed02aa02f445588470f662b9c53c8bed0f2617fc0d24055801a0152036c1db00b10156001833305da0152035c53700e501560de800f03b6560a022c43709f9007600e8045036e170a022c045003a0034000805529b6003400082ed04720084018c00306820592010c73f1bba00c4010405581fe03e4a0d404fa41a012e07f873f1bba536c018804e808b007402594db02d6170c8c4800d00020bb402a8239008a008202ac00d241a013e11c8020809700748c4804b061604aa025c0ff001a0004176941b008b2b5c8d08263000604844538164803b0034133804502b2003400e837300a9011e7ee8deb077a3f92022c01d001a0262017cdef08f63faa00ec267003a00bc0068158803b00749129189060a08649d880e2803b00bc182800108ca072c133801c805f0c14185802f09625972017d189001a099c0718019886e0f3a006c2430032011c0068053047200bc022804b07b610cc4178fc480974c1c10b91e5061a2e5cb0785210dba4ae4175404584ce0032017c01906ee0034020802f077e099c131823900a6011c000960f008a0c5c02584570cc602cc183804f071e0e443039303084a13c4446404f84ce161c5fd8fcd1f9225047dd814b031a128a025c26701a501160298bfb01a6283c328402f80320034020826307b200040238045086602cc20582390006099c07f837700a6028c176960f011e07342e593031fee00bc30388d12c1a1a6c27885490ce229cc49691e1012500be36c80a7012e00ba022c26700a64c1c10b830d038a023c4a485ca801b0034022877907b50116006804700324c1c186823900d90036023801906f208e400681c901f20434022915108b203fc137804b260605d40e683bf00d6457a025c257013e54dc33881b8808b085c5bc83bf11f500360068019008e08e4130804507be102c22e845906660de41d48433077e1044062847f009e18f418388ef025211040258e591cb639a43528e62809f0c3415f864505b2024408c804b0881011600080470472003422e82610032102c22c81bb01ee0ccc1bc83a905da4c1c5bc91e512ca0efc37a86dd0db64e9c02281f51da609f415b87930f660d6a022c30d057e31942a3865b05b217d404283eb0afa01140278f3d1bd239ac7ea8f6b281a00b41b480df0fe9013e632844101c201140258e5916ce077a025d5d7080e3cfc7eb86a51f6501167ef8f411ede3f643528fb4801b00640068b652742011c11c83770696102c3289307079e198c32e837708660efc303842d08261522006c04704720064000826100960034183965d27ee013c76b400d88160d2c89e83a9061a1c4415f84fd13260efc2088045009e213406c800d01233cf43918fb0809f0efc89e83a91c4e03040a2404b86f24c1c10b8b791226479418683bf16ca061436e865a808f00640888215144e04247158018808b3d043918fb480433e64025873e803b013c48540198032131c022801d003208e402380210d8201b43954021808e0064073903b008a0f5cac0801d00421dd461a827f28760244395938708b60c1c32282d9261a47542e68194812309fc1eb81690a72153456081cb0be60c94805830705b2171c3798091018d0086023801901ce40ec0229581003a057c0b183052a42072c955850f04fe463c19185a300420a82023c045003a09fc32693571015011600e8019000203e407f82ed292209fc001824d259e510a00ec019047200740238045028e039c81d8dab013a0c141a692aa808b051c00786e31b6a01141ef409d861a01b615f806381d2016602c8dee808f06b400e80190472010c023845d0175011e1ef801908ba08e400e8019001e36d4022c3bf0086042c2198a07051e02743f9401d8666006407b800105da007413e82b70f261ecc008401d803200740d6803580861174066401d86a600640b18305003a039c8aa81cb063e40ec28787f3231e01141eb96070069011618281cb01ce40ec8c787f322aa14542878163008644c432a8035024610cc1f5819c803b0d4c1309017003a018cac0842f01c647c4405401d8032116400e954b0159007600c845d06a6098480b813d04720efc00e86c91fca39b47f48deb1fba311c7d9401d877e116421783772356038c36d86df122a41bc8f8852c803308e400082ed0032011400e80a300da003c18b80a5061a02a413186c1290e11849ae8047228102a6926926d09f64f7c3838f57017e000a052c06d003a011489f80a504c60b1436040a580da007402280192b020004472918907ae185c0078c8d008e10cc1c786fa80db0074022801929b6560411c83a90002098c001806d0152) (ReplayFast.packedGroup 6 0xb6537800d04de093400980230006002c00d844b0002525c46191791ea2209c16a8936804729bc0058f7d14de002c08f8023039e3e040068f750002006c009844b000629bc2198097071a0a1c1eb914508ba0a8a011ca6f0016047c00d80130896008c051824b0006070445b8176804729bc0058013001a09bc48c8db307f9004e53780010036003400580130046019408f8003047602544619497271609bc12691790f0a1d0c8ab4023802629bc000801b2716002c125800304563df4a4b88c3017e09e43c287432c360782009ca6f0002006c9c5800d0016004c03283cd023e29b4a4b88c3000608ec05f91570b6e1cec7a88277049a008c33987312565008e15484d908c1004e537800100364e2c005824b000608ac0099497118602fc13c87850e8601bc067401394de002c006801b049608ac001938b1eea008c11980130146098c01688b7007e2da45bf928f03b900b601280bf0632033a009ca6f001a006c005800304de093472e8013077e3a5a011ca6f00163e147c38523001a006c000824b1b6200b41eb80410046323461f946d055100b6537800b001a006c12580031b623974137824d00273dd41eb8013005900c66ee814f1f2900b645b8ef7033e0532011c3bf08ba07dc22c8034803b00047fc82f30c61006e00d800d00160f246c780db0102092c1eb8557239e363c1e48b8f02d20074360826d04b600a200ecac104ae09b200dc00d00160f246c7801388ba03fc0fb80f91ff10036133800d035a0f341ef400d8026002c1308267001e0ccc49c800d049608ac001801b1186525482885b7017e168200dc3a91f0e3d2472e8f7d0442021c2028f77077e006c22e845903ee00c200dcddb1ef201341b28e5d005a3e0445b8ef7003a008c0a38f5e801b002c009834d04ca0984133816f234645f4125800d07b60f5c8e78511082e0284136400d82de11741ef816f08b20efc8be813d127231940fb800f09de1ce400640138016004c133801b04960f5c03483db0866010e20b880a8037002c00980b704c2006c001866d08ba19b445b811d004a115c199939d11ee134454e40319f0a3e1c7be8523077e00d200dc24b0cda115c3b493c90e1e404c3158d9323ca006c065842f07a60d4a010c8c303525252009c267035a004c1df83de8027004c13380010666002c010824b0456000c018845d08b231940fb802705f600d66ed8f851f023de42078f7e80631c4419988b7004a02fc01381f70a6e12c430c813b0f1a13cc2d785a0804f009405f8a9f28b62a8a010c13d02de491c22e845918ca07dc05c800c803b376c7c28f811cba3e246238f788027099c0d680010016004c6c98231003a265422c82ff16f2153200ec4b105fd004e005833304ce09841258003077e0074009845d08b2008446188f7292900860b88f808027002c000826704c2092c00e842f09ba22dc0108bc10a6e12c422b9079002611c43308a6c804307dc06e8aa30b4a009a00ec42f1b1e1fa48d1924704321a1c67e80fb01420d4c02e95b68027376c7c08ef71efe07cc7be80f31ef100366f58e6d1fca08fc7d9400b84860034005802100264c1c01a401380420074009800b001a08e40188035886e05ca018c30d0892170c17291e516f21b7410b84310fca089420f850703da356a010c021001a00740058001009600be0a9802e804300040098239003a0034005802100620c3415f8059006a014c0744035a9b6065c21b8f011f463f2c4098de4806303fc205802e804300c47cc8383004100c6007802f868602f200ec267079e003421b801d260e002a00ec013001600341868239003a0d2c4278ec900690076006800b002600bc2e1844904c2099c10b830d16f200742218115036a11642fa805a805f004c11c830d00160034176802f06a20d2c4278ec9090a0e2a017c0130002000c18682390016003c15f8333001a0bb400e80f7005e1174036402f817a06f49b595830f66022c3c982bd0bfe05ec501401da3ca1b741338a15061a08e41a5884f03124e846a08ed30962518a009c00b02da068c006801308160e5a009c0bd037a05b421b80708023099c0ac400b8016004400082ed0026000c18b82e529220d54a2140138016004418b800d009d0046005801d001a000411c8011005e003c01885c30026115cb188035886e3f2a017c001001a00740058239002200bc018c2e50b86117437182ab29ca0ef4a8d402f80220b942e180130a6e05f40f6865080270b940499511077a24b2008c30d057e0bb40188f991bba1cfc3488f3280170044313801d001600440098267001a056437180348027003c387835304c20c1c0098035202e00bc32e8362805f003c13083530e1e0c1c00990172ace23542f74011803a002c5b4830d047200442e1845d0dc6010c01a91b90d11004600e830d057e08e41338333001a0044007834d109e3b246f48fdf1cd6398479e802d015e0a12008c00d0002007418682bf0472002c13380f706660bb41a98261061e0044042845d00c5004605e85ff00222bac53e87b30f6e1e4c3af82b7059209f4152400b805e189c01783070002007400580550006170c1a982ed008a115c986804725e2305c42582ba808b5974082402f8016015400e800d061a08e41338045069a213c0178ec9024901162e18261047201ac022400b80aa0074006800104ce))) (q (ReplayFast.packedGroup 6 0x400a80170b864c84977804500a2001453689f51c820e9420f841700be070c00c88c510150016002800d002a0024005870f08d2083405b90a90aea55f408386cd082e09841984017802a019412380131b16015c00b8daf14da159c0218e4080334d4440540178e1e253a004c0070016003400b800912a2011a004c0170032000c003800b001a0004004801b0056092c224961108b2115c041401b8b86011400281c70041002600b80190006001c005800d06660024015824b0456112401b9611096211640fb88b7004d005e00c8003000e002c0068017062e007400f801b0001007e7ba8031003d007600c80070016003400e802c802f006400381d70006002c006833304ce0094016801f116e005c011402d805200ac0044029849636c422440258666006400386d90006002c006801d037a00942ad9112804b0064005800d000e000c199801d003e22dc133802383ae19b422e8158803f06f447b89ac803b06ac125866d0892170c22b9610803700bca0d401180ca004c33680d1004a51b415784f51e0a3c2401e83b71df5001e003800b00360044387821908d211348be88770e660762008c01b001a00440038001002a2bec00e83172836076c7cd401b800e553c00d82470476004400380010016003449c801d0792506c012401d801a00541338007023a0562008c00700160034008870f0432083423a811d1b16091c9904011800e0004005801100ca08ec123807b2a5624e4009801b003a0f2401282ef0c6100760038267001619b4006801522ba008a00dc007001a00ea008c007001a0474004c43725dd001e00e800d0002001c007816d2836004411d800b00363dd4004928680370044003801d001a002c133823b00ca00540049287003d00263688c6a800f00740068011048e000400a800b00ea000c003800900820f24a0d8ad712521a1417e803900350026006801d00061c04008806500020054005833304ce00d417e8f7d0012008e0068158800f0044006801502c205740248011003a00343808003048e0054005833304ce00d40fb845d000d0076008824700ca002c00180230052003c10c816d0daa375400988f9003a162c9698a2d0df20b0a014c023002208ec006824700ca000400a800b0daa004c0148083005a0f241578f051e120ec432783b71dfa512c77d88db08ae13bc9478f071776463c2e2402980160044032800d048e004c011823b000600041998033005237548de8c6b11b612c43758113086e10aa019c4370acd008e0068011013600440ae8161047601d4006824700ca000400a800b007e008c019826c8047000c005833304c2008a01fc15d2bfa05046c54023804600a47c283b702fd00a65dd858b25a61c1416140239f023cf47aa8bbb0b164b4c138833e80230034005849b00460034002800b0002074400680230056005400840238046002c00680290b86112422c86e88053003400a800b049600a40078219046200fc8ea8a3080530034001800b04960004011917d0222012c020941b15ae24844948b1f031600a40fb404b801a1c04001800b004600541998267006a07dc22e81ac808f10dc7be40459bb6060c7bb40418e023e647ba8f950c9e00d201fc0bd250e3e1c7c486991f0500de12587d9089100d60de82c3140500660068019086e01f200cc1d7001a0062012c02d1ee9008e005816e8037000c005800d1dee39740cf8164802f00ac0ac40139f0a28640bf400b81120914005400d8026091c00640138036008c009800d14de001400b80ed047a039c0128263034e2012012c00100360034009857914de00ac0118005002e343c53680ed01ce15dc2b8826f030e097a00dc013004600348be816f000a03b40738577047a006c1938b1f0c11006e00980ed001a00ac00d4023801a099c0158a6f0359006e0e5845e802f0034002800d0056119a009c245001b00d4009801b14de002c0068017000201fc11d8023004a01e408686c5035900d60098a6f00160f9c01140258cda116c05b83170752045c61a80e5229e0cb41e38ac11f1a3e547998f610d4a3e4a011c01714de002c009823b00fe01e433680b7001a034401180250cda17a4af683c30a6e234439e829680470004537800b002e047c0068013047600b41578f0b00f202dc18b802315823bec01c8102805b3e5477c8f990e7e00dc79940258bd2577433b80eb03da07940fa832f193d008e00b8a6f0016004c11d80792bda19b405b800d062e0f0c0d988d10072402c2e84017802629bc006800b0496008c00b866d14de11740e0811507ae473c137915100ce56b46d84017802629bc00580230cda092c006831700361dd45b4845d07ae155c6d885d10c5e01dc12c81dd1582005c7ba4023800229bc006800b0496000c0098317003618f405b88b7004a00b40118a732292098c0e4402d875237747cc873f01fe1ffc1eb87bf1b621e2415f817b0ad1008e1a18341146d006e009801b14de002c336800d0102109c3998db123920cec9c886150155006e537800b1b1d004e0168013004629bc005801b089600340008a6d006a3e446c2914f055e2f042f48d391e0204549c2837700ce06647b9402d8026008c0018a6f0016006c225800d005a028c05a80b3000229b4a4b88c300c216d405f8035007e1b6481b8097011900fe10b842f045900d611980790495) (q (ReplayFast.packedGroup 3 0x3c00a800383b63e1a000c0090006001c005800d000a00ac000801100261124125961108b2115c087896d0eae0ef400b8f848027003400580070012001400080110056019411d9349002629b4171801915ca0a6406a81ae8033002c0038009001e0014000800d002208ec01580650026006c00c8082803714dc0614019800e0034649823b000a4d240058009000200440158065002629b4171803d276e0a5414f8bcf04ce12c41a581f7021e04e445f83b1106a398c0d08efc802300ac007870f08d202dcaf6866d005208ec22e878d19264edc14e91e525fa00440f18664802f230c47b9496800b0024003800b001a) (ReplayFast.packedGroup 1 0xd00020024007800b002a001c002895100050016006800b0012001c00084692502)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37280 : (runProg 6 (evenMask 217) (s37280,get4 s37280 0) p37280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h32 h38 h40 h82 h84 h86 h88 h90 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R Z7365 u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R (R Z4865 u72 72) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1941 38),Z5855,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2980,(R Z6822 u40 40),Z2980,Z2980⟩⟩,⟨⟨(R u84 Z187 84),(R Z4034 u72 72),(R Z7698 u40 40),(R u84 Z187 84)⟩,⟨Z1238,Z5031,Z1238,Z1238⟩,⟨(R Z2238 u108 108),Z6100,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),Z6962,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4366 u87 87),Z7806,(R Z482 u42 42)⟩,⟨(R u32 Z1413 32),Z5186,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2524 49),Z6288,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z7046 u18 18) u40 40) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z643,Z4696,Z643,Z643⟩,⟨Z1765,(R Z5546 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z6658 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,Z7580,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4906 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2013,Z5958,Z2013,Z2013⟩,⟨(R u63 Z3030 63),Z6845,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z244,Z4081,(R Z7719 u110 110),Z244⟩,⟨Z1287,Z5053,Z1287,Z1287⟩,⟨(R Z2268 u42 42),Z6147,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3198,(R Z6988 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R Z4420 u90 90),(R Z7832 u40 40),(R u15 Z519 15)⟩,⟨Z1480,(R (R Z5430 u87 87) u90 90),Z1480,Z1480⟩,⟨Z2541,Z6483,Z2541,Z2541⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩,⟨⟨Z689,Z4730,Z689,Z689⟩,⟨Z1813,(R Z5580 u90 90),Z1813,Z1813⟩,⟨Z2764,(R Z6690 u110 110),Z2764,Z2764⟩,⟨Z3589,(R (R Z7249 u18 18) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7650,(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),(R Z4958 u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2105 u42 42),(R Z6011 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3079,(R Z6876 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z309 15),(R Z4134 u90 90),(R Z7741 u40 40),(R u15 Z309 15)⟩,⟨Z1343,(R Z5103 u90 90),Z1343,Z1343⟩,⟨Z2358,(R (R Z6186 u18 18) u82 82),Z2358,Z2358⟩,⟨(R Z3228 u110 110),Z7007,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z573,(R Z4502 u120 120),Z573,Z573⟩,⟨(R u32 Z1512 32),(R Z5472 u87 87),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2598 49),Z6572,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R (R Z7185 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z718,(R Z4763 u72 72),Z718,Z718⟩,⟨Z1847,Z5670,Z1847,Z1847⟩,⟨(R (R Z2855 u87 87) u120 120),Z6721,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3637,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R Z7674 u110 110),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4981,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6071,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3108,(R (R Z6907 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z429,(R (R Z4314 u87 87) u90 90),(R Z7772 u110 110),Z429⟩,⟨Z1382,Z5149,Z1382,Z1382⟩,⟨Z2477,(R (R (R Z6215 u18 18) u82 82) u108 108),Z2477,Z2477⟩,⟨(R u127 Z3251 127),(R Z7028 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z602,Z4587,Z602,Z602⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R Z5507 u87 87) u120 120),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨Z2664,(R Z6615 u110 110),Z2664,Z2664⟩,⟨Z3458,(R (R Z7216 u18 18) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4813 u72 72) u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1897,Z5778,Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3699,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7381 u40 40),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R Z4890 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5860 u120 120),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2991 u42 42),Z6829,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4048 u72 72),Z7703,(R u1 Z201 1)⟩,⟨Z1248,Z5035,Z1248,Z1248⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨(R u127 Z3163 127),Z6973,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z486,(R Z4382 u90 90),(R Z7814 u110 110),Z486⟩,⟨Z1430,(R Z5190 u120 120),Z1430,Z1430⟩,⟨(R u113 Z2528 113),Z6407,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7050 u18 18) u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,(R Z5550 u90 90),Z1789,Z1789⟩,⟨(R u113 Z2731 113),Z6667,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3555,(R (R Z7237 u18 18) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7635,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4911,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2027,Z5982,Z2027,Z2027⟩,⟨(R u127 Z3045 127),(R Z6852 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4097,(R Z7726 u108 108),(R u38 Z256 38)⟩,⟨Z1294,(R (R Z5088 u87 87) u90 90),Z1294,Z1294⟩,⟨Z2318,(R Z6155 u110 110),Z2318,Z2318⟩,⟨Z3203,Z6993,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z539 79),Z4450,(R (R Z7844 u108 108) u110 110),(R u79 Z539 79)⟩,⟨Z1494,(R Z5442 u87 87),Z1494,Z1494⟩,⟨(R u49 Z2546 49),(R Z6518 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3331,(R (R Z7163 u108 108) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z693,(R Z4738 u72 72),Z693,Z693⟩,⟨Z1818,(R (R Z5584 u90 90) u120 120),Z1818,Z1818⟩,⟨(R u86 Z2788 86),(R Z6696 u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3596,(R (R Z7254 u18 18) u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z7657,(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),(R Z4964 u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u106 Z2112 106),Z6018,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3086,(R (R Z6884 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4152,Z7746,(R (R Z349 u72 72) u87 87)⟩,⟨Z1355,(R Z5110 u90 90),Z1355,Z1355⟩,⟨(R u38 Z2368 38),(R (R Z6195 u18 18) u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),(R Z7012 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z580,Z4512,Z580,Z580⟩,⟨(R Z1525 u22 22),(R Z5495 u87 87),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2622 113),(R Z6587 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R (R Z7190 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z722 u110 110),(R Z4767 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1854,Z5701,Z1854,Z1854⟩,⟨(R Z2881 u24 24),(R Z6726 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3645,(R (R (R Z7272 u18 18) u40 40) u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z152,(R Z3963 u120 120),(R Z7680 u108 108),Z152⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4987,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3119,(R (R Z6911 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z441 65),(R Z4345 u87 87),(R Z7779 u40 40),(R u65 Z441 65)⟩,⟨Z1392,(R Z5154 u120 120),Z1392,Z1392⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6222 u18 18) u82 82),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u127 Z3256 127),(R Z7032 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z612,Z4636,Z612,Z612⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5517 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u20 20),Z6623,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3467,(R (R (R Z7220 u18 18) u40 40) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4820 u72 72) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1917,Z5782,Z1917,Z1917⟩,⟨(R u113 Z2947 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3706,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7437 u40 40),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R (R Z4895 u72 72) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z5865,Z1977,Z1977⟩,⟨Z3002,(R Z6834 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z225 65),(R Z4066 u90 90),Z7709,(R u65 Z225 65)⟩,⟨Z1273,Z5045,Z1273,Z1273⟩,⟨Z2252,Z6131,Z2252,Z2252⟩,⟨Z3175,(R Z6977 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z498 106),(R Z4406 u90 90),(R (R (R Z7823 u40 40) u108 108) u110 110),(R u106 Z498 106)⟩,⟨Z1452,(R (R Z5419 u87 87) u90 90),Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6444,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7107,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z659 79),Z4714,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,(R Z5565 u90 90),Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R (R Z6675 u108 108) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3564,(R (R (R Z7241 u18 18) u40 40) u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,Z7641,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z4917,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z5995,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3056 127),(R Z6859 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4106,Z7730,(R Z268 u22 22)⟩,⟨Z1301,(R Z5094 u87 87),Z1301,Z1301⟩,⟨(R Z2344 u110 110),Z6163,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3214,(R Z6997 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R Z7848 u108 108),(R u79 Z550 79)⟩,⟨Z1499,(R Z5450 u87 87),Z1499,Z1499⟩,⟨(R u113 Z2570 113),Z6540,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R (R Z7176 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z697,(R Z4746 u72 72),Z697,Z697⟩,⟨Z1826,Z5615,Z1826,Z1826⟩,⟨(R u63 Z2808 63),Z6706,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3615,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R Z7663 u110 110),(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),(R Z4969 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2119 106),Z6030,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3093,(R Z6894 u40 40),Z3093,Z3093⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4172,(R Z7752 u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1362 u31 31),(R Z5114 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6202 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7018 u40 40) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z586,Z4576,Z586,Z586⟩,⟨(R u86 Z1546 86),(R Z5499 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2633 113),Z6596,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R (R Z7194 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4803 u72 72) u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1863,Z5707,Z1863,Z1863⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6731 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3665,(R (R (R Z7276 u18 18) u40 40) u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3994 u72 72) u90 90),Z7685,(R Z164 u20 20)⟩,⟨Z1141,Z5000,Z1141,Z1141⟩,⟨Z2211,(R Z6086 u110 110),Z2211,Z2211⟩,⟨(R Z3123 u108 108),(R (R Z6915 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4353 u87 87),(R Z7789 u108 108),(R u65 Z450 65)⟩,⟨Z1397,Z5170,Z1397,Z1397⟩,⟨(R u49 Z2509 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4676,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5522 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2683 84),(R (R Z6638 u40 40) u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3505,(R (R Z7225 u18 18) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4824 u72 72) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),(R Z5786 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2956 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3725,Z7321,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7573 u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z791 79),(R Z4900 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2006,Z5871,Z2006,Z2006⟩,⟨(R Z3013 u90 90),Z6840,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z233 65),Z4071,(R (R Z7714 u40 40) u110 110),(R u65 Z233 65)⟩,⟨(R Z1282 u90 90),Z5049,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2262,Z6140,Z2262,Z2262⟩,⟨Z3194,Z6981,Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4414 u90 90),(R (R Z7827 u40 40) u110 110),Z512⟩,⟨Z1465,(R (R Z5426 u87 87) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R Z6466 u40 40),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z7121 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z676,(R Z4722 u120 120),Z676,Z676⟩,⟨Z1808,(R Z5576 u90 90),Z1808,Z1808⟩,⟨Z2750,(R Z6682 u108 108),Z2750,Z2750⟩,⟨Z3575,(R (R Z7245 u18 18) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R Z7645 u40 40),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4952 u87 87) u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,(R Z6003 u40 40),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6870 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,Z4116,(R Z7736 u108 108),Z300⟩,⟨(R Z1310 u18 18),(R (R Z5099 u87 87) u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2351,(R (R Z6174 u18 18) u82 82),Z2351,Z2351⟩,⟨(R Z3224 u110 110),Z7003,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),Z4492,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1504 32),(R Z5468 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2593 u82 82),(R Z6556 u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,(R (R (R Z7181 u18 18) u40 40) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z708,(R Z4750 u72 72),Z708,Z708⟩,⟨Z1833,Z5641,Z1833,Z1833⟩,⟨(R u63 Z2820 63),(R (R Z6714 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3619,(R (R Z7264 u18 18) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R (R Z7669 u40 40) u110 110),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R Z4975 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2171 106),(R (R Z6035 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3097,(R (R Z6901 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z415 1),Z4182,(R Z7761 u108 108),(R u1 Z415 1)⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6208 u18 18) u40 40) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7022 u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z590,Z4581,Z590,Z590⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z5503 u87 87) u120 120),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨Z2645,Z6608,Z2645,Z2645⟩,⟨Z3451,(R (R Z7199 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4809 u72 72) u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1869 u108 108),Z5774,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2920 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3675,(R (R Z7280 u18 18) u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4018 u72 72),(R Z7693 u110 110),(R u84 Z177 84)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5017,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z6925 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z462,(R (R Z4358 u87 87) u120 120),(R (R Z7798 u40 40) u108 108),Z462⟩,⟨Z1404,Z5181,Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6255,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4686,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1753 106),(R Z5530 u90 90),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2693 84),(R Z6647 u40 40),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3521,(R (R Z7229 u18 18) u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z753 79),(R Z4844 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1931 38),Z5824,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2966,Z6806,Z2966,Z2966⟩,⟨Z3735,Z7345,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7366 u110 110),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z4866 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1942 38),(R Z5857 u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2986 u42 42),(R Z6824 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4038 u72 72) u120 120),(R Z7700 u108 108),(R Z189 u72 72)⟩,⟨Z1239,Z5032,Z1239,Z1239⟩,⟨(R Z2240 u108 108),(R (R Z6102 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6966 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4367 u87 87),(R (R Z7808 u108 108) u110 110),(R Z483 u42 42)⟩,⟨(R Z1418 u20 20),(R Z5187 u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2525 113),Z6311,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7047 u18 18) u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4698 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,(R Z5547 u90 90),Z1786,Z1786⟩,⟨(R u49 Z2713 49),(R Z6659 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3540,(R (R (R Z7234 u18 18) u82 82) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7584 u110 110),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4907 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z5959,Z2015,Z2015⟩,⟨(R u63 Z3031 63),Z6846,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z247,Z4082,(R (R Z7723 u108 108) u110 110),Z247⟩,⟨Z1289,(R Z5054 u120 120),Z1289,Z1289⟩,⟨Z2300,(R Z6150 u108 108),Z2300,Z2300⟩,⟨Z3199,Z6989,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z524 15),Z4422,(R Z7837 u110 110),(R u15 Z524 15)⟩,⟨Z1490,(R Z5439 u87 87),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6487,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R (R Z7153 u40 40) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z690,(R Z4733 u72 72),Z690,Z690⟩,⟨Z1814,(R (R Z5581 u90 90) u120 120),Z1814,Z1814⟩,⟨(R u38 Z2765 38),(R Z6691 u110 110),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3591,(R (R (R Z7250 u18 18) u40 40) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R Z7653 u40 40),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4960 u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2107 u42 42),(R Z6014 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3080,(R Z6878 u110 110),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z320 15),Z4138,Z7742,(R u15 Z320 15)⟩,⟨Z1349,(R Z5105 u90 90),Z1349,Z1349⟩,⟨(R u38 Z2362 38),(R (R Z6190 u18 18) u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3229 u110 110),(R Z7009 u40 40),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z574,Z4506,Z574,Z574⟩,⟨(R u32 Z1513 32),(R Z5484 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2609 49),(R Z6575 u40 40),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R (R Z7186 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z719 u110 110),(R Z4764 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1848,Z5671,Z1848,Z1848⟩,⟨Z2860,Z6722,Z2860,Z2860⟩,⟨Z3641,(R (R Z7269 u18 18) u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R Z3915 u87 87),Z7676,Z139⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4983,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6075 u40 40),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3110,(R (R Z6908 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z434 65),(R Z4318 u87 87),Z7774,(R u65 Z434 65)⟩,⟨Z1388,Z5151,Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R (R (R Z6218 u18 18) u82 82) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R Z7029 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z603,Z4588,Z603,Z603⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5508 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2668,(R Z6616 u110 110),Z2668,Z2668⟩,⟨Z3460,(R (R Z7217 u18 18) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4814 u72 72) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z5779,Z1911,Z1911⟩,⟨(R u113 Z2940 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3701,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7389 u108 108),(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4892 u72 72),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5862,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2992,Z6830,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z211 1),(R Z4061 u87 87),(R Z7705 u40 40),(R u1 Z211 1)⟩,⟨Z1259,Z5042,Z1259,Z1259⟩,⟨Z2249,Z6119,Z2249,Z2249⟩,⟨(R u127 Z3164 127),Z6974,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4398 u90 90),Z7815,(R u106 Z489 106)⟩,⟨(R u84 Z1440 84),(R Z5191 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2529 113),Z6411,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4708,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1791,(R Z5562 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6668,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3557,(R (R Z7238 u18 18) u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z7638 u108 108),Z35⟩,⟨Z917,Z4913,Z917,Z917⟩,⟨Z2028,Z5983,Z2028,Z2028⟩,⟨(R u127 Z3049 127),Z6853,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z258,Z4098,(R Z7727 u110 110),Z258⟩,⟨Z1295,(R Z5089 u87 87),Z1295,Z1295⟩,⟨Z2319,(R Z6156 u110 110),Z2319,Z2319⟩,⟨Z3208,(R Z6994 u40 40),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z543 79),Z4456,(R (R Z7845 u108 108) u110 110),(R u79 Z543 79)⟩,⟨Z1495,(R Z5444 u87 87),Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z6531,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3339,(R Z7165 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z694,(R Z4739 u72 72),Z694,Z694⟩,⟨Z1820,(R (R Z5585 u90 90) u120 120),Z1820,Z1820⟩,⟨(R u86 Z2797 86),(R Z6700 u110 110),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3602,(R (R Z7255 u18 18) u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z7658,(R u1 Z91 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4965 u87 87),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2113 106),Z6019,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3087,Z6885,Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),Z4158,(R (R Z7749 u40 40) u108 108),(R Z374 u24 24)⟩,⟨Z1356,(R Z5111 u90 90),Z1356,Z1356⟩,⟨(R Z2371 u42 42),(R (R Z6196 u18 18) u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3235 63),Z7014,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z581,Z4568,Z581,Z581⟩,⟨(R u86 Z1534 86),(R (R Z5496 u87 87) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2623 113),(R Z6588 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,(R (R Z7191 u18 18) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R Z723 u110 110),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1856,(R Z5702 u120 120),Z1856,Z1856⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6727 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3647,(R (R (R (R Z7273 u18 18) u40 40) u82 82) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z154,(R Z3974 u72 72),(R Z7682 u110 110),Z154⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4988 u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2191,(R Z6082 u108 108),Z2191,Z2191⟩,⟨(R Z3120 u108 108),(R (R (R Z6912 u18 18) u82 82) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4346 u87 87),(R Z7783 u110 110),(R u65 Z446 65)⟩,⟨Z1393,Z5155,Z1393,Z1393⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6223 u18 18) u82 82),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u127 Z3257 127),(R Z7033 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4638 u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5518 u90 90) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u20 20),Z6628,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3498,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4821 u72 72) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1918 u102 102),(R Z5783 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2952 113),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3716,(R (R Z7290 u18 18) u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,Z7443,(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4896 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2001 u40 40),Z5868,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3003 106),(R Z6835 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4068 u90 90),Z7710,(R u65 Z226 65)⟩,⟨Z1274,Z5046,Z1274,Z1274⟩,⟨Z2259,Z6134,Z2259,Z2259⟩,⟨Z3177,(R Z6978 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z500 106),(R Z4408 u90 90),(R (R Z7824 u40 40) u108 108),(R u106 Z500 106)⟩,⟨Z1455,(R (R Z5421 u87 87) u90 90),Z1455,Z1455⟩,⟨(R u113 Z2533 113),Z6446,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z7111 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),Z4716,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,(R Z5573 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2743 113),(R (R Z6676 u108 108) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,(R (R Z7242 u18 18) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,Z7642,(R u1 Z40 1)⟩,⟨(R u84 Z951 84),(R Z4918 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z5999,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3057 127),Z6861,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4108,Z7731,(R u86 Z281 86)⟩,⟨Z1304,(R Z5096 u87 87),Z1304,Z1304⟩,⟨(R Z2345 u110 110),Z6164,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3216,Z6998,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z551 79),Z4466,(R Z7849 u110 110),(R u79 Z551 79)⟩,⟨Z1500,(R (R Z5451 u87 87) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2572 113),(R Z6543 u40 40),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3355,(R (R Z7177 u18 18) u82 82),Z3355,Z3355⟩⟩,⟨⟨Z702,(R Z4747 u72 72),Z702,Z702⟩,⟨Z1827,Z5616,Z1827,Z1827⟩,⟨(R u63 Z2811 63),Z6710,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3616,(R (R (R Z7261 u18 18) u82 82) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,Z7665,(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R Z4971 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2128,Z6031,Z2128,Z2128⟩,⟨Z3094,Z6895,Z3094,Z3094⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4174,Z7757,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1364 u31 31),Z5125,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6203 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7019 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z587,(R Z4577 u120 120),Z587,Z587⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5500 u87 87) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2634 113),(R Z6602 u40 40),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R (R (R Z7195 u18 18) u40 40) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4805 u72 72) u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1865 u108 108),Z5764,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2912,Z6737,Z2912,Z2912⟩,⟨Z3668,(R (R (R Z7277 u18 18) u40 40) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3998 u72 72),Z7688,(R Z165 u20 20)⟩,⟨Z1142,Z5001,Z1142,Z1142⟩,⟨Z2212,(R Z6087 u110 110),Z2212,Z2212⟩,⟨Z3124,(R (R Z6916 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4354 u87 87),(R Z7791 u110 110),(R u65 Z452 65)⟩,⟨Z1398,Z5178,Z1398,Z1398⟩,⟨(R u49 Z2510 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4678,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1712,(R Z5526 u90 90),Z1712,Z1712⟩,⟨Z2687,(R (R Z6639 u40 40) u110 110),Z2687,Z2687⟩,⟨Z3506,(R (R Z7226 u18 18) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4825 u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R Z5787 u120 120),Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z6774 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3726,Z7332,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R Z7574 u110 110),(R u65 Z24 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4901 u72 72) u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2007,(R Z5872 u120 120),Z2007,Z2007⟩,⟨Z3018,(R Z6841 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),Z4072,(R Z7715 u40 40),(R u65 Z237 65)⟩,⟨(R Z1283 u90 90),Z5050,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2263 u42 42),(R Z6142 u40 40),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3195,Z6982,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z513 15),(R Z4415 u90 90),(R (R Z7828 u40 40) u110 110),(R u15 Z513 15)⟩,⟨Z1467,(R (R Z5427 u87 87) u90 90),Z1467,Z1467⟩,⟨(R u113 Z2537 113),Z6470,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R Z7123 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z677,(R Z4724 u120 120),Z677,Z677⟩,⟨Z1809,(R Z5577 u90 90),Z1809,Z1809⟩,⟨Z2753,(R Z6683 u108 108),Z2753,Z2753⟩,⟨Z3578,(R (R Z7246 u18 18) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R Z7647 u108 108),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4953 u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2096,Z6006,Z2096,Z2096⟩,⟨Z3068,Z6872,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z302 15),Z4118,(R Z7737 u110 110),(R u15 Z302 15)⟩,⟨Z1311,(R Z5100 u87 87),Z1311,Z1311⟩,⟨Z2352,(R (R Z6176 u18 18) u82 82),Z2352,Z2352⟩,⟨Z3225,(R Z7004 u108 108),Z3225,Z3225⟩⟩,⟨⟨Z562,Z4494,Z562,Z562⟩,⟨Z1506,(R Z5469 u87 87),Z1506,Z1506⟩,⟨(R u49 Z2595 49),Z6559,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R (R Z7182 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z709,(R (R Z4753 u72 72) u87 87),Z709,Z709⟩,⟨Z1834,Z5648,Z1834,Z1834⟩,⟨(R u63 Z2826 63),Z6715,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3620,(R (R (R Z7265 u18 18) u40 40) u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7670 u40 40),(R u65 Z127 65)⟩,⟨(R u86 Z1059 86),(R (R Z4976 u90 90) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2172 106),Z6064,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3099,(R (R Z6904 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z423 1),Z4184,(R Z7763 u110 110),(R u1 Z423 1)⟩,⟨Z1371,(R Z5135 u120 120),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6210 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7023 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z591,Z4582,Z591,Z591⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z5504 u87 87),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨Z2647,(R Z6610 u108 108),Z2647,Z2647⟩,⟨Z3452,(R (R Z7200 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1870 u108 108),Z5775,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2921 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3680,(R (R Z7281 u18 18) u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4026 u72 72),Z7694,(R u84 Z181 84)⟩,⟨(R Z1155 u31 31),(R Z5018 u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2235,Z6095,Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z6926,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z465,(R Z4362 u87 87),(R (R Z7799 u40 40) u110 110),Z465⟩,⟨(R u32 Z1406 32),Z5183,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2517 49),(R Z6275 u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3267 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4688,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1754,(R Z5531 u90 90),Z1754,Z1754⟩,⟨(R Z2694 u120 120),(R Z6648 u40 40),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3522,(R (R Z7230 u18 18) u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),(R Z4862 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1932 38),Z5826,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2969,Z6818,Z2969,Z2969⟩,⟨Z3739,(R Z7346 u40 40),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7368,(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4867 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1943 38),Z5858,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2988 u42 42),(R Z6825 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z194,(R Z4042 u72 72),(R Z7701 u110 110),Z194⟩,⟨Z1245,(R Z5033 u120 120),Z1245,Z1245⟩,⟨Z2241,(R (R Z6103 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6971,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4370 u90 90),(R Z7810 u108 108),(R Z484 u42 42)⟩,⟨(R u84 Z1428 84),Z5188,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2526 113),Z6344,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4702,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,(R (R Z5548 u90 90) u120 120),Z1787,Z1787⟩,⟨(R u49 Z2719 49),(R Z6660 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R (R Z7235 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R (R Z7614 u40 40) u110 110),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4908,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2024,(R (R Z5962 u18 18) u82 82),Z2024,Z2024⟩,⟨(R u63 Z3035 63),(R Z6849 u40 40),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z249,Z4083,(R Z7724 u108 108),Z249⟩,⟨Z1291,(R Z5055 u120 120),Z1291,Z1291⟩,⟨Z2314,(R Z6151 u108 108),Z2314,Z2314⟩,⟨Z3200,Z6990,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z530 15),Z4446,(R Z7838 u110 110),(R u15 Z530 15)⟩,⟨Z1491,(R (R Z5440 u87 87) u120 120),Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z6490,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R (R Z7154 u40 40) u110 110),Z3327,Z3327⟩⟩,⟨⟨Z691,(R (R Z4736 u72 72) u87 87),Z691,Z691⟩,⟨Z1815,(R Z5582 u90 90),Z1815,Z1815⟩,⟨(R u38 Z2767 38),(R Z6692 u110 110),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3593,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3864,(R Z7655 u108 108),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4962 u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2108 u42 42),(R Z6015 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3082,(R Z6879 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),Z4142,(R Z7743 u108 108),(R u79 Z341 79)⟩,⟨Z1350,(R Z5107 u90 90),Z1350,Z1350⟩,⟨(R u38 Z2363 38),(R (R Z6191 u18 18) u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3232 63),Z7010,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z576,Z4508,Z576,Z576⟩,⟨(R u32 Z1516 32),(R Z5486 u87 87),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R (R Z7187 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4765 u72 72) u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1850,Z5694,Z1850,Z1850⟩,⟨Z2870,Z6723,Z2870,Z2870⟩,⟨Z3642,(R (R Z7270 u18 18) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3923,(R (R Z7678 u108 108) u110 110),Z141⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4985,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6076 u40 40),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3115,(R (R Z6909 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z437 65),(R Z4322 u87 87),(R (R Z7777 u40 40) u108 108),(R u65 Z437 65)⟩,⟨Z1389,Z5152,Z1389,Z1389⟩,⟨(R Z2479 u40 40),(R (R (R Z6219 u18 18) u82 82) u110 110),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),(R Z7030 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z605,Z4628,Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5511 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),Z6619,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3464,(R (R Z7218 u18 18) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4816 u72 72) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R Z5780 u120 120),Z1912,Z1912⟩,⟨(R u113 Z2943 113),(R (R (R Z6757 u18 18) u40 40) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3703,(R (R (R Z7287 u18 18) u82 82) u110 110),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,Z7411,(R u1 Z15 1)⟩,⟨(R u15 Z765 15),(R Z4893 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z5863 u120 120),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u106 Z2994 106),Z6831,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4062 u87 87),Z7706,(R u1 Z213 1)⟩,⟨Z1260,Z5043,Z1260,Z1260⟩,⟨Z2250,Z6122,Z2250,Z2250⟩,⟨(R u127 Z3165 127),(R Z6975 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4400 u90 90),Z7817,(R u106 Z492 106)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5192,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6431 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4710 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1796,(R (R Z5563 u90 90) u120 120),Z1796,Z1796⟩,⟨(R u113 Z2733 113),Z6670,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R (R Z7239 u18 18) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R Z7639 u110 110),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z4915,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,Z5991,Z2029,Z2029⟩,⟨(R u127 Z3050 127),Z6854,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u38 Z260 38),Z4100,(R Z7728 u110 110),(R u38 Z260 38)⟩,⟨Z1298,(R Z5090 u87 87),Z1298,Z1298⟩,⟨(R Z2342 u110 110),Z6158,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3210,Z6995,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z544 79),(R Z4458 u120 120),(R Z7846 u108 108),(R u79 Z544 79)⟩,⟨Z1496,(R Z5446 u87 87),Z1496,Z1496⟩,⟨(R u113 Z2568 113),Z6535,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3341,(R Z7168 u110 110),Z3341,Z3341⟩⟩,⟨⟨Z695,(R Z4741 u72 72),Z695,Z695⟩,⟨Z1821,(R Z5586 u90 90),Z1821,Z1821⟩,⟨(R (R Z2800 u102 102) u120 120),Z6703,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3613,(R (R Z7256 u18 18) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7660 u40 40),(R u1 Z92 1)⟩,⟨Z1023,(R Z4966 u90 90),Z1023,Z1023⟩,⟨(R u106 Z2115 106),Z6023,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3090,Z6889,Z3090,Z3090⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4168,(R (R Z7750 u40 40) u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1357,(R (R Z5112 u90 90) u120 120),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6198 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z7015,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z583,Z4571,Z583,Z583⟩,⟨(R u86 Z1535 86),(R Z5497 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2624 113),Z6591,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R (R Z7192 u18 18) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4800 u72 72) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1857,Z5704,Z1857,Z1857⟩,⟨(R (R Z2883 u24 24) u40 40),Z6728,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3649,(R (R (R (R Z7274 u18 18) u40 40) u82 82) u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,(R Z3978 u72 72),(R Z7683 u110 110),Z159⟩,⟨(R u86 Z1122 86),Z4989,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2192,(R Z6083 u108 108),Z2192,Z2192⟩,⟨(R Z3121 u108 108),(R (R (R Z6913 u18 18) u82 82) u110 110),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4347 u87 87),(R (R Z7787 u108 108) u110 110),(R u65 Z447 65)⟩,⟨Z1394,Z5156,Z1394,Z1394⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6224 u18 18) u82 82),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3258 127),Z7034,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4644,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5519 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,(R Z6631 u40 40),Z2681,Z2681⟩,⟨Z3500,(R (R (R Z7223 u18 18) u82 82) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4822 u72 72) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),Z5784,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2953 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3719,(R (R Z7291 u18 18) u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R (R Z7470 u40 40) u110 110),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),(R Z4897 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),(R Z5869 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3005 106),Z6836,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4069,(R Z7712 u40 40),(R u65 Z227 65)⟩,⟨Z1277,Z5047,Z1277,Z1277⟩,⟨Z2260,Z6135,Z2260,Z2260⟩,⟨Z3182,Z6979,Z3182,Z3182⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4410 u90 90) u120 120),(R (R Z7825 u40 40) u108 108),(R u106 Z503 106)⟩,⟨Z1456,(R (R Z5423 u87 87) u90 90),Z1456,Z1456⟩,⟨(R u113 Z2534 113),Z6451,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7114 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z669,Z4718,Z669,Z669⟩,⟨Z1800,(R (R Z5574 u90 90) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2744 113),(R Z6678 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,Z7643,(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z4919,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6000,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3061 127),(R (R Z6864 u40 40) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4110 u120 120),Z7733,(R u86 Z290 86)⟩,⟨Z1307,(R Z5097 u87 87),Z1307,Z1307⟩,⟨Z2347,Z6166,Z2347,Z2347⟩,⟨Z3218,Z6999,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z555 79),Z4468,(R Z7850 u110 110),(R u79 Z555 79)⟩,⟨(R u32 Z1501 32),(R Z5452 u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2573 113),Z6547,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,(R (R Z7178 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨Z703,(R (R Z4748 u72 72) u120 120),Z703,Z703⟩,⟨Z1828,Z5630,Z1828,Z1828⟩,⟨(R u63 Z2814 63),Z6712,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,(R (R Z7262 u18 18) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R Z7667 u40 40),(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),(R Z4973 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,Z6032,Z2135,Z2135⟩,⟨Z3095,(R Z6896 u108 108),Z3095,Z3095⟩⟩,⟨⟨Z406,Z4176,(R (R Z7759 u108 108) u110 110),Z406⟩,⟨(R Z1366 u31 31),Z5126,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6206 u18 18) u40 40) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7020 u40 40),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z588,(R Z4578 u120 120),Z588,Z588⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5501 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6604 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4807 u72 72) u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1866 u108 108),Z5766,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2914 49),(R Z6741 u40 40),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3671,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4002 u72 72),(R Z7690 u40 40),(R u84 Z175 84)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5015,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2214,Z6090,Z2214,Z2214⟩,⟨(R u63 Z3125 63),Z6921,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,(R Z4355 u87 87),(R Z7792 u110 110),Z455⟩,⟨(R u32 Z1400 32),Z5179,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2511 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R (R Z7040 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R Z1736 u42 42),(R Z5528 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2688 84),(R Z6642 u40 40),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3517,(R (R Z7227 u18 18) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),(R Z4833 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),Z5788,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2961,(R Z6775 u110 110),Z2961,Z2961⟩,⟨Z3729,(R Z7336 u40 40),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,Z7576,(R u65 Z25 65)⟩,⟨Z811,(R (R Z4902 u72 72) u120 120),Z811,Z811⟩,⟨Z2009,Z5955,Z2009,Z2009⟩,⟨(R u63 Z3024 63),(R Z6843 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4075,(R Z7716 u40 40),(R u65 Z238 65)⟩,⟨(R Z1285 u90 90),(R Z5051 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2264 u42 42),(R Z6143 u40 40),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3196,(R Z6985 u40 40),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z517 15),(R Z4416 u90 90),(R (R Z7829 u40 40) u110 110),(R u15 Z517 15)⟩,⟨(R Z1470 u31 31),(R (R (R Z5428 u87 87) u90 90) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2538 113),(R Z6474 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R Z7141 u110 110),Z3322,Z3322⟩⟩,⟨⟨Z682,(R Z4726 u120 120),Z682,Z682⟩,⟨Z1810,(R (R Z5578 u90 90) u120 120),Z1810,Z1810⟩,⟨Z2755,(R Z6684 u108 108),Z2755,Z2755⟩,⟨Z3579,(R (R Z7247 u18 18) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7648 u110 110),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4954 u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2102,Z6007,Z2102,Z2102⟩,⟨Z3071,(R (R Z6874 u108 108) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z305 15),Z4120,Z7738,(R u15 Z305 15)⟩,⟨(R Z1314 u18 18),(R Z5101 u87 87),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u38 Z2356 38),(R (R Z6182 u18 18) u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3226 u110 110),(R Z7005 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z565,Z4498,Z565,Z565⟩,⟨Z1507,(R (R Z5470 u87 87) u120 120),Z1507,Z1507⟩,⟨(R u49 Z2596 49),Z6563,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z711,(R (R Z4754 u72 72) u90 90),Z711,Z711⟩,⟨Z1838,(R Z5650 u120 120),Z1838,Z1838⟩,⟨(R u127 Z2846 127),Z6719,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3632,(R (R Z7266 u18 18) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R Z7671 u40 40),(R u65 Z128 65)⟩,⟨Z1069,(R Z4977 u90 90),Z1069,Z1069⟩,⟨(R u106 Z2182 106),Z6067,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3101,(R (R Z6905 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z424 1),Z4186,(R Z7764 u110 110),(R u1 Z424 1)⟩,⟨Z1376,Z5136,Z1376,Z1376⟩,⟨Z2454,(R (R Z6211 u18 18) u82 82),Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z7025,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z593,Z4584,Z593,Z593⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5505 u87 87),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2652,(R Z6611 u108 108),Z2652,Z2652⟩,⟨Z3455,(R (R Z7201 u18 18) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4811 u72 72) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z5776 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2927 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3686,(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z182,(R Z4030 u72 72),Z7695,Z182⟩,⟨Z1235,Z5019,Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z6096,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6927 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z471,(R Z4364 u87 87),(R Z7801 u40 40),Z471⟩,⟨(R u32 Z1407 32),(R Z5184 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2519 49),(R Z6280 u110 110),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7044 u18 18) u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4690,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u106 Z1758 106),(R Z5543 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2700,(R Z6654 u108 108),Z2700,Z2700⟩,⟨Z3524,(R (R (R Z7231 u18 18) u40 40) u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z757 79),(R Z4863 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1933 38),(R Z5835 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2972,Z6819,Z2972,Z2972⟩,⟨Z3746,Z7352,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R (R Z7379 u40 40) u110 110),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R Z4889 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1944 38),Z5859,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2989 u42 42),Z6827,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4046 u72 72),Z7702,(R u1 Z200 1)⟩,⟨Z1247,Z5034,Z1247,Z1247⟩,⟨Z2247,Z6107,Z2247,Z2247⟩,⟨(R u127 Z3162 127),Z6972,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4374 u90 90),(R Z7813 u110 110),(R Z485 u42 42)⟩,⟨(R u84 Z1429 84),Z5189,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2527 113),Z6346,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4704,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,(R Z5549 u90 90),Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z6662,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,(R (R Z7236 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,Z7633,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4909,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2025,(R (R Z5963 u18 18) u82 82),Z2025,Z2025⟩,⟨(R u63 Z3037 63),(R Z6851 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u38 Z251 38),Z4092,(R Z7725 u108 108),(R u38 Z251 38)⟩,⟨Z1292,Z5056,Z1292,Z1292⟩,⟨Z2316,(R Z6154 u110 110),Z2316,Z2316⟩,⟨Z3201,Z6992,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),Z4448,(R (R Z7843 u108 108) u110 110),(R u15 Z531 15)⟩,⟨Z1492,(R Z5441 u87 87),Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R Z6515 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,(R Z7159 u110 110),Z3328,Z3328⟩⟩,⟨⟨Z692,(R (R Z4737 u72 72) u90 90),Z692,Z692⟩,⟨Z1817,(R Z5583 u90 90),Z1817,Z1817⟩,⟨(R Z2775 u22 22),(R Z6695 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3595,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7656 u110 110),Z88⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4963 u87 87) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2110 106),(R Z6016 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3085,Z6881,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z344 79),Z4150,(R Z7744 u110 110),(R u79 Z344 79)⟩,⟨Z1351,(R Z5109 u90 90),Z1351,Z1351⟩,⟨Z2364,(R (R Z6194 u18 18) u82 82),Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z7011 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,Z4510,Z579,Z579⟩,⟨Z1519,(R Z5487 u87 87),Z1519,Z1519⟩,⟨(R u113 Z2621 113),(R Z6583 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3403,(R (R Z7189 u18 18) u82 82),Z3403,Z3403⟩⟩,⟨⟨(R Z721 u110 110),(R Z4766 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1851,Z5696,Z1851,Z1851⟩,⟨(R Z2880 u40 40),Z6725,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3644,(R (R Z7271 u18 18) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z146,Z3935,(R Z7679 u108 108),Z146⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4986,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6079,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3118 u108 108),(R (R (R Z6910 u18 18) u40 40) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4330 u87 87),(R (R Z7778 u40 40) u110 110),(R u65 Z440 65)⟩,⟨Z1390,Z5153,Z1390,Z1390⟩,⟨Z2500,(R (R (R Z6220 u18 18) u82 82) u110 110),Z2500,Z2500⟩,⟨(R u127 Z3254 127),(R Z7031 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z608,Z4630,Z608,Z608⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5516 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),Z6620,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3465,(R (R Z7219 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4818 u72 72) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,Z5781,Z1913,Z1913⟩,⟨(R u113 Z2946 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3704,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7423,(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4894 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5864,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u106 Z2997 106),(R Z6832 u40 40),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4064 u87 87),(R Z7707 u108 108),(R u65 Z221 65)⟩,⟨Z1261,(R Z5044 u120 120),Z1261,Z1261⟩,⟨Z2251,Z6123,Z2251,Z2251⟩,⟨(R u127 Z3166 127),Z6976,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z496,(R Z4404 u90 90),(R (R Z7819 u40 40) u110 110),Z496⟩,⟨Z1447,(R (R Z5418 u87 87) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6438,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R Z7064 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4712 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1797,(R Z5564 u90 90),Z1797,Z1797⟩,⟨(R u113 Z2738 113),(R (R Z6674 u108 108) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3563,(R (R Z7240 u18 18) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7640,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4916,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2061,Z5994,Z2061,Z2061⟩,⟨(R u127 Z3051 127),(R Z6858 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4104,(R Z7729 u110 110),(R u38 Z262 38)⟩,⟨Z1300,(R Z5092 u87 87),Z1300,Z1300⟩,⟨(R Z2343 u110 110),Z6159,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3212,(R Z6996 u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z545 79),Z4462,(R Z7847 u108 108),(R u79 Z545 79)⟩,⟨Z1497,(R Z5448 u87 87),Z1497,Z1497⟩,⟨(R u113 Z2569 113),Z6539,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R (R Z7173 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z4745 u72 72),Z696,Z696⟩,⟨Z1822,(R Z5614 u120 120),Z1822,Z1822⟩,⟨Z2806,Z6704,Z2806,Z2806⟩,⟨Z3614,(R (R (R Z7258 u18 18) u40 40) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7662 u108 108),(R u1 Z104 1)⟩,⟨Z1038,(R Z4967 u90 90),Z1038,Z1038⟩,⟨(R u106 Z2116 106),Z6026,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3091,Z6892,Z3091,Z3091⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4170,(R Z7751 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1361,(R Z5113 u90 90),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6199 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7017 u40 40) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z585,Z4574,Z585,Z585⟩,⟨Z1536,(R Z5498 u87 87),Z1536,Z1536⟩,⟨(R u113 Z2632 113),Z6595,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R Z7193 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4801 u72 72) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1860,(R Z5706 u120 120),Z1860,Z1860⟩,⟨(R (R Z2884 u24 24) u40 40),Z6729,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3651,(R (R (R Z7275 u18 18) u40 40) u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3990 u72 72) u87 87),(R Z7684 u110 110),Z163⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4998,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2193,(R Z6084 u108 108),Z2193,Z2193⟩,⟨(R Z3122 u108 108),(R (R Z6914 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4350 u87 87),(R Z7788 u108 108),(R u65 Z449 65)⟩,⟨(R u32 Z1395 32),Z5168,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2505 u108 108),(R (R Z6226 u18 18) u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3259 127),Z7035,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4646,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5520 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2682 84),(R (R Z6635 u40 40) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3501,(R (R Z7224 u18 18) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),Z5785,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3722,(R (R Z7292 u18 18) u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,Z7567,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R Z4899 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2004,(R Z5870 u120 120),Z2004,Z2004⟩,⟨(R u106 Z3008 106),Z6839,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4070,(R (R Z7713 u40 40) u108 108),(R u65 Z232 65)⟩,⟨Z1280,(R Z5048 u120 120),Z1280,Z1280⟩,⟨Z2261,Z6139,Z2261,Z2261⟩,⟨Z3188,Z6980,Z3188,Z3188⟩⟩,⟨⟨(R Z506 u90 90),(R Z4413 u90 90),(R (R Z7826 u40 40) u108 108),(R Z506 u90 90)⟩,⟨Z1464,(R (R Z5425 u87 87) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z6458,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,Z7116,Z3319,Z3319⟩⟩,⟨⟨Z671,Z4720,Z671,Z671⟩,⟨Z1801,(R Z5575 u90 90),Z1801,Z1801⟩,⟨(R u113 Z2745 113),(R Z6679 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3574,(R (R (R Z7244 u18 18) u82 82) u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,Z7644,(R u1 Z44 1)⟩,⟨(R Z969 u87 87),Z4920,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6002 u40 40),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3062 127),(R Z6866 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4114,(R Z7734 u40 40),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1309 u18 18),(R Z5098 u87 87),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u38 Z2350 38),(R (R Z6170 u18 18) u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3221,Z7001,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z556 79),Z4482,(R Z7851 u110 110),(R u79 Z556 79)⟩,⟨(R u32 Z1503 32),(R Z5453 u87 87),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2575 113),(R Z6551 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R (R Z7179 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z705,(R Z4749 u72 72),Z705,Z705⟩,⟨Z1832,Z5639,Z1832,Z1832⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,(R (R Z7263 u18 18) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R Z7668 u40 40) u108 108),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R Z4974 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2170 106),(R (R Z6034 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3096,(R Z6897 u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z414 1),(R Z4178 u120 120),(R Z7760 u108 108),(R u1 Z414 1)⟩,⟨Z1369,Z5128,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6207 u18 18) u40 40) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7021 u40 40),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z589,(R Z4579 u120 120),Z589,Z589⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5502 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6606,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3445,(R (R (R Z7198 u18 18) u82 82) u110 110),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4808 u72 72) u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1868 u108 108),Z5767,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2917 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3672,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z176,(R Z4010 u72 72),(R Z7692 u108 108),Z176⟩,⟨(R (R Z1153 u24 24) u31 31),Z5016,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2229,Z6091,Z2229,Z2229⟩,⟨(R u63 Z3126 63),Z6923,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,(R Z4356 u87 87),Z7794,Z459⟩,⟨(R u32 Z1401 32),(R Z5180 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2514 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4682 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 Z1752 106),(R (R Z5529 u90 90) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2689 84),(R Z6643 u40 40),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3519,(R (R Z7228 u18 18) u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z752 79),(R Z4836 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1930 38),Z5823,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2965,Z6777,Z2965,Z2965⟩,⟨Z3733,Z7344,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z7577,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4903 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,Z5956,Z2010,Z2010⟩,⟨(R u63 Z3025 63),(R Z6844 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R Z7717 u40 40),(R u65 Z239 65)⟩,⟨(R Z1286 u90 90),Z5052,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2266 u42 42),Z6146,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3197,(R Z6987 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4418 u90 90),(R Z7831 u40 40),(R u15 Z518 15)⟩,⟨Z1479,(R (R Z5429 u87 87) u90 90),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6482,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7148 u110 110),Z3324,Z3324⟩⟩,⟨⟨Z688,(R Z4728 u120 120),Z688,Z688⟩,⟨Z1812,(R Z5579 u90 90),Z1812,Z1812⟩,⟨(R u38 Z2756 38),(R Z6686 u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3581,(R (R Z7248 u18 18) u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7649,(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R Z4956 u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2104 u42 42),(R Z6010 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3073,(R Z6875 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z308 15),(R Z4130 u87 87),Z7739,(R u15 Z308 15)⟩,⟨Z1341,(R Z5102 u90 90),Z1341,Z1341⟩,⟨(R u38 Z2357 38),(R (R Z6183 u18 18) u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3227 u110 110),Z7006,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z567,Z4500,Z567,Z567⟩,⟨Z1510,(R Z5471 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6564,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3394,Z3394⟩⟩,⟨⟨Z714,(R Z4758 u72 72),Z714,Z714⟩,⟨Z1845,Z5652,Z1845,Z1845⟩,⟨(R u127 Z2849 127),Z6720,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3633,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R Z7672 u40 40),(R u65 Z129 65)⟩,⟨(R Z1075 u87 87),(R Z4978 u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6068,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3106,(R (R Z6906 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z426 1),Z4188,Z7766,(R u1 Z426 1)⟩,⟨Z1381,Z5137,Z1381,Z1381⟩,⟨Z2467,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2467,Z2467⟩,⟨(R u127 Z3250 127),(R (R Z7027 u108 108) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z594,Z4585,Z594,Z594⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R Z5506 u87 87) u120 120),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2658,(R Z6612 u108 108),Z2658,Z2658⟩,⟨Z3456,(R (R Z7215 u18 18) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4812 u72 72) u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1873 38),Z5777,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2930 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3697,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4032 u72 72),Z7697,(R u84 Z183 84)⟩,⟨Z1236,Z5020,Z1236,Z1236⟩,⟨(R Z2237 u108 108),Z6098,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),Z6937,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4365 u87 87),(R Z7804 u110 110),(R Z481 u42 42)⟩,⟨Z1410,Z5185,Z1410,Z1410⟩,⟨(R u49 Z2522 49),Z6287,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1761 u102 102),(R Z5545 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6655 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R (R Z7232 u18 18) u82 82),Z3525,Z3525⟩⟩,⟨⟨Z758,(R Z4864 u72 72),Z758,Z758⟩,⟨(R u38 Z1934 38),Z5853,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2978,Z6820,Z2978,Z2978⟩,⟨Z3756,(R Z7355 u40 40),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37280 ok37280)
