import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s24249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450738220) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513262256791076880) (lf 103360469008444) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 70926889558109) (lf 7969885243834116915238) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 11476787339) (lf 8855193839290336739344) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1135030259721961516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832853149) (lf 7453115184498247565320) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 8707836083671761879100) (lf 3187075) (lf 3187075))) (node (node (lf 1243008891927830546) (lf 7084306412609045069848) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16577388711) (lf 8855401038958056620110) (lf 16577388711) (lf 16577388711)) (node (lf 13282196226605860044900) (lf 8117306059743079727116) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522871)) (node (node (lf 8117288054694580748428) (lf 8264925057125391384604) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 1004418175020449804) (lf 1564859) (lf 1564859)) (node (lf 16443662547) (lf 7453331363877431509012) (lf 16443662547) (lf 16443662547)) (lf 3244397))) (node (node (node (lf 2483101701) (lf 864791194952532022) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 864786790262095916) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089990970954113170) (lf 122608834904134) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104664527037) (lf 8117414162626811232298) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5301739535) (lf 7600842263873569800208) (lf 5301739535) (lf 5301739535)) (node (lf 4362444817) (lf 8265069182209072152622) (lf 4362444817) (lf 4362444817)) (node (lf 53332555800657) (lf 6936714436824497684488) (lf 53332555800657) (lf 53332555800657)) (node (lf 3457291) (lf 1062960569982255178) (lf 3457291) (lf 3457291))) (node (node (lf 14429642899) (lf 1080947480969183256) (lf 14429642899) (lf 14429642899)) (node (lf 2039961) (lf 138553498501216) (lf 2039961) (lf 2039961)) (node (lf 16846250155) (lf 6936777489418304241676) (lf 16846250155) (lf 16846250155)) (lf 3293511)) (node (node (lf 1237135) (lf 8043708243428550230044) (lf 1237135) (lf 1237135)) (node (lf 14430101703) (lf 1004418175557320724) (lf 14430101703) (lf 14430101703)) (node (lf 16980549875) (lf 9002983966861419020308) (lf 16980549875) (lf 16980549875)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 927843783054671916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332287348761) (lf 122610311200848) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105535) (lf 909824986633027634) (lf 2105535) (lf 2105535))) (node (node (lf 5435957261) (lf 8855301925681393827856) (lf 5435957261) (lf 5435957261)) (node (lf 16308953267) (lf 8265006138411358617658) (lf 16308953267) (lf 16308953267)) (node (lf 942183) (lf 846751502105542664) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 8707854113463434182744) (lf 3391773) (lf 3391773))) (node (node (lf 10268876937) (lf 119856968712216) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029098) (lf 122609103093823) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7584210991) (lf 9002857861673805905932) (lf 7584210991) (lf 7584210991)) (lf 3342673)) (node (node (lf 10805813393) (lf 1008898681950535720) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 1004418176631062564) (lf 14698537163) (lf 14698537163)) (node (lf 2039929) (lf 9002776810074652622884) (lf 2039929) (lf 2039929)) (lf 756683904920084496))) (node (node (node (lf 11342520455) (lf 7084252365015470014480) (lf 11342520455) (lf 11342520455)) (node (lf 7315365933) (lf 1008919572671741996) (lf 7315365933) (lf 7315365933)) (node (lf 67626072629275) (lf 1099000919121363032) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658034785) (lf 891816085681651772) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570256915) (lf 9298140877041540218896) (lf 5570256915) (lf 5570256915)) (node (lf 1351829) (lf 123158187999296) (lf 1351829) (lf 1351829)) (node (lf 7315693605) (lf 9003074032256896827400) (lf 7315693605) (lf 7315693605)) (lf 3227943)) (node (node (lf 12550627475) (lf 8264898035527627112476) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 1004418174752014344) (lf 12953559227) (lf 12953559227)) (node (lf 7584161873) (lf 6936714443421567451156) (lf 7584161873) (lf 7584161873)) (lf 3514795)) (node (node (lf 1400995) (lf 102265856147496) (lf 1400995) (lf 1400995)) (node (lf 61028331806791) (lf 1098969576328912934) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389615707) (lf 8707809048879858073636) (lf 8389615707) (lf 8389615707)) (lf 734172511369134104)))) (node (node (node (node (lf 90119) (lf 1335340) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618214931) (lf 122608163815484) (lf 50033618214931) (lf 50033618214931)) (node (lf 68726792364093) (lf 972868785957175334) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1155085) (lf 819734300642869264) (lf 1155085) (lf 1155085)) (node (lf 4362461229) (lf 100067235512366) (lf 4362461229) (lf 4362461229)) (node (lf 16980353181) (lf 630578721601978376) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 1062952873401057340) (lf 3285391) (lf 3285391))) (node (node (lf 10268876947) (lf 8855193843688383250456) (lf 10268876947) (lf 10268876947)) (node (lf 1499289) (lf 9150666037728258162766) (lf 1499289) (lf 1499289)) (node (lf 13282196226605860028456) (lf 6272640659568023879692) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3326269)) (node (node (lf 8117414157133615890572) (lf 7600896313666168111132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705601568) (lf 122604942589964) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16309182643) (lf 846758100785922068) (lf 16309182643) (lf 16309182643)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 1080966176089964602) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 1080959575597105196) (lf 11342766217) (lf 11342766217)) (node (lf 47834326425623) (lf 1099000917913403462) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345000124) (lf 909820590197129258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9731956875) (lf 9150368766067990708240) (lf 9731956875) (lf 9731956875)) (node (lf 7583834153) (lf 131953073193006) (lf 7583834153) (lf 7583834153)) (node (lf 106390194929471084095471648) (lf 6272640657369000624136) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260685) (lf 1098989367538286666) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 95667712540696) (lf 1253401) (lf 1253401)) (node (lf 16711491737) (lf 8855419057754612645974) (lf 16711491737) (lf 16711491737)) (node (lf 13429788193594314408036) (lf 7969795157547918180364) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244363)) (node (node (lf 8191210140627507527822) (lf 119857237147676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442438) (lf 1062954525352886292) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121147447) (lf 9003074038853966594068) (lf 8121147447) (lf 8121147447)) (lf 3219847))) (node (node (node (lf 1122313) (lf 1080983768276009050) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 1116994970222805036) (lf 3020251149) (lf 3020251149)) (node (lf 15101272279) (lf 134155384815696) (lf 15101272279) (lf 15101272279)) (node (lf 2023663) (lf 990889780731052082) (lf 2023663) (lf 2023663))) (node (node (lf 88520417976457) (lf 8043708236831480463376) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 8265069188806141919290) (lf 102816619585683) (lf 102816619585683)) (node (lf 106994141370981130044981282) (lf 8707709954294892953608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1098999263142936668) (lf 3408159) (lf 3408159))) (node (node (lf 14563942553) (lf 138548666662936) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 630578720997998600) (lf 1548349) (lf 1548349)) (node (lf 16175194319) (lf 972854491232206860) (lf 16175194319) (lf 16175194319)) (lf 3359063)) (node (node (lf 12953329817) (lf 6862972514117985091624) (lf 12953329817) (lf 12953329817)) (node (lf 1810635) (lf 1062972118612672548) (lf 1810635) (lf 1810635)) (node (lf 13872528070710259515480) (lf 846766895268331556) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 79169333854224))) (node (node (node (lf 11342651529) (lf 8264843985735028801552) (lf 11342651529) (lf 11342651529)) (node (lf 59926403915789) (lf 14630469676) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029609626) (lf 1099000919389798492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050873) (lf 9002902924058358759484) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013707411) (lf 9150666003643397701648) (lf 12013707411) (lf 12013707411)) (node (lf 16443220133) (lf 8265105220901695832128) (lf 16443220133) (lf 16443220133)) (node (lf 7986815079) (lf 666609716033650700) (lf 7986815079) (lf 7986815079)) (lf 3162411)) (node (node (lf 14698373275) (lf 819740897712635932) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 1062924286098661384) (lf 16980091067) (lf 16980091067)) (node (lf 16175186156) (lf 6936723450620822208532) (lf 16175186156) (lf 16175186156)) (lf 3228003)) (node (node (lf 10773348923201055662114) (lf 7600923341861002149928) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 100949364644900102929465358) (lf 122606955855914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255266875) (lf 8707854084876131860516) (lf 8255266875) (lf 8255266875)) (lf 89620667007004)))) (node (node (node (node (lf 1204359) (lf 123151745310764) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 8855419032465845207080) (lf 2751782949) (lf 2751782949)) (node (lf 12470512453668770955282) (lf 1004413780866187334) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139105067180221) (lf 9003074048749571244070) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9887652997286160605194) (lf 9664036880) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154452497) (lf 8264979110216524578862) (lf 3154452497) (lf 3154452497)) (node (lf 778331) (lf 6567707497755597504520) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 108858631127110) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 819738698689380376) (lf 1237015) (lf 1237015)) (node (lf 16711688375) (lf 136353804124246) (lf 16711688375) (lf 16711688375)) (node (lf 7315742763) (lf 747674510937079820) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 1319067) (lf 9297996768450533867548) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 1004392886789505044) (lf 614467) (lf 614467)) (node (lf 13724936103172250681444) (lf 909808493958610964) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178869))) (node (node (node (lf 4764917767) (lf 1080969474624847936) (lf 4764917767) (lf 4764917767)) (node (lf 32438747504683) (lf 927841584031383596) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311441748119) (lf 1004421477716131914) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056863) (lf 846774591849726002) (lf 1056863) (lf 1056863))) (node (node (lf 11745222795) (lf 8264961079325340647440) (lf 11745222795) (lf 11745222795)) (node (lf 11216124825265393434640) (lf 9298239972726016966702) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9445746397716005191840) (lf 6936741458422261956616) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195157) (lf 1062968266563715152) (lf 3195157) (lf 3195157))) (node (node (lf 10330573015638421454868) (lf 105563317338136) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 33539064487963) (lf 9150666042126304673878) (lf 33539064487963) (lf 33539064487963)) (node (lf 13429788193594314358828) (lf 9002812825677532119052) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359055)) (node (node (lf 4362346525) (lf 138548935098396) (lf 4362346525) (lf 4362346525)) (node (lf 1777801) (lf 1099000914557960212) (lf 1777801) (lf 1777801)) (node (lf 16712130791) (lf 7969741127546529169444) (lf 16712130791) (lf 16712130791)) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 7084234350616960499728) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 963875879145439276) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101272217) (lf 122609640210514) (lf 15101272217) (lf 15101272217)) (node (lf 1958079) (lf 8707836078174203740210) (lf 1958079) (lf 1958079))) (node (node (lf 87970662170764) (lf 117657408552976) (lf 87970662170764) (lf 87970662170764)) (node (lf 1466533) (lf 8265123232001670463546) (lf 1466533) (lf 1466533)) (node (lf 1990891) (lf 990866690986868744) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 1946378259) (lf 9298140881439586730008) (lf 1946378259) (lf 1946378259)) (node (lf 33539064438813) (lf 1004393985495842824) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911055) (lf 1098955282677628940) (lf 16040911055) (lf 16040911055)) (lf 3277145)) (node (node (lf 15101075617) (lf 8264925063722461151272) (lf 15101075617) (lf 15101075617)) (node (lf 15906463885) (lf 1004411579695415334) (lf 15906463885) (lf 15906463885)) (node (lf 16712130777) (lf 846766896878944292) (lf 16712130777) (lf 16712130777)) (lf 864770297587589136))) (node (node (node (lf 5033271307) (lf 6420223621556246741008) (lf 5033271307) (lf 5033271307)) (node (lf 3154436111) (lf 16912449580) (lf 3154436111) (lf 3154436111)) (node (lf 53332555816989) (lf 1099008059235991647) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018097) (lf 9002920938456868274236) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013756563) (lf 7084252369413516525592) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9298239982621621616704) (lf 1499191) (lf 1499191)) (node (lf 16040911015) (lf 6125057699778824273932) (lf 16040911015) (lf 16040911015)) (lf 3244337)) (node (node (lf 51129237020685) (lf 1008892084880769052) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 1004384090159480844) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990771) (lf 9002776801278559600660) (lf 1990771) (lf 1990771)) (lf 3178857)) (node (node (lf 11275640994) (lf 8265006128515753967656) (lf 11275640994) (lf 11275640994)) (node (lf 999912930287337614) (lf 122607492530226) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599003) (lf 9002812839971183280166) (lf 16980599003) (lf 16980599003)) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 136347495456812) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 9150666016837537234984) (lf 7046766631) (lf 7046766631)) (node (lf 133055538446547) (lf 1004421477447696454) (lf 133055538446547) (lf 133055538446547)) (node (lf 141304224653533) (lf 7305757423382114566186) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9731940491) (lf 1116971880478507024) (lf 9731940491) (lf 9731940491)) (node (lf 7583686673) (lf 8855301942174068244526) (lf 7583686673) (lf 7583686673)) (node (lf 1827035) (lf 666607518621007880) (lf 1827035) (lf 1827035)) (node (lf 3260681) (lf 8707854103567829532742) (lf 3260681) (lf 3260681))) (node (node (lf 10268893331) (lf 10200907800) (lf 10268893331) (lf 10268893331)) (node (lf 1581209) (lf 136354072559706) (lf 1581209) (lf 1581209)) (node (lf 16846266603) (lf 7969759128750899150860) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 1826977) (lf 8855301932278463594524) (lf 1826977) (lf 1826977)) (node (lf 56630687883271) (lf 1004406080929234964) (lf 56630687883271) (lf 56630687883271)) (node (lf 1675407238955417700) (lf 81370840432660) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3342709))) (node (node (node (lf 11208302727) (lf 1008919577168183374) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 1080963973643681836) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061472918) (lf 1098989367538212938) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105595) (lf 8707709977384637136946) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 7600923328666862616592) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 123157516910646) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 876645) (lf 8707664918298619166728) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 129749620686928) (lf 3326229) (lf 3326229))) (node (node (lf 10268893321) (lf 7896134288639582126104) (lf 10268893321) (lf 10268893321)) (node (lf 103916399648939) (lf 9150666047623862812768) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980517101) (lf 7969840193544191967244) (lf 16980517101) (lf 16980517101)) (lf 3211601)) (node (node (lf 6509830169) (lf 819747494782402600) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 1004406082002976804) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880247) (lf 765702101975515172) (lf 16577880247) (lf 16577880247)) (lf 3441023))) (node (node (node (lf 9740061028098951421958) (lf 8855121781696298680336) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4094009381) (lf 1116998268757737516) (lf 4094009381) (lf 4094009381)) (node (lf 67626206978131) (lf 1004423677678944344) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658067569) (lf 1062947375842918450) (lf 8658067569) (lf 8658067569))) (node (node (lf 1543675923) (lf 136349106503696) (lf 1543675923) (lf 1543675923)) (node (lf 16443138213) (lf 8855365002464456196160) (lf 16443138213) (lf 16443138213)) (node (lf 7315726437) (lf 8707854069482969071624) (lf 7315726437) (lf 7315726437)) (lf 3260709)) (node (node (lf 10537361555) (lf 756690502258327580) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 1004411577682149384) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584211049) (lf 8707854071681992327180) (lf 7584211049) (lf 7584211049)) (lf 3408225)) (node (node (lf 352291) (lf 8264961092519480180776) (lf 352291) (lf 352291)) (node (lf 15906611341) (lf 1004421475300212774) (lf 15906611341) (lf 15906611341)) (node (lf 17249018073) (lf 8707773020082839044132) (lf 17249018073) (lf 17249018073)) (lf 1008895936393117712))) (node (node (node (lf 9597722763) (lf 7600815242275805528080) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1080983764853276716) (lf 131403384971431) (lf 131403384971431)) (node (lf 1567320846489067548) (lf 6272523563778688778248) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17248952513) (lf 1062952873400860732) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 9297861658262689251352) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 131955220676686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108016365720617126) (lf 7453223273088327909388) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326259)) (node (node (lf 103914386186381) (lf 6715398554930970476572) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 1004411577950584844) (lf 516155) (lf 516155)) (node (lf 8255332403) (lf 7969795161945964691476) (lf 8255332403) (lf 8255332403)) (lf 3309929)) (node (node (lf 88859811084653856798556166) (lf 8265069178910537269288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 122607492726834) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250203) (lf 8117414160427787976742) (lf 16846250203) (lf 16846250203)) (lf 819747502097350696))))) (node (node (node (node (node (lf 90117) (lf 100066497314860) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 123156577386536) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 122608163618876) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727329366109) (lf 91266445082662) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11476885643) (lf 9150341744470226436112) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 1117024657037197356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980386013) (lf 630578719991365640) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 9002983988851651575868) (lf 3195139) (lf 3195139))) (node (node (lf 1243006692703223812) (lf 92369177608216) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653868811560468630) (lf 8855419053356566134862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282160193960349040680) (lf 738667311682322444) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359035)) (node (node (lf 8117414157133615939732) (lf 8855220867485170778140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 972854491702034444) (lf 1564855) (lf 1564855)) (node (lf 16443662515) (lf 846758099175309332) (lf 16443662515) (lf 16443662515)) (lf 3260781))) (node (node (node (lf 1409392645) (lf 1080963977066709046) (lf 1409392645) (lf 1409392645)) (node (lf 7046766601) (lf 927837185984806956) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 1062958370959122502) (lf 1761367) (lf 1761367)) (node (lf 139104664395965) (lf 846770195413827626) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5301723147) (lf 95667175669776) (lf 5301723147) (lf 5301723147)) (node (lf 7583834157) (lf 117659421818926) (lf 7583834157) (lf 7583834157)) (node (lf 70925010313297) (lf 738665111048454152) (lf 70925010313297) (lf 70925010313297)) (node (lf 3178765) (lf 8117540281008563880010) (lf 3178765) (lf 3178765))) (node (node (lf 12282159239) (lf 1116976278525018136) (lf 12282159239) (lf 12282159239)) (node (lf 12953395353) (lf 136355548954736) (lf 12953395353) (lf 12953395353)) (node (lf 15772246187) (lf 7305712370893166362636) (lf 15772246187) (lf 15772246187)) (lf 3342663)) (node (node (lf 1826967) (lf 8265069172313467502620) (lf 1826967) (lf 1826967)) (node (lf 15503909063) (lf 1004421474092253204) (lf 15503909063) (lf 15503909063)) (node (lf 16980582645) (lf 8707854076080038838292) (lf 16980582645) (lf 16980582645)) (lf 3506553))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 12482723884) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 14966128720) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056439) (lf 909824988243640370) (lf 2056439) (lf 2056439))) (node (node (lf 44532435656713) (lf 9150449830861283524624) (lf 44532435656713) (lf 44532435656713)) (node (lf 12550824083) (lf 8855301948771138011194) (lf 12550824083) (lf 12550824083)) (node (lf 843811) (lf 7969840191345168711688) (lf 843811) (lf 843811)) (node (lf 3490077) (lf 1062968266563846232) (lf 3490077) (lf 3490077))) (node (node (lf 119307280490633) (lf 123155503644696) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227824150620029082) (lf 14965932095) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449731119) (lf 7969885229540465754124) (lf 7449731119) (lf 7449731119)) (lf 3162451)) (node (node (lf 12953329821) (lf 1080956277062205480) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 1004421475165995044) (lf 15772377291) (lf 15772377291)) (node (lf 66528440393833) (lf 9002812838871671652388) (lf 66528440393833) (lf 66528440393833)) (lf 756694357259911184))) (node (node (node (lf 92919001391241) (lf 7600761199080276983824) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315234829) (lf 1080977167783411756) (lf 7315234829) (lf 7315234829)) (node (lf 9224371956933029675210) (lf 122610311299164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 8117459208518689669180) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570453523) (lf 8855446040869469945872) (lf 5570453523) (lf 5570453523)) (node (lf 2007205) (lf 131954281152576) (lf 2007205) (lf 2007205)) (node (lf 7852564517) (lf 6051198665889813790732) (lf 7852564517) (lf 7852564517)) (lf 3260711)) (node (node (lf 14698111123) (lf 8855193845887406506012) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 972852292678778888) (lf 106115557187741) (lf 106115557187741)) (node (lf 111225898279995991999184976) (lf 738671708118220820) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539297)) (node (node (lf 1466531) (lf 8264979106917989695528) (lf 1466531) (lf 1466531)) (node (lf 44535523106831) (lf 1099000915765919782) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389615675) (lf 8117540260117842952228) (lf 8389615675) (lf 8389615675)) (lf 89620398571544)))) (node (node (node (node (lf 155659) (lf 117658683621420) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 8265105207707556298792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 63228026183699) (lf 1062972120223285308) (lf 63228026183699) (lf 63228026183699)) (node (lf 114852675792889672121417788) (lf 8707854085975643488294) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 24740957921293) (lf 837748699420786704) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485265) (lf 8264961095818015064110) (lf 3154485265) (lf 3154485265)) (node (lf 1135030266232520860) (lf 8707493781512778776584) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293443) (lf 1098981670956892220) (lf 3293443) (lf 3293443))) (node (node (lf 10537312403) (lf 9150341748868272947224) (lf 10537312403) (lf 10537312403)) (node (lf 2039991) (lf 119861129461846) (lf 2039991) (lf 2039991)) (node (lf 1925227) (lf 6936723446222775697420) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 778273) (lf 8264979100320919928860) (lf 778273) (lf 778273)) (node (lf 17248559293) (lf 1062972117002059788) (lf 17248559293) (lf 17248559293)) (node (lf 9224480056519836713138) (lf 8707709960891962720276) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3457393))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (node (lf 11342749833) (lf 1116988373152940076) (lf 11342749833) (lf 11342749833)) (node (lf 103367511432038939215151126) (lf 122609103142986) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513899808129212) (lf 1062942977796210730) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9731956871) (lf 9297942718657935556624) (lf 9731956871) (lf 9731956871)) (node (lf 7583637521) (lf 136351119769646) (lf 7583637521) (lf 7583637521)) (node (lf 106390194929471083827036192) (lf 6567788562548890320904) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293453) (lf 9003074068540780544074) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 8264925054926368129048) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998272919339160) (lf 9150566962934502342742) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 13429734148749317144620) (lf 8117369110137863028748) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260747)) (node (node (lf 1318945) (lf 123155772080156) (lf 1318945) (lf 1318945)) (node (lf 1777863) (lf 1062972117538930708) (lf 1777863) (lf 1777863)) (node (lf 7986798647) (lf 6272640672762163413028) (lf 7986798647) (lf 7986798647)) (lf 3375485))) (node (node (node (lf 13745036271623) (lf 1080987066810892384) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315234859) (lf 1135009369000722476) (lf 7315234859) (lf 7315234859)) (node (lf 16711885015) (lf 1004421478253002834) (lf 16711885015) (lf 16711885015)) (node (lf 2023647) (lf 1062947375842721842) (lf 2023647) (lf 2023647))) (node (node (lf 720655664502898824) (lf 8265069165716397735952) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213631667) (lf 119859250413626) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925351) (lf 9002857859474782650376) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 9003074078436385194076) (lf 3440927) (lf 3440927))) (node (node (lf 14563877001) (lf 8265105198911463276568) (lf 14563877001) (lf 14563877001)) (node (lf 35738222026797) (lf 1004379691844468744) (lf 35738222026797) (lf 35738222026797)) (node (lf 16175194287) (lf 990868890010124300) (lf 16175194287) (lf 16175194287)) (lf 3424599)) (node (node (lf 15100813465) (lf 7084333443002902364200) (lf 15100813465) (lf 15100813465)) (node (lf 1941707) (lf 1098968476817285156) (lf 1941707) (lf 1941707)) (node (lf 13872496543863466164312) (lf 7748479277853414228004) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 837748699420712976))) (node (node (node (lf 756688309946753158) (lf 8855139796094808195088) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 59927477723149) (lf 15033172012) (lf 59927477723149) (lf 59927477723149)) (node (lf 9224371956382669815962) (lf 129757338239080) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 909830484191166524) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161191059) (lf 9298239956233342550032) (lf 14161191059) (lf 14161191059)) (node (lf 16443220117) (lf 8855419045659984740416) (lf 16443220117) (lf 16443220117)) (node (lf 7047274567) (lf 7969660049559096819724) (lf 7047274567) (lf 7047274567)) (lf 3359023)) (node (node (lf 1286173) (lf 927827290380140572) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 1062972116733624328) (lf 139100906021021) (lf 139100906021021)) (node (lf 140753663541484) (lf 8117315071340380995604) (lf 140753663541484) (lf 140753663541484)) (lf 3260771)) (node (node (lf 88255274378863047984037892) (lf 105564391079976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929432590) (lf 1062972119015325738) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255135803) (lf 1062939679261524004) (lf 8255135803) (lf 8255135803)) (lf 819744752848519196)))) (node (node (node (node (lf 1335431) (lf 131952334995500) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 8855446054063609479208) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 122608834707526) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067049149) (lf 6936777505910978658346) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 9887652997285959254020) (lf 963849490866208784) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583686697) (lf 7600923345159537033262) (lf 7583686697) (lf 7583686697)) (node (lf 778327) (lf 6936642379230459625480) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 1062958370958999622) (lf 3178761) (lf 3178761))) (node (node (lf 3691192343) (lf 837753097467297816) (lf 3691192343) (lf 3691192343)) (node (lf 12282306713) (lf 138552827412566) (lf 12282306713) (lf 12282306713)) (node (lf 8255266891) (lf 9002758782482003574796) (lf 8255266891) (lf 8255266891)) (lf 3506497)) (node (node (lf 1319063) (lf 7600923335263932383260) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 1004393986301149204) (lf 680003) (lf 680003)) (node (lf 13724936103172250681444) (lf 9002920916466635718676) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3228021))) (node (node (node (lf 4765048839) (lf 1116998271643877440) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 12214255660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804250415255) (lf 1004423676739420234) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056831) (lf 7969840214434912895026) (lf 1056831) (lf 1056831))) (node (node (lf 11745222791) (lf 8855256889685120040976) (lf 11745222791) (lf 11745222791)) (node (lf 11216124835161132302352) (lf 105565330604086) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1153045214564941984) (lf 6936777487219280986120) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227925) (lf 120953259130960) (lf 3227925) (lf 3227925))) (node (node (lf 10330573015638421454856) (lf 8265006119719660945432) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 67624059232307) (lf 8855446081551400173658) (lf 67624059232307) (lf 67624059232307)) (node (lf 139104396091627) (lf 7305757406889440149516) (lf 139104396091627) (lf 139104396091627)) (lf 3457359)) (node (node (lf 6509830173) (lf 8855446047466539712540) (lf 6509830173) (lf 6509830173)) (node (lf 14497136776) (lf 1004393987374891044) (lf 14497136776) (lf 14497136776)) (node (lf 16712130775) (lf 747687705076613156) (lf 16712130775) (lf 16712130775)) (lf 3359103))) (node (node (node (lf 9739988966106397196292) (lf 7600743184681767469072) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898317) (lf 981890277923356716) (lf 33538124898317) (lf 33538124898317)) (node (lf 1117015867454570648) (lf 1062972121699680338) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9445859000902036996286) (lf 9002983983354093436978) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87970662170760) (lf 119856431841296) (lf 87970662170760) (lf 87970662170760)) (node (lf 1466517) (lf 9298140900131284402234) (lf 1466517) (lf 1466517)) (node (lf 1925283) (lf 74773770665992) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 3959660571) (lf 8855446045267516456984) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 1004400582565707784) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911023) (lf 8117540246923703418892) (lf 16040911023) (lf 16040911023)) (lf 3277149)) (node (node (lf 8265006124671490523280) (lf 8855220874082240544808) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1941725) (lf 1004413778718703654) (lf 1941725) (lf 1941725)) (node (lf 141303956283609) (lf 8707709969688055742500) (lf 141303956283609) (lf 141303956283609)) (lf 864780748316999696))) (node (node (node (lf 5033385995) (lf 6715371526736136437776) (lf 5033385995) (lf 5033385995)) (node (lf 61026049810471) (lf 1008923970718318636) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725718605853) (lf 1099008066416705644) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018081) (lf 972880879511273532) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 117661569302606) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577781959) (lf 6272631652368769122316) (lf 16577781959) (lf 16577781959)) (lf 3326257)) (node (node (lf 51131384569877) (lf 1080949679992438812) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 1004392886252634124) (lf 16980091037) (lf 16980091037)) (node (lf 8255348851) (lf 6936777493816350752788) (lf 8255348851) (lf 8255348851)) (lf 3211625)) (node (node (lf 1368103) (lf 8855301938875533361192) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 1004418177570586674) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980598971) (lf 7305757421183091310630) (lf 16980598971) (lf 16980598971)) (lf 1080953531236483100)))) (node (node (node (node (lf 89070240874630) (lf 138549404860460) (lf 89070240874630) (lf 89070240874630)) (node (lf 57727112241161) (lf 9298239969427482083368) (lf 57727112241161) (lf 57727112241161)) (node (lf 119861130453138) (lf 990900776048754758) (lf 119861130453138) (lf 119861130453138)) (node (lf 141304224653501) (lf 7453331375972059414570) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537246859) (lf 1134986279256424464) (lf 10537246859) (lf 10537246859)) (node (lf 4362444841) (lf 9150449847353957941294) (lf 4362444841) (lf 4362444841)) (node (lf 1827031) (lf 8707529810309797806088) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 1062958370959196230) (lf 3293449) (lf 3293449))) (node (node (lf 10268893319) (lf 963853888912719896) (lf 10268893319) (lf 10268893319)) (node (lf 2040001) (lf 138553095848026) (lf 2040001) (lf 2040001)) (node (lf 15906726091) (lf 765688909446594572) (lf 15906726091) (lf 15906726091)) (lf 3211591)) (node (node (lf 1269911) (lf 9150449837458353291292) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 1004411578487455764) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1675407239156768868) (lf 1062930883168305172) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 1080977167783411747) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 1116992771199516716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798001593970114710) (lf 1099000918181838922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 9002857882564526833714) (lf 2105591) (lf 2105591))) (node (node (lf 44531361898505) (lf 105562780467216) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289920815357025861650) (lf 131953610063926) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942181) (lf 9002812823478508863496) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 134148204068944) (lf 3375385) (lf 3375385))) (node (node (lf 14563877015) (lf 8265069170114444247064) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 9298240000213807661152) (lf 103916399583387) (lf 103916399583387)) (node (lf 138554573168874) (lf 8117414146134136815628) (lf 138554573168874) (lf 138554573168874)) (lf 3244369)) (node (node (lf 6509830161) (lf 864783491727196200) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 1004411579561197604) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781975) (lf 7969759141945038684196) (lf 16577781975) (lf 16577781975)) (lf 3506559))) (node (node (node (lf 9740061028098951421956) (lf 6198808649475800924176) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3020201997) (lf 1135012667535654956) (lf 3020201997) (lf 3020201997)) (node (lf 51133398278171) (lf 122610042863704) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658067553) (lf 1098976173398753330) (lf 8658067553) (lf 8658067553))) (node (node (lf 1812111379) (lf 138548129792016) (lf 1812111379) (lf 1812111379)) (node (lf 1548453) (lf 9298086860234290741312) (lf 1548453) (lf 1548453)) (node (lf 7852597349) (lf 9003001974662858768392) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 10537361547) (lf 6420223628153316507676) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 909801897895477256) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129722695761) (lf 1062926485121990668) (lf 62129722695761) (lf 62129722695761)) (lf 3440993)) (node (node (lf 417827) (lf 8855256902879259574312) (lf 417827) (lf 417827)) (node (lf 129757137682572) (lf 1004423674323501094) (lf 129757137682572) (lf 129757137682572)) (node (lf 1153058410315284696) (lf 972867685371740196) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1080943082922598416))) (node (node (node (lf 10403029131) (lf 92368640737296) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 1135026961187029036) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101305051) (lf 6567671468958578475016) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 1098981670956695612) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944596496403) (lf 756688303235072024) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437512784544503480342) (lf 136353267253326) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66528037642343) (lf 738667310071709708) (lf 66528037642343) (lf 66528037642343)) (lf 3359031)) (node (node (lf 103914654638221) (lf 6862972507520915324956) (lf 103914654638221) (lf 103914654638221)) (node (lf 516151) (lf 1004413776973873164) (lf 516151) (lf 516151)) (node (lf 7718199347) (lf 8117369114535909539860) (lf 7718199347) (lf 7718199347)) (lf 3342697)) (node (node (lf 88859811120682653817520134) (lf 8855364989270316662824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 1098983324385181746) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846119099) (lf 846767996390572070) (lf 16846119099) (lf 16846119099)) (lf 864783498371137576))))) (node (node (node (node (node (lf 155653) (lf 102265520603180) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890756624) (lf 1004418178241675324) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727329366077) (lf 1062940778772955174) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13624500363) (lf 9297915697060171284496) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1135039055815114796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101304989) (lf 7969624018563054534664) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 990895279094595644) (lf 3219847) (lf 3219847))) (node (node (lf 1243008891726479364) (lf 7895963151853741735960) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581239) (lf 8855446074954330406990) (lf 1581239) (lf 1581239)) (node (lf 13282196222757368004648) (lf 8707601870102859120652) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391803)) (node (node (lf 8117414157133615939724) (lf 9297942725255005323292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 1004421473555382284) (lf 1564847) (lf 1564847)) (node (lf 16577880275) (lf 7969840197942238478356) (lf 16577880275) (lf 16577880275)) (lf 3309933))) (node (node (node (lf 2483134469) (lf 864793393975787578) (lf 2483134469) (lf 2483134469)) (node (lf 11342766245) (lf 11677319212) (lf 11342766245) (lf 11342766245)) (node (lf 48934106587207) (lf 1062972120894373958) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513900345131228) (lf 8707709972986590625834) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5301723143) (lf 8264925050528321617936) (lf 5301723143) (lf 5301723143)) (node (lf 7583670289) (lf 119858445107246) (lf 7583670289) (lf 7583670289)) (node (lf 53332555735073) (lf 738665112659066888) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 8707836091368343273546) (lf 3195149) (lf 3195149))) (node (node (lf 14429642887) (lf 1134990677302935576) (lf 14429642887) (lf 14429642887)) (node (lf 16711688361) (lf 138554572243056) (lf 16711688361) (lf 16711688361)) (node (lf 1941613) (lf 7453286323483111211020) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 1564815) (lf 8855364982673246896156) (lf 1564815) (lf 1564815)) (node (lf 14430036103) (lf 1004423673115541524) (lf 14430036103) (lf 14430036103)) (node (lf 138555110105330) (lf 1062930883168501780) (lf 138555110105330) (lf 138555110105330)) (lf 3539321))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (node (lf 3020251173) (lf 1008908577555300396) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769369) (lf 129749620613200) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056431) (lf 8707773027779420438578) (lf 2056431) (lf 2056431))) (node (node (lf 5435957257) (lf 9298023783451228373008) (lf 5435957257) (lf 5435957257)) (node (lf 16308986035) (lf 9150449853951027707962) (lf 16308986035) (lf 16308986035)) (node (lf 942187) (lf 8117414143935113560072) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 9003074076237361938520) (lf 3522845) (lf 3522845))) (node (node (lf 14563877013) (lf 131951596797976) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 122610311200831) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175194347) (lf 8707754992490189996044) (lf 16175194347) (lf 16175194347)) (lf 3195219)) (node (node (lf 15100813469) (lf 1116985074618040360) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 1004423674189283364) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926621122665) (lf 7305757420083579682852) (lf 70926621122665) (lf 70926621122665)) (lf 756683906732064784))) (node (node (node (lf 10268844169) (lf 85771570872336) (lf 10268844169) (lf 10268844169)) (node (lf 33538124849165) (lf 1117005965339246636) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191345281055680184474) (lf 1062972122370768988) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 891816087292264508) (lf 8657969249) (lf 8657969249))) (node (node (lf 10134659219) (lf 9150593946049359642640) (lf 10134659219) (lf 10134659219)) (node (lf 2007189) (lf 136352327729216) (lf 2007189) (lf 2007189)) (node (lf 1892455) (lf 6567707499954620760076) (lf 1892455) (lf 1892455)) (lf 3309863)) (node (node (lf 12550627467) (lf 9150341751067296202780) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 1004423672310235144) (lf 139101174472891) (lf 139101174472891)) (node (lf 140753663541484) (lf 8707601874500905631764) (lf 140753663541484) (lf 140753663541484)) (lf 3162467)) (node (node (lf 1351717) (lf 8855274917277769089064) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 1004411579963850794) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332411) (lf 972867686445547556) (lf 8255332411) (lf 8255332411)) (lf 864780748853870616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745122339) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8855401018067335692328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668972421186) (lf 1099000917242314812) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139105067245805) (lf 9003001991155533185062) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9887580933094851559428) (lf 864770297587662864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583686701) (lf 7084387489496965791790) (lf 7583686701) (lf 7583686701)) (node (lf 1826911) (lf 9002641686692668473352) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 9003074060844199149628) (lf 3318163) (lf 3318163))) (node (node (lf 10537345173) (lf 9297915701458217795608) (lf 10537345173) (lf 10537345173)) (node (lf 12953510057) (lf 123159664394326) (lf 12953510057) (lf 12953510057)) (node (lf 7449976939) (lf 7969741114352389636108) (lf 7449976939) (lf 7449976939)) (lf 3375425)) (node (node (lf 778263) (lf 8855274910680699322396) (lf 778263) (lf 778263)) (node (lf 1153027620231151776) (lf 1098955282677751820) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2007157) (lf 9002857866071852417044) (lf 2007157) (lf 2007157)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 981890282822516800) (lf 4764803079) (lf 4764803079)) (node (lf 92919873962120) (lf 837769590141796396) (lf 92919873962120) (lf 92919873962120)) (node (lf 103367511432038939215052822) (lf 1004418179181199434) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9335178535360133824700) (lf 8117540263416377835562) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745239183) (lf 6863008529720864587792) (lf 11745239183) (lf 11745239183)) (node (lf 7583834129) (lf 138550143057966) (lf 7583834129) (lf 7583834129)) (node (lf 1153045214564942040) (lf 6936723444023752441864) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326221) (lf 990910671452045392) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 8855220865286147522584) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 8855446079352376918102) (lf 1531963) (lf 1531963)) (node (lf 13429788193594314407980) (lf 801717706465624076) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293515)) (node (node (lf 2214830105) (lf 131951865233436) (lf 2214830105) (lf 2214830105)) (node (lf 1630345) (lf 1098983322371915796) (lf 1630345) (lf 1630345)) (node (lf 7986667575) (lf 6936723459416915230756) (lf 7986667575) (lf 7986667575)) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 684626311150501904) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538124898341) (lf 927847081589604396) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564384921) (lf 1004423677276291154) (lf 14564384921) (lf 14564384921)) (node (lf 2023615) (lf 1098976173398556722) (lf 2023615) (lf 2023615))) (node (node (lf 720655664502898824) (lf 8855364976076177129488) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 123157785346106) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990887) (lf 9002920909869565952008) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 1099008059235991656) (lf 3473695) (lf 3473695))) (node (node (lf 7969714099905612644488) (lf 8855401009271242670104) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738222026781) (lf 1004384089891045384) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943823) (lf 76972793921548) (lf 16040943823) (lf 16040943823)) (lf 3490135)) (node (node (lf 12953329809) (lf 7600842277067709333544) (lf 12953329809) (lf 12953329809)) (node (lf 1663117) (lf 1099000915631702052) (lf 1663117) (lf 1663117)) (node (lf 13872528070710259417176) (lf 7969840206738331500580) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 837759150552727568))) (node (node (node (lf 1812045835) (lf 9297861653864642740240) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 16107044908) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 134148204068959) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 909830485801779260) (lf 17249050849) (lf 17249050849))) (node (node (lf 12013723795) (lf 6198808653873847435288) (lf 12013723795) (lf 12013723795)) (node (lf 16443023509) (lf 8855446067257749012544) (lf 16443023509) (lf 16443023509)) (node (lf 7047274535) (lf 8707529812508821061644) (lf 7047274535) (lf 7047274535)) (lf 3506479)) (node (node (lf 15944730714125) (lf 10469343260) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 1098953083654496264) (lf 12953559197) (lf 12953559197)) (node (lf 17181843694) (lf 9002758786880050085908) (lf 17181843694) (lf 17181843694)) (lf 3309923)) (node (node (lf 10773348921001831055364) (lf 7896071247040891846696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 1004411580500721714) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599027) (lf 9003074047650059616292) (lf 16980599027) (lf 16980599027)) (lf 837759151358033948)))) (node (node (node (node (lf 1204363) (lf 136347495268387) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 9150593959243499175976) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605092909203) (lf 1004418178912763974) (lf 133605092909203) (lf 133605092909203)) (node (lf 141304224719085) (lf 801734199140040746) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9887652997286160605188) (lf 1008885487811002384) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362461201) (lf 105564793733166) (lf 4362461201) (lf 4362461201)) (node (lf 778319) (lf 666607517010395144) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 8117540278809540624454) (lf 3211529) (lf 3211529))) (node (node (lf 5838675991) (lf 864774695634173976) (lf 5838675991) (lf 5838675991)) (node (lf 16711606441) (lf 123159932829786) (lf 16711606441) (lf 16711606441)) (node (lf 7181262891) (lf 6936741460621285212172) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 1319055) (lf 105563585773596) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1004396185324437524) (lf 1630279) (lf 1630279)) (node (lf 1675407239156768882) (lf 972858889278717972) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 1135012670153392192) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 963870381587218476) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116164807) (lf 122609103339594) (lf 135804116164807) (lf 135804116164807)) (node (lf 974943) (lf 8117414167024857743410) (lf 974943) (lf 974943))) (node (node (lf 13892968591) (lf 7600896307069098344464) (lf 13892968591) (lf 13892968591)) (node (lf 11216124835160998084624) (lf 8855301946572114755638) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1153045214564909216) (lf 7453286321284087955464) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277077) (lf 1062970465587003472) (lf 3277077) (lf 3277077))) (node (node (lf 84122774184073) (lf 8855301930079440338968) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 9150593986731289870426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16175177963) (lf 7453331359479384997900) (lf 16175177963) (lf 16175177963)) (lf 3490127)) (node (node (lf 2214797329) (lf 9298239962830412316700) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 1004396186398179364) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 8707610890496253411364) (lf 16712130743) (lf 16712130743)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 83572547584016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59927477723179) (lf 1008911876090232876) (lf 59927477723179) (lf 59927477723179)) (node (lf 1794139) (lf 1099000918718709842) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 990889781536456754) (lf 2105473) (lf 2105473))) (node (node (lf 87970662154376) (lf 123154966773776) (lf 87970662154376) (lf 87970662154376)) (node (lf 2007219) (lf 9298167921729048674362) (lf 2007219) (lf 2007219)) (node (lf 1990819) (lf 1062924286098538504) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 6107144219) (lf 9298167903037351002136) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 1004406080123928584) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040714415) (lf 8707836057283482812428) (lf 16040714415) (lf 16040714415)) (lf 3318163)) (node (node (lf 303139) (lf 9150368779262130241576) (lf 303139) (lf 303139)) (node (lf 1810573) (lf 122606687223846) (lf 1810573) (lf 1810573)) (node (lf 17249018101) (lf 891802891542118436) (lf 17249018101) (lf 17249018101)) (lf 864770297789153296))) (node (node (node (lf 5033517067) (lf 6862945479326081286160) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 1080981565829988396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725987057693) (lf 5460866824533992112136) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018049) (lf 990895278289190972) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161436819) (lf 8043483061248158040088) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 119860592590926) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577781927) (lf 6936714439023520940044) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 51131384569869) (lf 1116978477548273692) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 1004393985764278284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852679251) (lf 7453286327881157722132) (lf 7852679251) (lf 7852679251)) (lf 3228009)) (node (node (lf 30239724216359) (lf 9150449844055423057960) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 1004421476105519154) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315739) (lf 846767994779959334) (lf 16846315739) (lf 16846315739)) (lf 92369915838504)))) (node (node (node (node (lf 872488965) (lf 864786796906020910) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 9298275998224501112872) (lf 2751766537) (lf 2751766537)) (node (lf 133055269986450) (lf 1004423676470984774) (lf 133055269986450) (lf 133055269986450)) (node (lf 141304224522429) (lf 846770193803214890) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537279629) (lf 6715398548333900709904) (lf 10537279629) (lf 10537279629)) (node (lf 3020234769) (lf 9298023799943902789678) (lf 3020234769) (lf 3020234769)) (node (lf 1827023) (lf 9002677715489687502856) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 9003074066341757288518) (lf 3326217) (lf 3326217))) (node (node (lf 14429659287) (lf 981868287690637336) (lf 14429659287) (lf 14429659287)) (node (lf 1384601) (lf 131956428636256) (lf 1384601) (lf 1384601)) (node (lf 15906726059) (lf 8707628891700623392780) (lf 15906726059) (lf 15906726059)) (lf 3227975)) (node (node (lf 1269903) (lf 9298023790048298139676) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 1004413777510744084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104933028083) (lf 1098959680724140052) (lf 139104933028083) (lf 139104933028083)) (lf 3375481))) (node (node (node (lf 11208351879) (lf 1080977171206242382) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 1135007169977434156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1777753) (lf 122609640030288) (lf 1777753) (lf 1777753)) (node (lf 2105583) (lf 8707755013380910923826) (lf 2105583) (lf 2105583))) (node (node (lf 1140957193) (lf 7896071233846752313360) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 7600923351756606799930) (lf 12550856883) (lf 12550856883)) (node (lf 827459) (lf 7305757404690416893960) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 1099008059235991632) (lf 3424537) (lf 3424537))) (node (node (lf 88520954912905) (lf 8855364980474223640600) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001394393259) (lf 122606687084582) (lf 138001394393259) (lf 138001394393259)) (node (lf 1957999) (lf 846753702739410956) (lf 1957999) (lf 1957999)) (lf 3260753)) (node (node (lf 6510092321) (lf 927833887449907240) (lf 6510092321) (lf 6510092321)) (node (lf 12175256455500754599946) (lf 1004413778584485924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781943) (lf 765702103586127908) (lf 16577781943) (lf 16577781943)) (lf 3539327))) (node (node (node (lf 9731907719) (lf 702640709660016656) (lf 9731907719) (lf 9731907719)) (node (lf 7315234853) (lf 13825065004) (lf 7315234853) (lf 7315234853)) (node (lf 67626206978123) (lf 1062968266563772504) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067521) (lf 9003074055346641010738) (lf 8658067521) (lf 8658067521))) (node (node (lf 3422724115) (lf 8265123208911926280208) (lf 3422724115) (lf 3422724115)) (node (lf 1548437) (lf 117660629778496) (lf 1548437) (lf 1548437)) (node (lf 7047258149) (lf 1062924286098735112) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 12550643867) (lf 7084306414808068325404) (lf 12550643867) (lf 12550643867)) (node (lf 68723570745373) (lf 1004413776705437704) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584194665) (lf 1098955282677825548) (lf 7584194665) (lf 7584194665)) (lf 3473761)) (node (node (lf 1351843) (lf 9150404808059149271080) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 91266445205542) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 90166933454884) (lf 2056315) (lf 2056315)) (lf 1080953530431176720))) (node (node (node (lf 11476770955) (lf 7895963147455695224848) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 1080987063388209196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 139103322218715) (lf 6936606350433440595976) (lf 139103322218715) (lf 139103322218715)) (node (lf 9482761497348356702400) (lf 8117540273311982485564) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10182728842672787832836) (lf 6420223625954293252120) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388647) (lf 138552290541646) (lf 12282388647) (lf 12282388647)) (node (lf 66528037642341) (lf 7748371178268217606156) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 121508719730837) (lf 7084333436405832597532) (lf 121508719730837) (lf 121508719730837)) (node (lf 516143) (lf 76972189941772) (lf 516143) (lf 516143)) (node (lf 16577896691) (lf 801722104512135188) (lf 16577896691) (lf 16577896691)) (lf 3178861)) (node (node (lf 100617059377319) (lf 9150512894450206359592) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192721) (lf 1004411581171810364) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072701) (lf 8707709970787567370278) (lf 2072701) (lf 2072701)) (lf 1008898686447255592))))) (node (node (node (node (node (lf 548869) (lf 105564055535660) (lf 548869) (lf 548869)) (node (lf 6715398561535624495238) (lf 136350717116456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 1004423675799896124) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 8117540261217354580006) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7453250302387237781643) (lf 783705503087034384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485289) (lf 1135043453861691436) (lf 3154485289) (lf 3154485289)) (node (lf 139103322218653) (lf 8117197971152999383048) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227907) (lf 8707854098070271393852) (lf 3227907) (lf 3227907))) (node (node (lf 1243008891927830532) (lf 8264898033328603856920) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1499305) (lf 9150593980134220103758) (lf 1499305) (lf 1499305)) (node (lf 13282196226605860044840) (lf 9002749775282748817420) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506491)) (node (node (lf 8117414155484147122316) (lf 7084387479601361141788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1004423672578670604) (lf 1581121) (lf 1581121)) (node (lf 16846315731) (lf 8117414150532183326740) (lf 16846315731) (lf 16846315731)) (lf 3342701))) (node (node (node (lf 2483200005) (lf 12483584058) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 1008901980485435436) (lf 92919941079177) (lf 92919941079177)) (node (lf 65426781003847) (lf 1098987168514957382) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345131196) (lf 9002857878166480322602) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5301985295) (lf 8855220860888101011472) (lf 5301985295) (lf 5301985295)) (node (lf 4362412049) (lf 123156980039726) (lf 4362412049) (lf 4362412049)) (node (lf 106390194929471084095537184) (lf 8707601867903835865096) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 1062960569982451786) (lf 3244301) (lf 3244301))) (node (node (lf 14429905047) (lf 7084333434206809341976) (lf 14429905047) (lf 14429905047)) (node (lf 16711688345) (lf 8265123247394833252438) (lf 16711688345) (lf 16711688345)) (node (lf 68727060930605) (lf 801717704855011340) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 1826959) (lf 117658213859356) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 122605479460884) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121147479) (lf 1098959680724336660) (lf 8121147479) (lf 8121147479)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 1080981569252753494) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094009387) (lf 1080966172666970156) (lf 4094009387) (lf 4094009387)) (node (lf 1549304248956297302) (lf 129757338239056) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056415) (lf 9002920932959310135346) (lf 2056415) (lf 2056415))) (node (node (lf 79724190736521) (lf 113259361976336) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 9298023806540972556346) (lf 16308920467) (lf 16308920467)) (node (lf 876611) (lf 846751503716155400) (lf 876611) (lf 876611)) (node (lf 3359007) (lf 1062970465587101788) (lf 3359007) (lf 3359007))) (node (node (lf 10805780617) (lf 136349643374616) (lf 10805780617) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 14966128703) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175194343) (lf 7969903243938975268876) (lf 16175194343) (lf 16175194343)) (lf 3277139)) (node (node (lf 10805780625) (lf 6715398561528040243240) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173398212746) (lf 122606553202724) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66528306077785) (lf 7453331372673524531236) (lf 66528306077785) (lf 66528306077785)) (lf 89619861700624))) (node (node (node (lf 11342585993) (lf 8043483056850111528976) (lf 11342585993) (lf 11342585993)) (node (lf 59927477723173) (lf 14362001452) (lf 59927477723173) (lf 59927477723173)) (node (lf 9224371956933029675162) (lf 1098999263142862940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657838145) (lf 8707755018878469062716) (lf 8657838145) (lf 8657838145))) (node (node (lf 10403094675) (lf 9298167898639304491024) (lf 10403094675) (lf 10403094675)) (node (lf 12684927125) (lf 138551351017536) (lf 12684927125) (lf 12684927125)) (node (lf 7449944167) (lf 6936642381429482881036) (lf 7449944167) (lf 7449944167)) (lf 3326247)) (node (node (lf 14698111115) (lf 9297915703657241051164) (lf 14698111115) (lf 14698111115)) (node (lf 12685107357) (lf 122604674154504) (lf 12685107357) (lf 12685107357)) (node (lf 140753663541484) (lf 9002749779680795328532) (lf 140753663541484) (lf 140753663541484)) (lf 3195235)) (node (node (lf 10773096719422698307588) (lf 9150422822457658785832) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929465414) (lf 1004423674591936554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255266907) (lf 8707836070477622345764) (lf 8255266907) (lf 8255266907)) (lf 756694358065217564)))) (node (node (node (node (lf 1138823) (lf 123156241842220) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 9150548923247225389096) (lf 1384489) (lf 1384489)) (node (lf 12470512451469747699730) (lf 909835982755938374) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139105067180253) (lf 1062940778773151782) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9887652990688889487364) (lf 927820693310373904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362461225) (lf 102266258800686) (lf 4362461225) (lf 4362461225)) (node (lf 794719) (lf 6051198663690790535176) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 8707773038774536716358) (lf 3326211) (lf 3326211))) (node (node (lf 85772108734610) (lf 783709901133545496) (lf 85772108734610) (lf 85772108734610)) (node (lf 12953510041) (lf 131955757547606) (lf 12953510041) (lf 12953510041)) (node (lf 7315742795) (lf 8117315066942334484492) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 86441664369572614215221262) (lf 9150422815860589019164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 1099000914021089292) (lf 581699) (lf 581699)) (node (lf 68727597867109) (lf 9002902902068126203924) (lf 68727597867109) (lf 68727597867109)) (lf 3506545))) (node (node (node (lf 4764852231) (lf 1008911880586788928) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 864791188308672556) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 972888576562495562) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872510601273245884) (lf 1062942977796407338) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 13892722831) (lf 7084369458605781860368) (lf 13892722831) (lf 13892722831)) (node (lf 11215908652483279650832) (lf 9298167915131978907694) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1013431976714764448) (lf 747672311913824264) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 118754235842640) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 9150368770466037219352) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 9298167937122211463254) (lf 33539064487979) (lf 33539064487979)) (node (lf 13429788191944845590572) (lf 8707664920497642422284) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667)) (node (node (lf 2214830097) (lf 136349911810076) (lf 2214830097) (lf 2214830097)) (node (lf 14564253833) (lf 1098959680724262932) (lf 14564253833) (lf 14564253833)) (node (lf 16712130803) (lf 747687703466000420) (lf 16712130803) (lf 16712130803)) (lf 3416479))) (node (node (node (lf 22541666164743) (lf 6420151563962208682000) (lf 22541666164743) (lf 22541666164743)) (node (lf 24741897609229) (lf 12885426220) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950553) (lf 115455701016658) (lf 16711950553) (lf 16711950553)) (node (lf 1958111) (lf 9002956961756329164850) (lf 1958111) (lf 1958111))) (node (node (lf 79724123619464) (lf 9150512881256066826256) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548467) (lf 138550948364346) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 972852292208951304) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 1269787) (lf 8265123213309972791320) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 1004392885984198664) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943791) (lf 1062926485121794060) (lf 16040943791) (lf 16040943791)) (lf 3227993)) (node (node (lf 15100813457) (lf 95668786282536) (lf 15100813457) (lf 15100813457)) (node (lf 14832722061) (lf 1004400584578973734) (lf 14832722061) (lf 14832722061)) (node (lf 16712130805) (lf 8117414159328276348964) (lf 16712130805) (lf 16712130805)) (lf 837748700024881168))) (node (node (node (lf 2885787659) (lf 756683905188560912) (lf 2885787659) (lf 2885787659)) (node (lf 3154468903) (lf 16643981356) (lf 3154468903) (lf 3154468903)) (node (lf 68725987057755) (lf 134155384815720) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050817) (lf 8707773033276978577468) (lf 17249050817) (lf 17249050817))) (node (node (lf 14161207443) (lf 702645107706527768) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675118133396) (lf 9150666030031676768320) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6912794663) (lf 9002677717688710758412) (lf 6912794663) (lf 6912794663)) (lf 3178801)) (node (node (lf 33537050976269) (lf 981870486713892892) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 1099000913752653832) (lf 16980123837) (lf 16980123837)) (node (lf 17181843692) (lf 6936741465019331723284) (lf 17181843692) (lf 17181843692)) (lf 3342691)) (node (node (lf 10773348923200854310916) (lf 8043645199630836695080) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998051014) (lf 1004413779524010034) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599019) (lf 6936741474914936373286) (lf 16980599019) (lf 16980599019)) (lf 864780749122306076)))) (node (node (node (node (lf 1335435) (lf 136350381572140) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 9298167911833444024360) (lf 2751782921) (lf 2751782921)) (node (lf 133605361344659) (lf 972886377539240006) (lf 133605361344659) (lf 133605361344659)) (node (lf 141304224719069) (lf 9002812842170206535722) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86321394720907) (lf 1080943082922672144) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583834159) (lf 8265006131814288850990) (lf 7583834159) (lf 7583834159)) (node (lf 1843423) (lf 8117233999950018412552) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 972886378143219782) (lf 3227913) (lf 3227913))) (node (node (lf 5838921751) (lf 927825091356885016) (lf 5838921751) (lf 5838921751)) (node (lf 1581225) (lf 131956025983066) (lf 1581225) (lf 1581225)) (node (lf 16040960235) (lf 765688907835981836) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 1564833) (lf 8265006121918684200988) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 1004400583371014164) (lf 47834057990151) (lf 47834057990151)) (node (lf 1675405039932162148) (lf 990873288056635412) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 13825761358) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 1008906378532012076) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571222) (lf 1062972121162809418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138689183988937637950) (lf 846774593460338738) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7600842263877932630150) (lf 8264979093723850162192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 113261912113206) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 8117369107938839773192) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 1098999263142838352) (lf 3293461) (lf 3293461))) (node (node (lf 10268893333) (lf 113259898847256) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 9298239996915272777818) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980484331) (lf 846753701128798220) (lf 16980484331) (lf 16980484331)) (lf 3178833)) (node (node (lf 4362346521) (lf 783718697226567720) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 860290893927120932) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880279) (lf 6936741473815424745508) (lf 16577880279) (lf 16577880279)) (lf 3408255))) (node (node (node (lf 9740061028098481635332) (lf 8264825971336519286800) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 1080969471201902636) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278219) (lf 990910671653404760) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067577) (lf 8707854092572713254962) (lf 8658067577) (lf 8658067577))) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (node (lf 12013838485) (lf 113262583201856) (lf 12013838485) (lf 12013838485)) (node (lf 133056612319394) (lf 1098953083654373384) (lf 133056612319394) (lf 133056612319394)) (lf 3227941)) (node (node (lf 6107389979) (lf 9150666008041444212760) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 891787499385962504) (lf 35738221912093) (lf 35738221912093)) (node (lf 1974385) (lf 990868890815528972) (lf 1974385) (lf 1974385)) (lf 3375457)) (node (node (lf 319523) (lf 9297942731852075089960) (lf 319523) (lf 319523)) (node (lf 1941645) (lf 1004418176765280294) (lf 1941645) (lf 1941645)) (node (lf 16712114393) (lf 8707755005684329529380) (lf 16712114393) (lf 16712114393)) (lf 927831143100301328))) (node (node (node (lf 80396297311661228071944203) (lf 7084306408210998558736) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 1117010363385823276) (lf 96218744414351) (lf 96218744414351)) (node (lf 1567320846489067610) (lf 6051162634893771505672) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17248952545) (lf 103361072988220) (lf 17248952545) (lf 17248952545))) (node (node (lf 7748434236364146507923) (lf 8264843990133075312664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 123159127523406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15503777959) (lf 7305649320498383061004) (lf 15503777959) (lf 15503777959)) (lf 3277107)) (node (node (lf 85837127663781805736280076) (lf 1134992876326191132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 891789698409218060) (lf 532543) (lf 532543)) (node (lf 7852679219) (lf 801722102901522452) (lf 7852679219) (lf 7852679219)) (lf 3260777)) (node (node (lf 56628540203047) (lf 9298023796645367906344) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192783) (lf 1004423675128807474) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315707) (lf 7969840207837843128358) (lf 16846315707) (lf 16846315707)) (lf 783718705078321192)))) (node (node (node (node (lf 1409359877) (lf 11678277678) (lf 1409359877) (lf 1409359877)) (node (lf 7046766629) (lf 819750793317302316) (lf 7046766629) (lf 7046766629)) (node (lf 133055538421906) (lf 108858631249990) (lf 133055538421906) (lf 133055538421906)) (node (lf 139104664527069) (lf 7969840210036866383914) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85771571798154) (lf 7084333429808762830864) (lf 85771571798154) (lf 85771571798154)) (node (lf 7583670313) (lf 113261375242286) (lf 7583670313) (lf 7583670313)) (node (lf 1843297) (lf 6125057697579801018376) (lf 1843297) (lf 1843297)) (node (lf 3391755) (lf 972888576092667978) (lf 3391755) (lf 3391755))) (node (node (lf 12282159251) (lf 1008889885857513496) (lf 12282159251) (lf 12282159251)) (node (lf 2039977) (lf 136354475212896) (lf 2039977) (lf 2039977)) (node (lf 16040943787) (lf 9002776796880513089548) (lf 16040943787) (lf 16040943787)) (lf 3260743)) (node (node (lf 1826971) (lf 113260167282716) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 122605479264276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712114419) (lf 8117540251321749930004) (lf 16712114419) (lf 16712114419)) (lf 3424633))) (node (node (node (lf 13355835527) (lf 14630469667) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 864793387331960876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526963769431) (lf 122610042732624) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105567) (lf 9002902918560800620594) (lf 2105567) (lf 2105567))) (node (node (lf 44531361882121) (lf 8265006115321614434320) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 105565599039546) (lf 12282388627) (lf 12282388627)) (node (lf 876647) (lf 7453331357280361742344) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 990910672257384536) (lf 3490073) (lf 3490073))) (node (node (lf 10805780629) (lf 117657945423896) (lf 10805780629) (lf 10805780629)) (node (lf 7010609527555859234970) (lf 122608834625599) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7584211023) (lf 8707709956493916209164) (lf 7584211023) (lf 7584211023)) (lf 3293521)) (node (node (lf 10805813401) (lf 11274649640) (lf 10805813401) (lf 10805813401)) (node (lf 12175328513094792527882) (lf 122606553006116) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577650871) (lf 8707628904894762926116) (lf 16577650871) (lf 16577650871)) (lf 734172510832263184))) (node (node (node (lf 10268778631) (lf 6420169578360718196752) (lf 10268778631) (lf 10268778631)) (node (lf 4094009357) (lf 963883575726948396) (lf 4094009357) (lf 4094009357)) (node (lf 51133398212635) (lf 1062972122102333528) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034801) (lf 7453376421863937851452) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570207763) (lf 8855419019271705673744) (lf 5570207763) (lf 5570207763)) (node (lf 2007229) (lf 119859653066816) (lf 2007229) (lf 2007229)) (node (lf 7852630117) (lf 1098953083654569992) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 14698127515) (lf 92369446043676) (lf 14698127515) (lf 14698127515)) (node (lf 11658900736126696652828) (lf 122604673957896) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7584194641) (lf 9003074034455920082956) (lf 7584194641) (lf 7584194641)) (lf 3490145)) (node (node (lf 1368227) (lf 7084387486198430908456) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 1062972118746890278) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389615723) (lf 1062939679261327396) (lf 8389615723) (lf 8389615723)) (lf 1080943082922860560))) (node (node (node (lf 13624254603) (lf 8264898028930557345808) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 1117015860944044076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980353243) (lf 7305541231908302716936) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 972880880585080892) (lf 3162371) (lf 3162371))) (node (node (lf 10182728842672787832836) (lf 6862945483724127797272) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282290327) (lf 8043744299713359953998) (lf 12282290327) (lf 12282290327)) (node (lf 66528037642281) (lf 7969732107153134878732) (lf 66528037642281) (lf 66528037642281)) (lf 3506487)) (node (node (lf 6936696433977169445004) (lf 95667980976156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 122604942393356) (lf 1581247) (lf 1581247)) (node (lf 16846332147) (lf 9002812830075578630164) (lf 16846332147) (lf 16846332147)) (lf 3195245)) (node (node (lf 96218610196615) (lf 117659019165736) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271053890756686) (lf 1004413780195098684) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727732084797) (lf 9002857875967457067046) (lf 68727732084797) (lf 68727732084797)) (lf 1080956280485314600))))))
set_option maxRecDepth 524288 in
private def p24249 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a03bc7af00ed1e563d787ac8e0b1ebc38247698f6a1da234fc7b50d3d1d263da87488e631ed439847038f6a1c0a37dc7b50df51e263c487948ea71e243a947518f121d4239dc79b0e751ca63cd87288de31e6c37846a78f361a9a39cc7a90e711b463d386d08cff1e9c33f47438f4e1d0a31bc7bd0c6d1dbe3db86368edb1eec31b476b8f7218da3b4c7b30c6d13263b584c88ecf1da426447658ece1322368c76509911b3e3b784c88d9b1db4264418f8d9e063a365c6cd031d1b1e368818e8d431b2c0c7469f8d8e063a03bc69f00ed1a3e3508076801b1a3c006468b8d160032343c68700191a0e341800c8cff19fc006433586f20cd219bc379066d10ae249842a885b124c21643e7892a0f9a1f5c49507d50ef61c883bc87770e441dd441187261042253c48f094d3e0e0de8f82844f089c0f84f7b87023dea25ac49709693db60ef8f6c9eaf126c7ab4f6587023d9211ac51504693d460e68f509e8316247a04f0989c23c22793c38f1e4d3bde1c28ef684ff0e1413f4285870a0a1211dc1e1047508fe0f0823e847b078411e44638932118a1f8c49d07e10fbe24e83ee87eb12741fa430387060c0a1a3c381068d0d061c08340867f0e0419f420b83be082a106c1df041909060f08240840f077c103443b893610ea21cc49b087110de24d84369dc30e04770424383c2090a258c497096111ae24c846a88cf1264233446589321192234c49908d112be24b84ae895b125c25644b3892e12ca7bec44d1ef93d760f08f5c86e3070c1b84f9b8a9615b27ccc0d31f2f00f41044f9582623e4e3ad86bd8f421af2140c207041613c414046c98d92063a3a6c6ff0ec21d3237ec7a10df93b9677282b89f2302b47c7c1c701a53e360e1838c9f1707241c64f898d6e1e5a7c3c04509ee0ea27c2c0b30162006a7c1c48f0cce129a7c0c29d053e23027bfc385015a3bda7bec11d1e551b1638b86c49ef717cc1a044ab891e12aa64cc5470a8a135a3cfc7a10f3d31d66638c8902de32624cdc99b1ef605cc0ba8c749ef7325c0b78c869337324c63e8171198903d62c480f4931f2b144cd898f069625d2795c49b0b760e8c21c40f581ea10726b5c66b1e563da426b4ac5958a29641a68a489a1f35ac687816f1bf10d0e1c083429ef300e40354f77883e1064090844d08713dd6075841e9ee73da47b64f71802201aa7b7c49b092e114a7b6c03904153dae24c849b08313da627a84f10ca50ae60ed82b8958b0d441ab8ac49ecf03ac20e4f658be60d0a795c66b1e553d8e3bc869b8eaa1a6a1a2c38106893d861c085f306893d7e0ae81849ebb148c042824085070e141414f5b9eb634541258d3e9eb709841238d1c9db7097c76d4f598aa6153c26b44b58cee12d27abc11d086d08d60ec807504691ade3aa86b68d731c2c35c4ee389ee3b8a7aac67b09653d4e33d81d107193d4605680d086e30dc47a7c66f0719197632e83889e9b07341c64f4b80de3c5a776c4df1dd93d2624e849b07513d1e0e78f309e8719ec7a146f5825e040a06ac7a70de9033e06a8195019d3d1614982a9113d3d0e24b81d109693d0607a842085f30dec17c4f3f807e02d41d44f3d8882252279dc01b02b206a2375c7b50dd53ce60cb81a501991b063ac87af0d813cde2228ef49e6b17bc2f684d69e670734798c0ad01a507c60ee81f08413077c1044ee383be3b8a1f9c49d016a0fca797c7130ebf1d843af4f2d81ca006a795c5450ca5062605681cd0195061e0c3819103113ca626e81ec9e4f13bc019839e9e4b0154791c6d50d2b1ea434a4f218a9615aa78fc0bd011d3c763c086d69e37075411081ec8d771d243da86ba9e3308840f54f17803a02fc0474f158ab613ac29584c90efa1e9c3b24f138c061662784c1d5004a3c22788c55b1e1f143c2954037806e00d40bd833b03511e063cd878082f705ec064809e9e1b15742814f0b843e07aa344c6890f2a1662784c26903dd04f62ae852a826b04f409a81a89e0f06cc0c784a70d8e1ed43ab4f05820a3c0e36c86b58f121ad2780c17101293bfe08a85a70266173477ec6bf0ec21e8a77dc5490ad53be628e84d69def152c1414ef586f6044c2d482fb0b9a1bec3da879c9de73bcc12e825b19153bce63b8263194d15be03e809e8a63125c25a452d8a6212e429645698ad218f42b74ef18a1e14ba072c0e701ca06a2772c6f50f4e1e4236fcef10dbd0fce2aa83f28c5f0e14140462d8c5a18e431747258086006a003c00700063b92373c49d07e51a4634886e68e431d5439047198f4e1c92340c6810e313bc63d387708dd31e9c3744eef8e361c9a776c6050a5d3bae08e81a89dcf1dc43c88ee68e8f1a243a34ee9800e00043b9c4eb07391a1634287729dcf141426085908def1a2437b471b8d0a1c6a772c50f077d1cb639287a70ef909f61c2827c8d1b1a3439641258f4e1b7a091c121024a006a08dc123023e006a08cc11b0232006a1c6c37f07193b8e022820a9dc30d8c0e1838c8f571c0c3da87aa9dbf097412d82451a393b766f3826319fd37b66f682631a0d3b6e13182491c493b6646c88d5087e234276bc1930336061276ac195033a06120f5c1d503d53b4e320863902ba0d0a768c55f0ac23a22671c03d008206a2647ced1191e00740108ce2991f3b44647802518e93b4600f8023004e31da767c1bd0711) (q (ReplayFast.packedGroup 6 0x3ba2859c28b05422a62858c08f0d4b1a9434a8054a15f13ac28150ad87be2332855c56d01a2158406088cca1533bbc1df50a78b820caa846c23d211a08ea852c6fd0d41428e4db82951375428677e8130a13f01bc0474233804208ca84ecfe30a05426e35b81049fbf3f7c37f509981ba425e3a38f890de942462228b268e8f136c848471f8e8e1c7a7f2c4dd1fca08ca84ac44116693c8e79181eaa1271254053818e9e07037478150918aee4212847c4f7008a0832846c4cb001e083278ec4e103de3c74778508b8da61b6c36b87190d561e041df808f07f614aa844c4eb0735421e2ad852aa10b171c2cb4a3f86aa28fa841c6ff0d7e04c283cc381070a41e2840c381070a3f6283fc60504c22a1283ec4d9027941ee35386d6a0f301f411d4f0382063c0c119507789d600b41cf5075804e41ce0818f0303d9038e2bd80e3081d41c60f785970f121b62837c5770b2d1d363a6842ca0db0e0c1c2906b8072081a827c443209d41a61bc85e30ed1419e37d870ca0cb07840ef827ea0c7105421d50618ce2159a305c5e30c15417e33b8f4aa0bb073c25a50178376028480b84aaa0b702740e08184a0b33c8c0f64725835203bc392505782d217ec2335055815202ac00d4fb18cda3ec219ac1530bc60cd23b0c1d10ec1414e0e78530a06f16b408b82fa9dc30a0c7e3863d1dc13f761ae82311fb93f060568fc1206e3cca828c47502ed413e08a85a7085541366e9821d1991412e15b858d05dd412625590450e031c043b14fc1860a3f047a8807d03c202b40e69049071a18e431e82831e6600e47b6801b099609040b082c3068541267e08f5100fa02b41b08fc70482132c7b68f329e5b01f40f08f2ca08f11cc59046c18366055423886c1094d0cde0d98336a08b044c2d482faa087098c12e8d0299d737ac12d8d5a94f7110c586497782e605d4675496f92de29ec238897692df11bc23a896e9dbb3b7412e825b1aa93e4e0dc8f9291f311bc47c5041837204ca81fc5a70b9140f60898115146940ee089903881e705640bf40ef81e603bc0d450398cc206e42228f92a06f18bc13e90358aa60c5c1828f6ca0670dbc7a75031870205740d4502f82ba0d12816c6390ad940ae57d83f911b12c1e04e80ce919f233c59c88e907f22c22467c8cf07fa0fec58348cf91ca0fdc46750298aaa02d41fa5009822e4022813c07d204b147411f5023847e020403e80d0a007122431545eb82ba3d9219bc1530bd611c419b900302ed4086059820305053bfe2478441022a3bfc25541fb805607ea805c5552015407e13e81a1060540762908240a0371784305501982661afc37f501787d21cce399875ca02b049c21c411d823a10e2809c2ab054a2712808c7010c6d403e0ff8fc6a01b3e14141500b816a0a0a804c5ad05f1401e1f98f5d1e2540161e086390c7a11a40ce86e68f631ec40bb50038d861c1a800c6bd0d413ffe08e87ba8ecb1a143b24f13816a3c4a7feced5030a3ff40664fdb838a3f6a7fec05d1fe53fee0ce80d29ff33b8c1d94ff7832a0e323a4c7490eae12aa7fac2030592006a7a6c6791e993fce0ac815b00353fc60b081a89e9f07347a74fef82be06127f6c6ad0f0d3fae2db86529fd3070c7f3c67907193d7e0e18f5e9fcb14147f1c6850da93f863898fdf8ebe12aa7c5c66f1f153f760a985e3066d3f6e33b84b29fb3147411e4fd784b6345a775c49b1dd53f5633b8f009fa719e42b64fd18ed61d2c2164fcf813a3eea243c66d090d3f3624281c50ec13e4e2558f9302653f2e342877e9f9319b42418f4a9f8f09f4141854f04813f1629c85689f4f120c3368fa69e8b0e247a281329f8717ec2354fc180ce3cca7dfc11708593ef603181c701951ec636287b09f77019c0674fb9815e034a7dbc1570bd60cda7dac0651f1d3ece01c8208890f071424384b29f63120c2594faf82be11a27d6c19d01993eae27082691e123ea678e852e9f4f07442594fa5813a0342780c1c51e013e8e0b485fb08d13e861d083f09f3f0e841fa864908713e76056862e8d831b040bb4f81815a3ca2254cf2f09513dce0a981768e2f199c38b4f558d8605da7a5c1cf09653d1635f87129e53152c3174f138aaa18ba783c451039614c2780c48509653bfe34f87569df31a2c3664ee7831e1db2767c54907e935ae04f87bd801e01aa264c78909911eee1d084388f7311d425347b78a9609fa3dac1df1ad51ece2478f06806f003c01b428183be0a023d7c1df1ee51eb62218efe8f53136c77346f5803e1bd23d3c0231e011e860f08ef88f37137c789478d85363e023b9c2ab1e891d8624b8f548cbb0ddc32e475584ae3d2a39ac38f0ee508ce0ea8f2883cf07540f341d983b208ca254c48f09510e6e1c7839a873f0e3c1cf42fb86f60bea0fdc1d703f507e60eb81f8877f0e441df42f786f60bda13ac37d04e907b60ea81ec83d307540f441ef83aa07ba15dc1db05751c5e1bb8ece87130ddc1c4440f8726103a1cec38f073910361c9840c87d312541f446c78e2e1b1a38ac7170e291c0638b8700831f1d840c746c38ec21b0a385c7610e691afe3b086be801b1c2c00647098e161c22379c70b0de51b7638586dc8d5b1c2c356469d8e161a7237cc70b0df11a2e3aa868a8e7f1d5439f46ab8eaa1aaa347c78d0d1d1e2e3c6878a8e671e34399474b8f42) (ReplayFast.packedGroup 6 0x191c31f8497093a310c1eb8c6b0c4a15943018b2115fa0fdc592407380de18fc24b864b00e60ec462d85db0986110c346c441163d130e63780730762316c325863f0bb6130c61a8647092e126c1e483cb18c6310c63586250942180c59744c3875a130c61046878936127457944c380de126c24e8c4307be2bec2218af28733126424e83df08ae2682039cb8918de191c0d3863f03322d9c0398c35188603341e483cb017e318c63586250c06236a039c39916ce2e240d381991886033405f83df184201cc2618c630c9e18fc24b88d507ee0f4c2b288d68b97126c24c841b1ed600442668f48898711b422b84c318a101ce1d580728987318c5c48199033e43bc5d3818102e221921cccb671712069c0cc849d1886033405f88c681ff1ca4865407380de18fc24b849b0c96126462d85db00e642545954073892e126c24c8443212100ee01d8f4880df01cc1ea864f01fe149431f8565188601bc61a81a7092e066424e839915ee2c741ef83fb184243fc46a43998c9e03fc292863f0aca310c0378c3511e6069c0cc839907be0fdc1fc8c2121fe235a1ccc1a70332127457c83fd21ee231a039c39918a201cc63780ff0a4a01bc61a86470c7e1264631862508ae180c58d439980de30d424d849908363dac00884cd1e9230841cc910300e631bc07f852500de30d4323863f093a432c5c483d518c618943018afc8733126424d841b00223dac2668f49184201cc63790ef174e3d045fc80dd0aee076c07f84df00de30d4287839112721cac34687290f121b343cd839918c60f545c4807100461a1a039cae90b1a03fc292806f186a0e4449c8b470c9e18fc24b848d093a442c62d83b116ce44445d380df003e175c1d58c430aca3084214842707be00b487a872f0e4e1a7438d8053073a02e406180bb0986233c00685cb00e61e7c35050f5a216316c621806f186a0eac61083df01fe143c1dd90cb08ae43d45c45111828a23ca885c8f31272068c0cc843d084a30841d6910785ca053207fcc6b01fe0f5c5c44be987ee2c5a464c0bf07be23225e3c0890332067c24c80f902e2060422b89a881ff31ac07f83d318c503fe0378c3500e2441c5e38be9174e05c404986a90d6a03fa883c023174e2fa603790ef18a230d422b84970932127458a8af5188612841ef8c5b075630825e3cbe904b62f1a5f4c8f3063a07c207fc02302e2041a037d10718a201bc8778ba680df442c1e68b890046443c5f4806f093612648838c511e822fe406e82570792318c0b880930d521ad407f5107a20e0f345c45109892e12644d88b1b08e22c82883c8f3220e2e9c0869107174e0f2c63591090792318c888911305ce3022889c60902ea26c2888d107174e0f2c1e491090c8e18fc173862aa2132f1c01283cb18d609a4270910f17d201bc28891090d461ab435586e90f0e1b6c0ec852b052607aa887c499093a021429183c6a21300948838ba7079631ac134909f22122d9c05f8c42a21323cc49c81432212316a885c3cb18d5441e883910b01f202240d38199033e0ec45b383c90302310c066910d817e2192885c0f911e624e40d1819918b60534884c425075a3082883c1710792318a882c5fd0915440e1ef8c42a20312644a048f391e6193c31f8c430aca429a87fc3ad0199429e24b849d128624dc1fb894491eb028c052867e91e70f4c8538c63092e126447988f50332067c87f82e5030543fe16f90a7a14e2e9c6378c6311e60b7460486071291429e6378c63092e126447988f502d606640cf80f903060b3c16d836d17f22f1c06e8577004e138c07e86af0d6a1adc06a86d90f2e0ae40f6859705e2083c8534955893612647a048f398c6191c31f8199033e255487f862905ca060c47950ff8bfa0b3c31082dd05b62fe46378ba7178e03742bb84e3004e040c87ecf890b312556323863f12a318ac16f862491eb23d44aa894f08ea25424aac47108e62552479c497093225044a1847111e543ee29c85669627126c24c846f1615252e24d8b129273252c49c50f98936127457983f911a143ce327863f0acd2ba68768c50927324e424b849b21e629cc596829f0546282c1918ae8a1ef019406650f3a1e6310a87ac3d518c543ce24d8b0f093612741fb8af29297193c31f856c9273193c31f856d093a126c49c8497129625341fb8c429e473c8c02d50f181d61082877c49b093243aa876c5811ed543ae075841aa1d30bc415c4b7596f23e1c5ba50e79362439623789a8a1c715e42f182ba91f30da47b248f591ea23e447b4f0d84463c327d6c1911f59438626d9084a1bf0cb412050dd806607e2845c0710a1e422a0f7c26503dd436e08286b50d51436617e8342888f171c22341ef82de3c140f750d78b8e140286ac23f09960822869c4d9217a43467f181ea829302fc04a40e180e2023a036c39301c201b433f413b829204ec0d450cf89da00ac0fc50cb80e2432a866c4eb005a0e72865c50f077d3bbe2758eeea1930bf410541fb89da07ea370c1f905621bc437050c789c615dc0f682b901aa1b4a862c69f0e193ea67d481ec95ab424c3b64ad395a62b542388990a1871e243c146f985761be43674a4b86b6292a860c4d10b4942fe13481ea9ddf00b477750bd89d642ee2ad8502a17313ac85a50b780aa3d8c28150b58ac2140a777c3df0739001e1ef80071dde))) (q (ReplayFast.packedGroup 6 0x3c2a036c05300da0b9c1e9801d00de193c31f856705da0ca41d88b6a865301bc327863f0ace0ca4176442787622d3a194c01d0112069c0cc83b101a2109c5af42ed803a43bc1768329185a2d841d68c15000e30f2194c089034e066419480d1084e30fa194c7290332069c04480d109b2007400084970936143c2138b5f0aba098c1d6813d182613ac21283291659109e2ad868685db30dc5b58459188d0b9e036806f0c9e18fc32587a905da1634464856717920b9c2138c5f0bb6171c5918561188d109e61b807100de109c1d88089034e06645b580cb044602f443d4427841e08ac5b580bd084e42c2173c25f05ce302a464c3d300a520fe1ef872a85db014c03687a907a62f241768c728f5301bc327863f0a4a159c2ae826314d91ca62ae86cd8112069c0cc8c2b01a21a1e06088d68c030eb45dd45e7892e126436d86d70d561e04049852f02d64412251c4ed0056086c0fc445b89ba3c6222cd0ef18a60eb41d88c250d0e317a213c49b093a00b4015840b984a3e1c5ef44098a3a09021f0c4ed09d60e7e5d98f87177501b65ce806d173e0f7c5cf808900de193c0d3863f0332127485543298efa1dfc3408685073e10fc280406d973a014c0378b9b00da0ca41e98baa8653127424d8f8717260eb45a6802b043600742e58ba103ae01c41c8814309b2143c194877121762e7a194c67f08161b42036cb9b075a2d34044806f0c9e069c31f819909320f4c5cf80cd1756159405f855b11bd014e0448199033e0f840298ba5173a060403641438936127427684eb17263e1c5cd406d976201bc31f84970c9601b45d185db0b8e050c58f8471135d050e24c8b1880db01b45d08457173e02240d38199093212741d583b117362d3406688c880db01c41c8849b09323d045cb8f6b0836076c26680d700220ec47a48b4d17362e7c00e83df005a1a0c38d90cc80a70f8404481a70332127420490ef00a6050c19483ab0762033439483e10812014c22b8143065210f4044806f034e125c24d8199091a126424e8b1516162bd441f814512820ec41d581b9022a033409888d30d7a0fe4050875b1892304c5a18b5f0d4212ac1cb801d00a201b430087a8865343bc31f864b0932176c2138329092e2c7c2508c3c88532d841d68c14884f1264625832988ae2c620a1c40907c2014c8778143092e126c24c832918c223cc62a4329811201bc2e383291895050e2e083e280e70f7c57a405380de30ec02980730286171c61883e3828a3dba039d0ef185a2d0404481a70c7e125c24d8199091a192c24c849d0bb6051461583ab076230445ae80cd017e231c42a88d511a623441f181150bce116c2138072828702240d384970936066424e84291862114c58f8c2b028603348154429a1de10f425142d796ba0eb46084053a1de128c8778c2d187615d403784db0726117c16b86cd0e421a6c6158b410112069c24b849b0332123424c83b107562d740668c11003a02fc468802d219a10a421383e300a62354469845b08b201ca16bc1d503b62ef416b8bee88bf126c24e84ed09d62f4c7c38c1088bb117c22e8ee69273126c24e8bd91f0e3062479c457162a10fc585472f893612745f18f8718511b1e24d849921e1102603790ef189a30cc04481a703321274620840918b20ec41d580cd11e5130e5ed8f8718390f861f086c6894b147429d43e1a1da01bc1f084a3094a31646268409988201c41c8849b093a130c2048939183910266208089034e126c0cc8499093a3e1c1d68bdb019a2d940eb802b043643e400e80bf00aa234c34984090cfd130e6208089034e125c24d8199161a109460e83ad019a2ba45b244a5a1da02240d38497033212742528c4b187a128457b83df182a0eb40668ae916c11296044832988ae069c24b81990932127457a8b15065212841ef83f9183243fc4694329892e126458a849b161601bc24e8c3f084a10fc2208c13163244047c383ad17aa2d7c194821b1401128e04481a7092e126c0cc8c2d186230cc61584a1161a109460883ad019a2ba45ae43e1811243b40d3849709360664246849d07620eac066872f168230b46198c2b16ba304426180bf08b6116446a88c711a2128c25283e107c6109c2148ee68e5f02240d38199076203341d5849d0e5e3104479cb65165e3072397c089034e06641d880cd075643b424e84c308ae1ca661e8b61165e3052261c4c305da02240d381990762033424b8499093a2bd458a88d307f2096c5df46c7a1da02240cc819f09322e945ce81811742115c4d48b9d174a43b45d084570112125c24c817517322c5423a8b1b0c420f6a261c49914d101ce0dc86c70e5d01be039806f18c62684261406f80e60f54172806e8d0f10941ef86868d1b1ca424b849b0d1a2c42394c497093605f62228a7a80df2e243948c5b02fa30240378497093606640cf8ba702fe05bc4794b2f817e0f7c463417d80e605f463189a105d62e9a574c0bf11a9188e2128622934301cc8768c5100de125c24d872918b604bc5b383ad18421094621862389422c320bec07321da314403784970936126424e8623091605f41e48ba7188630d43948c5b025e2d9c1d68c21127310941ef8af291e7269c22089aa8e5f0f8425186368e5700cc277839c8e5301cc24b849b00de04a42eb845289870b945d3407380e60f546318c6f0c9e) (q (ReplayFast.packedGroup 6 0x2c7c24c8b19108a040c3b887770da21e241db859117a611bc1e48bda83d3126c24e839e828700ec4d4810309ba088411989af02861cbc20582eb03d2014c1eb88d083d315d401081e903da41cc36c8129025e1e2449c85970b823dba205c02109ba3c3412e877b0dba116a175c49b093a102a0a1c75503d208cc4d7803b1352008411084dd084210f416a81431e0607b409586d301aa1d0c1754421807626a411081e90042137449c812f20e508ce11990ed0e5d08ce24d84991e82050c210803b1352088411986d90f1200840f490c70daa1a1436980d50aee13745588103091a165c2cc8f030b8a170c82290e30dfa1dac2ac8502884343bc31b42eb8af60ae420790370b5a1d320f4c0df01ba10844d78589028500ee1d68c13075a00ec0f482e985c62eea0f4c3ad05d22ff42b0810309ba087c12c909d03d10ba61d6803b05d22eec08182eb0c6e104601384108843126c24c80d701be10844d743e181f21d5201dc72f00fe0eb401d42ed892e12743468b1f128e0194815407f893612642ba8577135e3d040a1403b85da2eec0ea8bd100721cbc26d803b099e1334265810309d2139c029863711a21b1c03f89af18220e4c368851517ca01f400d80d701d20f840a144e785da139c5dd44e98ee2087c26d8103076224e42e3850485db089c5e8403b80760bb40a143e1a21e30441c8807d01aa076c36882bb0a16437a01dc03b17a223241148fb307c213a45dd82e30e5e136c5e8857715d203543c89085076224e2274c3e109cf009c0818c130823137410f86c51fc607b21f0c1030c9e069c029806d11a22eec26e862f18260f5c88786c5184a30443ba825d0f023c42176c03b14f5050e24d849d1369040e27584ed092e126c0a18939076226a4081805300da18dc46883e1028a0f5c110802108a60bb42e089a0820713ac2768b2f0e5e13940a1893907562f4455884e909ce12dc260864f034e126c2468499003e2cfc1f08f1b0da61b6c36c80d50e861adc3c48ae9020626bc7a0841b1ed62fb406b80150022134415d820d065a0904317410381be103c08184110b2e166408a85c50bc23f4259fc4eb09da050c49c83ab167b2f4459bc22503e12cbe27584ed028624e425b85d721da0ec47b789af135204a406f801f02061ad436c8f1b05c60f82574c2f105fa2fb406e82b89563126c24e8b3f1f0e2cf20a1cab109d613b40a1872f0b8e10f4325863f0bb62ba4036863707c2251c18e8141140e08844d44ae9956213ac27681430e5e171c21e864b0c7e176c27280f9128e068c0cc814d063a0c241d68f6d17a12b4e11581f09563192c21e863f0286176c3464a7b97a208a401c90c8828713ac276814321da26ba53cc6950d61050e20384eb09da12dc26084e50346067c17182e505aa0b7c1f0814301ee009c06f8a7902061abc35a80d50db207b411089a9075a2f445f690e9119129e6013864f034e04bc4d483ad17a22ff40ef822900723ecc0f7801b11a201f431749b597da3e1c5e749af893612745eb8f87182926a624d849d16b23e1c5a849a189d612dc0f686d50d0a14242ad83ab182523ce110823291a3126c24e8b74919308a47b647a9824a1a4a3b3c21504422d421f0c49b093a0f823b2c07d047d0f8e2eb83e28eab0b9431b4729843e01ba31bc05316e218dc1eb8baa8d8b137410f90b48c6f014c5b88637079a2e7231bc06d1722075431b806f09ba014c5b88b9f0e52050c5d886c507221d9c3c0855b0a52180c1ea8ba480ff126424e807f078d1ca62878511173a443c5ca46378c6e14940298b7100de193c31f8497093212741ea8ba5079a2e7422b8565173e156c5818b3307be12845cd83ab1745109e3b2850280db109c1ea806c8d8b126c24c85750aee2e847a08b968d0f1dc4280442780a60b845b8432998e631a43048c0c80db0b8403642d9986e115c629406d974a01b45d582e31762180c323863f0c4a014c5b882d9065211c4213809d175601bc32781a70c7e159c2ae8a8511d60a2c14e8ab1143608941414427975601bc327863f0ace15744da4329975601bc327863f0932159c2ae8b3685b32eac037864f0c7e125c2b3855d167501b602982e116e201b417182d117622e545d28647033e2e5c1a382d905b62e6216cc6470c7e125c0cc819f09320d24303832f030618a4569406d8c8e067c28e807d048201b41a182d9065101b628e807d0482193c31f836900d90ca603e90250a3a191c31f86291f3614ea036c56d0a75014e02983cb00de0ca403684271746022432781a70c7e06641d88565173e2d34066855b017e235a213c0530792109a31bd0ed1741109e0368ba5065201b4037864f0c7e125c2b28637173d01b6194806d00a601bc327863f092e0b841e48bc5084e2f0c2b28bbf0c6f156c2f3c4a11639109e037910f176a144412b84d9177e421c3c286ab0eaa109a22fc6c50c6d116613786e0865301b45d582e117910bb624d849d09da13ac205413d85fa081a036c0530796014c887864f0c7e159c03782e70dae1e0436d86ab04b6009426e83c900da2fac194909e80db125c24c855d027a14b453e8a790a2211bc5f3405380de014c036802507a6096c17386db0d560bb461b8071011e0ca60608c4685db01bc26e802504b60b9c36a8685043e1574176845f0a050bb628780710bcd0b9e01284dd04b6) (ReplayFast.packedGroup 6 0x18f45ea4c5b9d5e15747584c598ac2157c6d24c519b3615746cc4c4b818233fa621c5a902263b9a61bcde5043236c261ac661037211142554c21923e10fc48d4c15888a110c5394c11924629fc2208a76981b26fc604c2ab112126de4db82930556221a5fec90f052623ea390d0690f391b9637287211e4d26de4378299136d2fe60de8bc697d74114833838897672ee4031892297432e845d98dea974315745d04bd3836e2f4a5f2c07d04f92f8e0e081cf12e12f7e7ca84aa97b72454156884c97af404c44c49bb93760a5c15489b6937726ec1498a2097ab120c3124bd3888a2f1a5e8c891055a293a5e7cf831e5e1c5a5e3c6671fc21c5a5decf6300a92ee652c8bb5855a226242ec85d05320a5c446485d94420ab4443409585562172048c5a90b99000e04a800301212ece2af8ddc97630a8414e89f294c70fe45314bab97562234154886e97570aac15689ba8f1702b413e475d8eba1e2c2b14ba7852a28a25d2ca19054627d25d0c5611bbd2e7e05681c101a52e7601584a30f531ea402a4b9b838205fa15dc0d505752e665cb829b15e20d744cc4b9794360d644f94b958aee037415d4b9389da140a5c8cb9104c2097c6824b9199ea098c6e94b8986ba258a4fbc9f706ba25725bac2d106852dc60e080ca96cf03741194b59854e295a5aac64506820d0c13c8083047d2d461c6819106852d1e5a38261048e38aa5a3ce79049638725a1c64520592d060dc8efe967f078c7fa4b3d9ed63dda3a4c5b70e912cbe26c90ba83df00940f74149803a0522589c4d91e192c0e1fc90169603410c67548c7836641423d7d06d0f5d1dde463877683d310fc0f44ae9804a42fa558c4d92179252e589894a94f7136478849b586fa424a4d7c471208d26a63308f3688b7008422d41fb843607ea4d3c5b720c50cd61aa8334934302bc7674939862e0dd2468c191033a0342464c259048a3872463c29105161fd2422c84505120a3c3fa48458ff60a1c40347778f860a1c3e3474d8aba270a3a4c4d50246006c1d284388e5f07047fe46cd8b7e405217cc5a905f11b1e03e80790c5d1b062b4868d87ae033a2f0c1c5095d172e0cd8193030100fe01f81a88b23164406280c11909164666780bd1a9116260e080ab035107e627681f88af70b4c16781828a9b153426b455988f60f0480284b30322065423486450dcd13a605083fb0a7e0faa273c07d0481102e31e86450c490f8e33485da8573073c06842338aee0ae20f4c66103721d248274073807606640cf807321da08cc0f48b851896014c07c83e30302014c62c81710c9e18fc24b849d178e26ac4cf8c31079630fc2b283f713590f8e327863f093a0f241e98c3118be15941f0c3e3187d07a6876803b0c9e18fc24e81e907c231341e483d3185a314c2b28c3d07c70f7c2ad8af887c30f8401d8425092e126c24e83e307a62bcc58690f3161e0fdc2ae8c4687c718dc11981e9093606640cf8b870302269c0b782df180d07a601d823303d210942368497093606640cf83e3134e060407c8053161a12845bf43e3884a125c24d840b08e22c320f4c46d046643b424b8199033e2e04029817101f206040f48c3c846743b401d83d507c60f34327863f093612741eb8565046631046268c3318ca0b662ad83df084a2c02119c64f0c7e159424b849d09ce0b642748c2d046630f2274c49b084a115c587855b1855139e205864f0c7e159424b849918a630f42ad84a11665102e24d8499084a2c2a1f1c3d5079a43b4039803b093212746188c591896115c1eb90f318be30fc2ad83df16050e6606f80dd17e50bae4ff843f140503360138f0503d901ce17183990076193c31f8497093a0f8c0168755003e01cc29284d90aca033485e855b0ef22be458e869b07f20152066c103081501ce3aa83e3003e0ec4171839921da01cc61e8bbf188e037c26e83d716fe07bc16f8c0280e703e401d81a70332067c03980cd09ce0f7c27483c903020f2c5c582eb18c913a6327863f092e2dec05f88d507ee15b436644e78206125c24e90cd15ee231c34080bf07fa1dc45b984dd0a0501ce24c849d07aa0f341eb8c65186e0b64039440b88162efa1f1c3b121da00ec24c849d16c20f8c0298b4b07ae0f541e690f316d62d945ae8b5f0ab60f7c22b8b0287c743b41d88b6100762d7c2738b6b21e6156c1f144e787ae0f4c1e58b4b16ca2f1c5ae43e396be069c24b8199093a2be458e83df07f22d7446b83cd01990e661718398873f439c4d54399873e0b7c876803b0332067c07c84e7043e2f041e683d5177a2efc5e2818307c60e62273c4e909ba088401390ed07622d8406f84e689d306640cf80f902fe069c5dc8b73076205bc5a780cd221a2efa273cb5503de2d2a210c6610d810f8e5e2817317710ede57c8b1d07f2235a1cfc3e30c6d0bae0b8910c846712842ad83df160907a625089aa828703742bb8ee50e8d01fe39086da8077050c0f4807f09b61cbc26c82eb00da00ec1eb823307a623441e58c1d182243b45e389ae80ff01fc0a18b3d03d101fe0a181e900fe0b8c3974233893a126c7c380f91352193c0d1863f092e06641d58939029a2f5409789430942429c5ed83d30ac901fe2e589af007626a4111839300fe171c1d5893880ff01fc2c6849d09363e1c31f864b04660eac2ed42338206141424e8afb092e)))) (q (q (ReplayFast.packedGroup 6 0x6e4562875b0dfa04a4332854f0aa615540f982251ec62f1c1a484fb1476439c08982f709d22f7c15b8a4901f20d3c17785a1150d13ee0dc8bc7069209e40f980ad0252153c86e904509d228b41a78a3d1226034a274c2c516a90f9e0dc8665091e2ee47e88f770b523fd422283f706f6044c5628be317be1d6c3ab81d70dca00ac00f879f0e621da427483e700aa02442e485730a261f2434984fd09f61b4287bc30718191a662b886989fc330540dc903d1f262f7c00f8055005200b40158fe0a1eb404c48c50f1862e3032874c7e309ad439e40b84d6a1bb3d644018be30fc5432640484d69eaf16b408b86450c921d2c37e90dc9dd71944324844d1eae3bac20a807b0e910b2e16583428d33227c3ad879f0eae111424785a721ce40fc2e687690d32136c2ff8688981b152c53689bf181a0aa45274c3783c2077c3c54a5fa19230da3d6c1b90cca15841fb8a650f5a297a873c1b9113e1d6c3a586bd088a169c08a842d207204c41cb801f00a930367e08c0ca1bf048c21c50c9843e432286ec42b2012101c15b858aa193084470450b38f8e135a606c54b18192f5e5eb8a82981b30345364e2b9c560a1c14489eaa14f0a3c51250a1a1662702515c899052a28aa6ccd0a11129278e4f18d98952f429c1458a96a17f02dc0d4447f88fe11a285ec065019d42ee4488291137d42d6040823e9dff11ac0cd843a93c709744f14e2b952a0a6c4e74bab822a3bfa4f1ce2b048a377a495c907050e24aa4ecc3590cb925861be89f9142a125432b9095060a0d844b089d91756278a390c5a90e420242480c5e30ed523f647e829b050e249a47ec8fd051224024eac9d505360a1c54d49d593aa0a244fa50b3944e0a3c52a4caf843e08446574e038bbe07dc37c4daf9b5e380a858c28f144d380e6ee82111c053e667d98f98a157178c76fd0850ed52eae05381ad1755310e0a98c429b5f087c10c8dae8f67054c08987b29b67088c10b821d1b65341676f8d04a14f22fc851c2891149213e427828910a112060af848108d1288e52682951445243e48782951229428652a909f852a289a510d0a10b91227e22286610955221e510909f110e0a6c143889e910f22341478886a13f28844378871051221da510d09f053a0a9c1488a20a13f428c150828b1395049e0938302a13b42140a986a0a12b0db47f45093843e359a496c92d050e24225fecbfd053e0a3447e509197ca3f1a831d06312c5421e18b8a12a10b044c35e879f0266088c048507b80a240ea839c317136d2e765ce8bdea0cf0124116488f87fa223a6e0cdc10492341a831c973053a21aa447c3f7111d3c365eb829f1e19283e2208a0ea0b3286414e88e88dcb1b947ca50518226197c81d90410ac21afc3d180909f4b07047d2504f88f612b2824c19108cd411e12c825f19fd1aee35d8132a08711d41ad8bce8ebb0fdc0dc875ca06f0ae41ec8f4a91f30af447c4ab5956a088c10f8ca29ee7066c181468382260be207dc0fb00aa1a54341446383660d447b9441d88d2118c0b1841c956b377410e8cd2916722cc1508ab48953199c2548716a0572bbc49a8aed1fbf19845f1c1b9174d2b1633284aa94ff13242cc496981f20adc17749138322071c0e0891312d229fc4ba8bf906923d845624913923e23bc5fc8349069a3d844894969838206440d5896917c628dc82286fb0e1a0e241a4834d1ec229124b4cbf909560d243ad8f610dfa41144b4834d14593d8e52a89150372245452a8a2f149a296433283f720912e9e82284451fbd2176635885d112e28a65d38a5693773d8c62c89bb14ae0a3c5145017a02e0a341518926a02f24d4144892c961f11045875015977a42ba3aec6650eba12aa809c44514dd3f86255875b0eae1bf439883eb1fc22992791c0211e45400680081309ffb03c40d44ff587ee40ea792c02108b600b47924efd82663bf42e44fe1a08a28c27e8ca4d055a223a7cac4ef21b93dde51782ad1111305660a8c109ec731644dd89c29e93009484f8f45a0f607aa3d8c1550f62406a79fc0210056231e82c805488bf123c22f88c69e6f3cdc7688e769e6f15742b08e789e5f0db47c64bab82a6178c6214b598dfa0be24acc3431f8d02564ac829f0129256642d82a512b126de5d889b71386225c1488a2896731e345d589c316b2225a598cf871e7e09f24abcb3912ae11045984f1b85460a9445d4f1985460a944614f118cc63bfa786c883054a2862785c2a5053e21ea782c88110f23c0e1fb887e98d731ac15182a5051a227a767c041041537964f98a1312c63b3c50d4ba5974a0a6c14f8aee9a0b37946824eff836e3d12773c03303f131be47482a115dd2ec663782a5051a0a7c438478d97621e3415182a510ed3b966ef826319f53b3e23a8bce98b33164151828d053e272a652cccf1645316662c89f30512274a104c0450411327e64f8219194934166df82491a092f960588be49d5f281414e88d68dbf13b425186df0a053796131824b19e52fae33181b717d536c61508ad907f22bb26cccddf049636e2675cbf91639109e2768426999f25142228b1c8e670a845768ad915de06ec05083f90cc20fac39984aa98df31bc4408287114d31be145829d13a531ae85988c10512229a62cc29b050e2a625d8cbb10f1a22025cec01f1739314662c8c5098c711142104bd58c8a) (q (ReplayFast.packedGroup 6 0x44c7fa83f7113e2e9c5ef802b0eb61d5c00f86fd055e1cc402a82f90dca0fac34980dd11e91d2e18b81d08e230c1c0e8c0630a96074232ec65d0e22152c0318f59062e1d2c3ee82a110611d2e15182a50fa5197632e8711986e3d6232ecf590a962ce4031863d03c2077c00b81dd04fa06541c6836d06de027c2168d048bbf07840ef81e3203d15ce1828b38812b025483142f79e1a41620e8cf0b1d5d018e0e8831f00c60bdc40044078636221a17bc31b03a30bdc20381d089fb0f5c2b4440780c60c7440042f78632074648c8a6f09fa07447ea840700c618f47e68a2905ee225a0e8c57309fa07447e480630a9915ce4b6863d0c8a018c0e884fd0bbe15142a681cf204615cc32e8375059e1be61a3819d206e15a232ec5470a92151452790c914e20d6c25a81ad149e289452e8a3314860ddc32e80a7092a044c0a990c48ae7018c40a454d949e289414a8890896b151432282c50a9905462d4811306fa195c0d686fb0d3e1da482282f902a2380a0e8c4fd1f4e13f40e885df096a15240318317060a15444b68a710cae06b45128a5d1466290c4df837d092a1eb225ac43d096913f648c8a6f080e13f42b98fc514f9160e2c18f6488171224205457389fa1d2c52785730bbf101c53645738c8a18f437c83490ae6177a37cc445179e11b42ef85a1081714e420545df8a8e151486444fd8e9613f420380630f9229f440790a10a9232645308fcf092a15c452a81b70cc60ddc5408a27101a204429e897106b60e2438887130e1a1bf43cf8307146e044c2d48beb05f226d4834876903ee05442ef86f90b1e144c2e447c98e9613f403187c91f9e20023e4c4450f9229c240ac307100326fc8538a4e8f93293c3d2d04312d915362a6834102ca08fa3a5c91914de1d2c53546a196b21a823a5c63d09fa07341c684070a7a0c143a59033062e15443d247ad8226029c84e47a5946629c42d4837b088a19840dc848f137e42144808a428e97111433081b9147240cc18b836d150a270c4b986f788ea42143ad84a68ddf068406845ff8a4a15a227ec06309fa1b8c2ff890f10991b8e5158a588bff17fc44845738b4215ca2ffc06309fa36640dc8887041e101c29e8a290a92288c05083f9113e1d5c39883eb0bfe1b8c14a8a4e8dc706e444f875b088a19844008a1f19322f8c34cc2af0dc917fe0318307110d01fe03f90768ae714e431345518c7a0d842a6854f83220e322a6c6450686078c1628c9889fb0c5c27e4513a1ea29aa27ec0632176289227dc1a101a513a6322863d200511862279052880f101c031842a880f018c18b8406885b145c29d442b944a0a5c5274407944a0a4c4df43e78aa21532031c54b00c629b217bc4851e950ade08c8f3a80c7303403182b70577019c7a342b7a1e22f42157c79f1eae163481f41e985b62dd2031c06314d5028e27380ce80c7303418f80a321e2303415781e9015a0aec15b806312462ecc7c74063815a10fc031891a857702b4606855507ee019c7c78916856f154c2a78c0d03d20adc15d82f7037a2b143ad80ad0cca303403383e71f1e248a1f3c79f0b5217242c68f571f1e246a17bc1e9015a303403383071f1e244215dcc0d03d202b40318914856f02b48748063838e018c06941e9981a153c2a9855517723f445ed81e906263ddc15b843f14a20ab444942b78b520fdc33282b7055a06f44498ac50eb61e7c7ab858d0b910ade1bd83f70cca123c322853d111a29440dd80a11606045c56283b50eb61d5c3a587690d3e10ac0a78461080e11ac52942afa1e230342a78553056e2f440568c3709ae0abc87a42b7814643c4606854f0aa615545e880ad186e135c15b83f7055e245a15bd0f101462f4460685530a9e30dc26b80ad0cca0abc48a81bd158a1d6c3ab879f06ee02b42a9854f186e135c157892300ce123c322863d0a7a2fe41a48307122216a43b485c90b1a17fc17b8924855f071c7758fbc83d342cc156880709ad028e051831f1819028e0dc81290cca43c42aa90f7014640f460a81e90ac20fdc3d68a4d1fa229945188049015a024406987a30f4a07043af86bf0e2a25ac7c1813102e61c5a0f4c1290146305487b903d21e206e4332848f181a083c2a785530aaa14f45628bdf0eb61d5c37e81e914b229dc51d90e706ee0ab45fc85ad201215c47f0876901ba0ccc15d869283d304a40518c1503722b143ad879f21ee40f433290f11f263034107854f0aa61554136853d03d202e461b8fe1055e1a4c1bb8bf9024a0adc5f184a301210ade0dc8a31146a1a6426b41e983722b143ad879f0dfa1d2c3ab866517be123c7bb83e706f62f8c2d4809105f207a481f842d0ed213f477380dd0aea1b8c3c486f721c61662051d0130aaa028c07dc3f714b9028e29e826d0aaa303410790f121ee108c1f380b903721994562875b0f3e028c53280a51461028e29e826d0aaa303410790f121ee108c1f38067056e1e2c0dc8ac50eae02b405c8665091e153c2a9864501f6296440c88151476439c1bb8bc702260d245ef8f93003e13a41628343029e057434f80a312e913a64c784e716e103ee29e826d0aaa303410790f121ee108c1f381b9158a1d6c3cf80b90cca28cc052c11320a22f8c5ce80908147029405180fa85ef189c31483d9019d0abe0948665055e28bc7b186ef20a2024409290ce856f) (ReplayFast.packedGroup 6 0xabc03386c08197018c0e88155050e032c502806302aa0c5c065828903a22b8a065c063014a032c25384b5212a275225ac4a71f9e0aba253c0cb0a92018c0aa8289055e0294253831715c9129e14389d512ca27f47a6903306c206b41828a1d13ce27747ee8153022626d43834015802a043a131c8c91b92091c6dc40cb9f8a032a0fbc1911ff5032e065806302aa0a1c13181f71faa163a13ac19d068d098e03180a502aa0a2415780cb1c563f3c4ca4151888a2b82065c2af0196018c0aa826302a20a1c18b8a0882a3417c7a6834908da06b403182870cae05441b0831713c1098e031815505122b9c03181550512029413a81ad055e032c82f846d0cae05440e785452046098c0318155051220ac64c42638dda2afa0a8cfdd02a617a438382631ea9032e03180a502aa0a240a880cb04eb15142a3834906a20d7441a8ac7096a135a065c2af02a2018c0aa8289014a2b840d685450a92018c14486450a7a1924330844515ae20ac57380a71932118c23a8abf094e1d6c3ab87590d7a1bac3ca8731058a2b7c0b48347045e1d940658275019e064c0f98049060641040898ab282ab07440528aa902aa0294555415582aa07dc7d3815503ee02947ea897f055e05540fb905d087a02940d685490a7a154418b8305151e0de45568a9f139e2a2432b85e3092a16a476f41559f8a02940aa8aaa82ef064c377415582aa0abc0528063152a0a6c37b89ce82ab0abc05280630cba2a9c82f846d08f62ab40d6865706ba2a5455289d902aa1c4c38786c30f2a1b940bb46ed8c8a18f416286f88cbb02945568063035a19842228475094e1d8c38a89d91529118e23a8fdd0bd21c1c13186c308c5182e427828b0542249a2f4c35d1fba1eac30542af814a0abc03185e905120a2c45d45e99146018c1508a948bcb14e45ea45798af222a41508a9a8af30a2c14488c2855f018c157828705160c5c43d42af862e029432e806283ef05448198063055e0a2c143874b0bca0544157837100c60a2c1438579060a111433081b9091e15242fe806305160a1c29e8551062e21e43e087c510e621d41188153022607da2f2c151014a40cc83941f78b520df405389b50dda1e8c3b68275012217242f285e903ee136c53f415180c60abc143853d02a21ccc2a487691e9a0c5c4b08a168ed3018c14582870e970c5c43f473382a2018c157828703a2421a0a8c063055e0a1c31e81511e5e163e18b895e8af30c5c42d4151888a06e403182af050e029431e8151039a0e3418b8361141219841438475094e1d5c3818fdd13c1054683985510a92018c14582870a7a0c140a883171109054622286610372123c1be8475094e1d6c3ab86fd0f3e1c0c7ee87cb0f9e22b445a85a90d06029c3b485c90af2163c0a840cb8ca2193c11f807d015206a4065811102670124099473188ea198421086e584c6406a157c0a500c60abc81983170cbb228c14e89ce855f0744052853d055e197437290950aa20c1418b8979130a26044ad897b06f616a432b848f0372111485546f79f9e25fa372c63d039a0e341b689828cbb02941828317154e2ab42228661035a11d4253875b139e421454442af83a20294031863d0cba1b9484a8317055d1b9679789828cbb0c14031853d035a41cc2a485510cba22945578aa115162a4432b85e3092a02841bd8c428cbb0c5c2228661035a197443888ab0dee227232ec29d13ae27344e389c908ea02841bd87b2855f217c14e895a83a3029403181d104070a341518a9483a3018c146829f062e273a052c0630a96029410181d1055e24d44a982a10536216415d890883a307443728fc90cb9127e00780b31f8d0746101854b00c61974372849f0a9618f40318203055e197437287310536414c15d843d08923d1c5cb8a0d00920742398c54b15c51b962a582af00c61b9415088d68dcb152c157820315c5197615780a50a962c7224fc2bb17490abe03180a504060a7c15182af15c20aec4f542af80c63c6c101cfc10e95074608a8f10814b152c0528945014a152c59182af014a074410180670a96018c50282c785362b8a101c1d10cba080c05680cf01320b1c06981910c8a127c16d822512b1127e05680cf01320b1c0698649093e191437282df0b1608b4067809909aa154c2aa827903fe1cc400d46e5858e064426a864506863f1c0ff801b0dca160407582ee8dcb064c0c886450c92162c17280f6858f135416382c5201e006a101c2af06560abc052844503a202b432e849f0c920b040698193060609e410180ad01a60704067854b09aa154c2aa86450c92026400d86e505be162c398c41516621c4622983b28dcb07c437285a105f11b96031842d0dca098412c82471b7d1b966f2904d04ba092c6db46999db63d6a17cc6450c7a189c1ec8628814b018c15182af15ca018c05282a3055e24c2052c0630546155415780a507ee2b5a052c1d104da02e4031829f05460be41578ab30372227c3ad879f088a199405242f9855e018c14f8307054627aa157cfc103a3152c03181d1055e0be418b8c6e85f30abc38881d1041e19742a580630e9622cc46b8661093e152c2aa826d0a7a0a840dd8db1126a40ac44f84450eb61a6439942af83a2018c15783171e310abe3328063054a0a8c38881d1041e19742aa826d0a7a1d2c42888af0fa222e43ea81b9088a))) (q (ReplayFast.packedGroup 6 0x1c9c38d892508020eac4868b56924b0ec42498b4920ee0eac5bb491187622444200847716b5244624a848f12222d2248dd0770756303a200c495091e1002489c74f18ba125424783b116d20eac611891312191d3e0738495091e1d3c223472d8e761c72200c0bf08010eee28783bb0e5a14a248bc4bf0a51243e24a848f07760ffc39c8726920f19c42d985da91ff243460b47a7921a1c7439d8495091e0ffa343c4eb121a171c3408686888f124c24784468e9f1d3c39d88fe8acb1254247855b07fe1cf43a9845088ef12542488564881b1244249857508191146248848f0c0611da073c0e7175e1254248890f16da241c39b874108a21c643568917171a02fc3d3856518711e9e1e483cb18ce31c43d3826903e22f2a48bc3d718e20eec1e68c3887771254248850f077511461078c6d121e2db43a086dd08a22f8411288f317951146636873f0ef21d0434e80e7175e243c5b6801f005613b402a8b2f017e114248ac0550d3a1d02489c71d0e7624460628400921f31b448387370d0224341d68c26921b12542499088920f241c636456580e20ef2073cc6d01ce30e42b28737120f125424788ff8ac20ffa2b2c49509221c641dd83bd0a1e01c4228cc7107ae2e32073c3c907961254247890707822bdc63888ff18da156c22888ff087a03e431a84950316063431880e71fb63c0449e867314422c22073c0eb021e039c23386390c8a159457c48ff895a23fc2f084af0c7203ac82449078922124c4868907095a23fc2f084af0c7603ac0c984371615241e48684950922124c483844915fd241e1e58c7118da156c4868491092611244838b28921b0f2c6388491091e31b42ad85691665242e33b84ac920f19dc77d46a18e761dd2254c01d00a9036e0de84a881b3036c06c80dd0d4116d61c185b50ca524161fe907a9203152c08048ff839612ba47ec3730c5923de6e0825b048a347a47acce3041923c633c8f9a91db16ec21c48c9867a40722bfc54b1dee15fc13f458789c641c2059c27f0c5e02cc10545858b0e1614329457f816209022bec57f0afa194a2d8c10b1f0916be2d885af09ad17362d384430b99231e2d987bb87421eec45ac1a107e922ce33b856c80b714b47f6800280b316cc21c400180b6000402c48af86ce40ba227c673089e12b2455c8ab13a6220414a89f2915b146c1e348ab91560ab414b88709157272c14c88769153419400d8f8500720a0a452c1df0509228e860853a913b160420c4893913a224c15682a114d9227644e88ba913f23a41508a82913b235c15188909127293c78d8ae2890b12142f0487994b23c64577487388a212ba42fc4cb0a75214628c853a820f01cc03741018ce215b2002c107000a0402427c02d0aba1364111901486ab264c55e835515b51bb60da86ec903b138457444618ce61182104c4f7041117ae09089a686d70dac2f5445d8922117240ccc11182a308238ac715163d1cce12a873284af2464535844114cd095612a825684cf20644e0425584d609541338cf284af095c67a82511a29095e1348256903326f44dc89c511f63fd44e14815827206a23e7ca151416110c483476d8f9e2c723a5c74b0c921db4052481195c226542388ade901b093c70e480199e2094c6d542c7853e0b1a3eac30b01491d2e1d8874a8fa31ab43c3852c8f9f2c3c4a247cb8f96242c21f89048f97111450747c99206281c2228a028f8b099468e44fb89ba00b43b4425784ae09ac6db44b5896a13ea3e0c70f14ad1ea6132824d1a111d2e3a580ce8947128c00e802b0f5103ee53680fb14d51ee66d98caf193d1d2e1eb874a8f670a4c154881c8f5b0bf4177421384263cfa3d5c28913991e562d08c988edb168c1f147698042231a361c1e30d851d2e1ea874a8ec7008402d4759804e3c7227dc4fb132d06c6772825d1a9e096c77240cb8362032a3a5c6450c7a254227dcac106a229520a8cae502a224c2065c4fb01951cce69f8e25049e374a387c70f12e60d2c4c6473180ce1a3225ac4b513160d2c4b84715962211044a3470f86ae0d3452344b586ae0d34522417d82fa12d44a141b7849e3d220d8c4fb036e06c447b4707818a406237cc657088a1ee237bcf2b09ad04ce0898ef5012207cc3d1813304591bbe2b0855f1d991bb60db81ad10c11b0e361801a889b11347ff41338d7e04ca375c56113511b9632286491dfd1b0e328864f01da3ff2075c0eb021d19764ab86c30cba254a361c44508862cb232ec43f129917fe2ff85610aba33522ffccd30abe33722f4c0af07e1163e2758b128aa3316c2b0855f1d8513ee0de84fa8a8b037433f44fb836606e447844b1839e12c2253c19309f507462768e00819724cc0d6899680f71944322864f0c7a074203cc07b00f206a2052c4a70196029403185450a960c643c64545894e032c0528319110d129e05280cb00ca129c7c883191375129e05284fd21790abe04181a8823b113408e41d19ed208320aac25d1c49032e18e80a580c60294065815503a22ff449641d180c602940658155062e405a0aac2af03a2018c06580a502aa23f47a6905f08da129c84a8361206624a42ff828711da23fc48686570bd1074603180a50196055449584a703a20aba25ac43f127d074633088fd1e9a42541b0903303a224a2253c92f050e242a0e8c28711da23fc231890c82ab) (q (ReplayFast.packedGroup 6 0x17a644b8a6314f9174e4fd83f9142515ae2d681150d763efa090c121086d159e2ce84d68acb1b1c04f455990f2227c78c8bb48a231f2c3e741d984960762173c6c51fc60b9a0ecc26f0a2207e400481d88a6314c410c821f1b6914c66f582111c1d14ae060816f000510de2d9843682cf19c40b344e586ce15ba267c2831dee10b2226c51d0899130e10c8d0288fb22fc21f88bc85231dcc148847c89230654141429185220a3c460447d914e0a9c54c447b8746048421b841509ad075633b81d488ef097c029446b83d624c2233c63b0c9215b2226c409047a020414144478d8e22a221ac0d5046510be0568282882702bc2b2440f8a3a139a093c5bf024d103605e8cca8063007401843ed83fa0a0a1e2c113214a1a0a1ddc4730f610ee61108f248743126c7f543978cd614e479043358cd643ea160c0a51fa50abe05682b90cee417c1ec856a846b16e4160830283d707ac42a823512060a7448c4235846a0c944a3423583d6215448c8235054a251211ac6790b8207520f7c3a10bd107ae48c81eb128a0a347e0892883d72464478867912520a1c481832503ab02942b641b7815a1e2c31781a90aa63b3a0b6c23b01020aba06fc4e1004a09a4372406d83c22292029c02302de024a017c02f178a014c5698b6480a700bc5e2806d003e103402480df00de040c620864f034e18fc0cc8499093a15b406985610446031446687db0fbe015446f86930d3a19fc3bd83b91626104c6194031817a213a017cc4100de0fb40188c1d075a2d9422d86d70f0200bc1e68c3314f60eea018c72900de00bc1e68c3307da0f5c6328c41000e434a017c729170e00bc61983cb18ca207436b8781221e2f9c28884e107da14ac2af8c40805f00bc26e806e805f2e1c03881b716ca0eb460e802507da07540f58053085e31a41e283ed004a07ac36c87890db61adc36987430dd201c41c781d5168a125c246849d01be1a2c0f79075020a16642c38033006200bc60381ad02da1a7c364818f0eae1c1437f86f9208a431c5fb833512aa08d46268be7081e0ce41cb8ac8885f1b6c1d68c1d071e014c06f868b0066041a0dbcb87004a0fb410e80bd036e30cc038808f081a1a920dbd10f17ce06dc270841387963192206c49b093a00ac01684c287db0fb412d8b8687db09741ddc3d718c9037e06f80dd07750f162bb857507772fdc4aa8c4c874f19e42b3418b870a154c3294167993215b2073c0e702ce062c24a849308922bca073c16701ce0f1423d83bb095e12b40c88673074e0f9e2c085a4878b062c47f43bb8cda11f425643a788ce18e42564167892a123c0c58af682c7059c0b1418d86ce061a0c5c18b07760e9c07390050c2e17542d2418b878a0e9c31e863b01ce163431a8491031606343188493091e0f9c59383a108ee11341fa843d129e02bc77e80c511b90f9e1d3866d078a17041dd85a501cd0f161d383c50922124c2478b270ce62caa1e2c3c5074e18f40738491091e2cd42e988c6878b0e9c22484768783073c25743bb87821ce41d380e70b0218f431d83a107750f060738581074e18f431c83c107de0fb437343bb8e9e0fd21d3c0e708260e9c2c083bb07421d421ddc40d0922123c1e08b14874f104c206848f086a0e9c42183e7078210ba1d3c413086a1034246848f10860f9c1d3846b0bea135c1e286e7034a0eec3294435881a1e9a209c687081b10342248531032606547cf440d8ab21ce21e1c1690bf60d0a1ddc643086a0fb2073c447116a039c827840d01ce22d422384950c720eec26784af0322064c23484671e56104c41b83c2899f22d423d80e688ef18f431d87ba874f133426783a708d5103624a849315e60eee07385591169039e23b88b5088e124c24780e709ca124c2478b0d0826210c23540e7888e11dc1dd80e7081a124c24783b309cb0e84586440d892a124c1d69029183e313c20687450e360e6c79384e517ba08a47d9416382c6006a1e1c3c309ad11ae1f383ef07ea0f140d088ed09ad0fb60ce83ed08d522d639c84470f4e22d41d088fe921b19b424184ac916b125424888b50326065421c864907ea2bd245ac5310c7618f421c88b511ff12542488af48f4f123c2488b148ea30fbc1f886490e9f068421d46e5a1163c222fcc1691f85111e2fc84470e9e1254248848f15ee210c58a83a1085e1b9420983e68e9f17e4343c493091e2c322fcc4490e7211242ac849509262bca217c3ef0dce10bc1d3819d08d617d62fa85f909ad15962a486e6888f111c1e084930aca12545794565888e0f042248477892a123c57b4447888e1ce2228c0af07e9111e248848f08922c52200c66b0ad50eee20083ab0775100623b855b0802039c24a848f07fe1cdc39e86810ea624342288c1a880311dc2ad890f0d0e11dc2ad87a68777039c23b855b092a123c1dd890f0aca111c343890d08021c72343c3c9181d111e26d8c570d0e306a200c73b07fd0eee07384770ab6125424783bb07fe111c39e43bb88022e0c1dd83d518ad0eee07384770ab6136c30183bb079a30ba200c401075a2d8a200c0e708ee156c200890f0e7a30bc3a984510792315a39cc49109262c2a223c751088d11de3a7891307ae0f2c4888b83185e11dc393871b0e7210045b183ad11fd244648887370d021c6448d84771249246e1d8849312362d6a488c3b11222) (ReplayFast.packedGroup 6 0x1f9a0a7c14f03c607840938f7b002e06f412a87c7108202d212ac0db1f92049a009c12701b619b4009414f81b63d4c0a741f5852a01b20a7c06d052a02e40f181e1024e3dec4128017013e053c40341bd9ea6036a0b4c1f500a205a41978caa82d301b40ef81e103ea014465440db81b60554123824507d50556036812700c605543e38f4f100e0a5c19a881282ab01b405c82950eee0c5c40340db824e01b406d8f4f062e1dda06dc2ab02aa203c0aa8169091e078c0f081271ef601b41be81df100e1fa443e81bd0cce054c6f78e1304e2036c0c78713071105a60aa81e303c2049c7bd880482ab078c0f081271ef605540b482f5104905a60f181e1024e3dec036825505161f320aac12702aa3d3c0f081dd02d20d446db812700da0a24146825d106209ce29c8e2484ab3d3c093416982aa01b40b4828d0fe505a60368f4d05121fba0aac1e1024e01b40ee8017013e09540a787bf05321fcc0aa853903ba07843e28dbe82ab049c0ee81e10a721cca0a7c3510fed049e00b82f308ba09cc05a816908da053c179806d024e417c0aa8231104d055626982f30a7611740ee81e102a9049e139816907d2049c1bb87ef08ea20ba1bbc2f305eb0a24036427388ba0bcc19682f3024e0946036828905161f4a0b4c14f05e6049c0368169051220920b4c45d05e601b40f082311c4209440b48e2484a307840ee82f308ba01b4118825d1b6d05a61ec87f6829f0bcc036828903c2117417981dd03be124c0a7825108ba0bcc0ee81e102d205560aa8db682d309bc036414f83c6078419f815d0112049c3f783e902d220b42398377104206440a783410c72177422e806d06fa077c1ec84b31c6a38846fc882f05ea09cc32d845e892711743fb82f288bb0fa4179812703c607841ac835d0aaa1dcc3f743e985e601b4093828910690bce1f482f303ba077c116806d00ce0a543e343eb80da07740ef81e11b6e09bc6d643e9824e201a1dac0e718010a3e1da828f106201b413687b2876b01b41368728851f0a3c03642f3824e0aae422806c824f078c0f08317076a049c179881b0cb20fa41a085dd05550fa61da82f3103619640938317100a178c155c06d0fea07d42a0837d03be0c6c18c88170fc613fc2d4904517ba4042093c06d076a0c5c093837705261fe2093c27d1e9a0aac03683b50a820c5c1be81e303be049c18782f30fea206c3f18805101619642f184930622205c2d3876b0f3e13fc2e642f385e60ed618b827d1e9a01b43ff828710250dde0f181df03c20d0419f86431ee509466f78dad04a237f2196c09d0fed0bce146806c855701b4411828d100509f618b811684eb070c7f741178eee01b205ac09f0fed01b640f87d9016a30dc3eb806d07f220e43ee40b58556207c05a81df03c230dc3db87c30fba0c5c3e982a30f8d02d605a80b90556207c0ef81e120ca1edc13e863d032a045c3fd838d03ba005c26981e11e5e0dbc04f87f50a76341208bc81f016a419432485df022e0c5c41041178fb202d418b81dd03be0c7418f87e51066419c81d40b58fb2207c13a82ad0169036e1798307100502d6196838700da20e405a80a10376077c0f0906504fa192429e8645033a06842ef88230cce0ddc38b80db17f21c4c236843d0e160fac1f48395076a10e42348847109216b408b845c84eb207c15681e303be078483287b704fa191413a882880db01b40ef81e10f6e20f23ecc809103e0aac3fe8839109630dc3ec82ad062e20ba41cc1df03c21eda155c81f03be07843db881f00da30dc15588390fae1f741fc883c9073077c0ee8dae8557207c61b880910960aac3ec47d79012207c03688390fae1f6241cc809103e01b41fe83fb107121063e987cd069a1efa3ebc3f70fad1fc642187f108e2210243ec87d0fd20d34402487d86960d5c3f64555900e20d41a98824816b204c418834b1051004e0098f0700d501b605a855500d9202640f90650c7a3c0440f8c3703be07843db827d032a005c7d8809f09a614ec0ee81e11a0a2022406c80d1a6d1fde0ee81e10d7a1bf667a82491b6d1af6122825b1a2905a60b487f68b9316a408986bd0dfa1e7c09886830b9203e48254879910621f421f887e906f0d0c19f85210ec91c0621b86710e0215b42c08c9888b3092c22c481d89da137410a8504900334dc73a81711b051fde0f181e10bf60d1a148c29111551f7e501895f13d6410c50447db8ce2176a3e7c6430c511f2e24a85428f531ea440047bb89b61b7a3d8c1b917bd150e2a18ad48f4f091412d8d188ee7057419f474f9cce39bc1ef8e78855f152c157436386c61d3a3abc30104151d46182820a8a9f19bc1b2854f1ec91d3e7698f8c837f06fc086818282b3056408581828e03112c48346f983721be438086828e8b3b8c8054619837e40c2307c6190c1e194a3a1cdd1043236b239ccdab043236f2261c7390422130a39ccd11043e33c2394c7ff0fee0a5c3fd459f8b3e135a28bc5170a32194a372c6e513751c1603c90be892312441c646e59672029421746c984ee3fc420442f785ee2f5a35dc35710d91a966258dda8d3f3d6426b851d0c5d1a2e461888305362262343c2a113d519764d68ae3163a410c59240979fe607040d480d1012e046a288c65d053e144233cc5170a3a3e7231ac21f1bc518c614d82a31425185e6e6825b1a71))))) (q (q (q (ReplayFast.packedGroup 6 0x2d82071c42501421c7c0714157813a2172050c4251e4d026e28e86210a75022e436886708de21a201dc03b034e022c037810705c606fa045c03b020e026c0ab803b01160b8c5e1408b8346055c0cc808b034e053401d80a1092e126c2d18042813707cc04d81a703ca08b20d3c03b0142193c0378107066a09f4152821501360c9403388928137026c24b8499034d0a9601d82e302ae43b424b849b17822efc3008623178509f601d82e30c9e028419a808b0c6e041c0378157092e126c24e82a5008601940348ed905d608545df84a104fa2bda175c49709360bac50342a5820630fc2088bc2837f07cc3b3821b169d022e07c808a834f257c50184711401055e01d83ab0c9e192c08381f309f2028424b849901361fc423686470c7e055c31585370b42135a0abc2df007503365f78bf107be2fb2045c755007718fc323846d0142189401d83d10a72069c0cc8499011629a458b82a501a2234a045c09b0c7e191c23680a10c4a14e401d849d07a203340d38497033211c457b8a6b011609f40ab408b834e125c0cc8b7f0116055e06888d4819b069c0cc89ad12da0a9406888648143026c06691088077026c23686470c7e125c24c80cd221218a429c80a1007626b44b682a306de204201dc6470c7e11b404d80cd221218a429c8525092e126c24c849d02ae11c40d98a6916162bd42838b170cca0a8c408836515960de40a9803b07ca2d044a0829f0646280201dc6650932126c585803b0f1e1d7c2558441087e25041938b188077126424e8af50a7e19943278563054a00ec14688d303e610bc55241578c8e18fc236809b019a44243148539092e2c74535849706de055a050c6470c7e11b404d80cd221218a429c8497014229ac1b78b1d02af0a8c57040cd8136125c24c80cd21ca26aa066c497093211d42398b14814314e405084710a0e30aa050c539013612744d6899f07ee30aa04dc0a105be06fc31b809b0142033400f802707620b6c5a740cd819a026c236819f033206fc0c080a102d60f5c1d8806f02ae1ad435b86d90f2e0b6c16782330f362f244798b6a82af04141678328819b026c050837308da067c0cc81bf0302027424b849d079a0eac61d8c49185214f41ef8af6813702841678419019a0c74184846d033e06640df8181013a045c04d848f01420d9c1b6815703460e6407b805f0035106631f864b0bb50e6632781a70936126420c841b099a1344008820b09ce0a1471543298936126406b841b073108ce2b885750aee3dac5f940cd81420b3c16d836d037e05ac24b849b008631845d18bc317ea138c01380dd020a0334357820f01aa0cac1788232837f0b740504157893229a40ab8a7106e602820abc49708de29aa050c4990a121504050811594e211bc53440a1833e11b40cc81830a120ca42a0894b1806416c2aa846f11b6127457e80a10376067c0df8949022a3cf40cc818301f2191c246857b09f60d0c3198acf02ae40022aac647033e126458d83530b4e2b2a2a0c3290aaa15046014555892e29aa2a0c5090b0215042368199033e060c323849706a616b422b8555159a443c45745ad8c8e125c0cf849915a2169e16983428b030ca42368199033e060c8778c3c865314242368199033e060c877905b092e14f41948c051642181c1728c548653067c236905b0a1214f424b849d15ee14240cf846d20b614f42a08199030a026c24b8499162a235422b827d0aaa0f4419486030c0e302a2aac19f08da06640c18bff0c0e0b9461d432988da193c24c849d07a20f1c83090c10651150624b8b208a7b127429e846f15fa0fe446d453d8932127446983f915e914262368199033e0614323863f07ae18aa283c499093a2fa457a44fb822a1ec220fc41f0b0217b431444d397d6044c0f990671e21093e3d48def1a16093c6d644b78a6a135a249c5370b5d0a56007808300d6051c40a427d87f20fec58e425188862eaa08bc11704fa0c5c12887c684fb09f4036828b052a201a247c1190299010e0be8714807f010c01f447f810a148c11f44638586006a22fc347035209dc7cb445d87f63c0a223c21f09ba00841f6c02d018a2ef485c43eba0ae0f3c2fc43e98ac20314000869d0ef60dde28484b70a0d072e0e58872865b0cb41228fd6865b36e41248cfa85e70bcc6f642b7870a1b1c15b809e85eb111c06842f384b609746af42998a960fb2139c5f108fd095603e88c88463039c5be41f581ce31120efc26d00da3e120b4c44520a1055632d8462824f14fc3ae4037a0f200da06dc22109f5005e7898b30802707840ee80db00da077c0aa82311b6e004c093825d04e5004e00981691025004e06d8017065a004a0efc1e303c2049c7bd806d03be1f34145880483bf078c0f081271ef62014009809d0fee036e00980db013a036c0098127091206f6468905a82d3004c093806d052e0dc4403414f815e1b9a06dc14f03ea036c415414f81b6053c3e9834b0f8d053e0f181e1024e3dec3e6814f03ea20920a7c0171fd2004a00bc013024e0dc400b40db824e0dc400940b5888a30d42e4875a802f005c0368295052e1f7200bc06d0fa60a64418401381b6049c7e48013029e005c05a87e88027049c06d8fc903c607840938f7b029e004c43e87ee8027053c3df81e303c2049c7bd87ed00da077c1828319062e004c3f587e102d2) (q (ReplayFast.packedGroup 6 0x32c41a28539043e031443a888510e221fc0aa885a893b097412c83ad039203247a680c7071a18f41fa849d08fe409c1648e6f1cf2399c29883df1da227ea24ec25d048a096471282631c4638641e88561043e386c1d4c3df13f507265d88fe71fd207246b5432786fe096c12e825900261af469f8d371a7a4094007808109160a545d88c7d1fce3f4c2238193014a15242a38d33064e0ea2245c1cd01a1104e12e824504b2104c245849d045a138c0fb84c91c4a332473c8e8900fa111c11d8e67106e13ee17e908e899308b412282590991138e2458413093a08b4122825910ba15a4264d02704c6388c65884471c3212ae183908e893b091412c888718b202e42ab8569204e098c7118cb1043e137401084471c3208246f7849b805613b485b448b8826091412c848b041e019c114885d0aae15a481383d104c6388c6f78e1b09ba13b428184998ee21a0441f83ad1c31122e1228259110e31641d685691342409c1e882631c46386470d821f0915104e12d825d04b21af469f8d371a7a409428e800f010608f420980cf18fa221c42e8447045a01ec699856d211e18e486c441384b2096c35e847f1a6a137410f85610826221c1148d0b09da140c24bc771091f1a0441f83ad1a6512360e380d0859300e4164448b87be112a209c25b04ba11fc0338c59075a104c225845f204e1d3a22fcd351a660f7c69b444b8f5627a2164c76500fa132c164823a88830f5c35e42cb81fe083203dc0130c8a3264165807a8593004c00d820d02c20b2441b4429a08e185a20dcd0319f6340467f84a10ac2101220ccf350c490e061c082c300f2006a208d055010e006a1f2c25b018200947a2802501c10f8604c801a850f0a6c1438a928007008c86d8002873317d4234436581de006a0b2c16502c2006a194c01d1e3d047e08f80f6864f112c38041098212077a191c1c7015a024a176ced10a050bae020803d01250ba61fb885685b3152437383f321690b5e04180928017002c22f403f801600fa14ac00b05290ade00582b6854b002c364426980161c12119c00b0a2d0876005861883db002c30740978016025a09dc00b027505b6005816c836f002c0db418b8016062a03cc00b00f106fe00585848353002c2be41a7801623d20d1c00b0b6904d60058134833f002c2c4417f80161c92083c00b1e5903be00580ee8207002c3da40ff80163da2072c00b0f5d00de005803681c7002c07240cd8016194a049c00b035101ce4818a03088227fa037c3df005a2454201403b897e0efa017c4c509820efc004839c801700ec01783d30206002c1d6803b005e0f541e480e300de306462f8b85186201cc1ef8bc321961c9c38d80930e562f62049c227001501be071803b005e0f2400583ad012601bc6148c3b07be0332037c0e30206024c005863f0c9601bc2ed85c705d9038e01d802f0792040c0498c49188e30ac61f84df0a1e03fc0718c3c82070ec400540ff80160eb4609842500de10f40498c490c7e126c32585c70bb62c42071c00b075a304c1c78955076208cc5f88c3f03b601bc08184c921c1037e1fe89f8819b002c24b849b093a2bcc57b8441087e24dc19082ec812700ec01790ed001612741d883ad07aa0f4c1e4806f020e43cc04980df019a306462f83e11861037e0058049085230b461e8c53107e0f7c07f871c819b002c01d802f21da0ec41d683d507a60f2403790f30126012406682d71826309406f82e8819b002c01d802f075a0f24083849b093a10940718af305aa0332049c49b093a2e145c58b7b16fe2e0416c8b7880e7317c6188b8501be30fa005c17f001601cc03783ab1776067c5b98b4f054a00c45e4400b834e0084039800b00de18dc0818221028a068c7b7400b833e01cc0d382a500162e2c1d5806f16f22dfc11088f31fc62ac2005c00b075601bc6128323188d002e010849709363c2413486db0d6e1aac0df816b0006024c00580fd0252014422985c100de040c7f241bf9e121b54342803b005e125c24c83c900de122c08182210bfa2cbc7d5850f1855069e0cf803b005e2d2c1e48b5d054a2dac06f8b5e834717047f24199843a1da2039c073187e05fc5e1803b005e067c5c28199079230c20ccc03b005e037c1e98c5e82fb1b5434290ae80e701cc0be8b6f033205fc5a785c100de041c40e82eb0ef506660d1849709360664883804282fb05fc5a781a3092e126c0cc864b0b1a06fc5a6814d004e010c0be87db0eda07b42bb8575034d07b60bf8b4f09c6161c2cb87990dba0a7c0f641bf82fe2d3c27190ef16c215d40df85970f320bae36e817f169e00ec01783d507a62d2c7848b6a837f00ec017858d0c8e18fc24b849b093205f416e832880e701cc0df817f0346125c24d81990086053418e82e505d62f34110806e837f163401d802f0c8e18fc24b8499037e0b741938329821a122c1e98626864f01cc24b849b008506fe03981a3092e126c0cc814d008501ce193817f007600bc039863705ca0ca45e64073863e0c84097817f0c7e192c03785db00e606fc481432987920f541e98c4918762e3c06f8c72864f18fc325858d0bb50c8e05f80da833f00ec1ea802e82ff0b8401d802f0c8e18fc17182db054a189c1ea8199007600bc24b819f093205fa152c03b07a600ba0bfc17f091509f611183ec834f126c24c8b531e82) (ReplayFast.packedGroup 6 0xf7c866872d080505ae12f8cfb018a340c111856104da0eac67f83d31a02106c25087410e7a1bcc3a982b306ae0d6423c4009839204a412f83ad19ee340c67d85611722340c2758cfb076233fc1e583d319f234041ef84a107fe1cdc39f86810e321de439a839b0012108c21283bf077a33f425c84550a0222741934129839204a46d68743007e402c67a8b911ba209b46e48561018209642518ca082530724127803f04ee33d45c8851d0512328400e80bd1ba2088c0098dc90ac20f4c1e58dcf07e6371c038806f1b8a13dc7c3869f075616dc6e6847b094210143a0869d0d5a00040468129025e05ac0878d608513072467a8b91007e37446e4856101820f2c1f98259875a0ec46e68dc907a60f2c6e780a90942233448588ca843b1b0c1a141c98392097412c821d1bfa00fc136825904ba3a2427684dd043e39e42b086c50dbe1dc466481251f2a0eb4733421d843a097412c82450392389401f82771d12137410f825b1a7e0a246648021199202e47448e790ad23e3c7a3856107da399c1ea8e8707563a042508ccf080a1a841bb42899d12087c2b48e790ac2019c502421d839215a40e4825904ba3a2473c856109ba087c1228e2504b634fc1ea856f1d0e08746648021018a0fb473383ab1d021784144421d9d0e39e41d88e810bc2179a074c013013e03a480641c987ae0722108c27700fa103c28e8385002600e400d816106860b3407684d7054a0804064809f043a01aa0e4c25904b634f469b84dd04b2096c0e48d0b042200fc16483cb1a6a342c276855704da140c36f8771091e31f20e4c1c9019e019c12c825b1a7a087c0e480cf007e0b2415783808393096412d8d3d039200fc13b81f30592152c2b68d371fa60ea43388677053208a463e825b04b2137410f802107da34cc06282c90aae0f4c1d58d3b0852128445f840511ca22c43a08beb0d3a1d8a1d4c25904b634f410f803f0592152c2b68d370cee0ea463e80c510f50ea610f8381807e0eb4814825904b634dc1e983cb076234ec22f8429094227e217cc01305f10b261eb82c8868b01f42078279015a0e1400980c905ea0584152811b01da3b3c7b2885e85930b2412d8259007e34f40678067043e34dc0678561075a40a44fd83cb08bd0be62678283014a3d642ce82f8835318540d442c987ae0b22074c0e903050b2612c825b1a7a072428e803f1a6e158429d83d3079634ec1f982c918fa0eb41d8845f08522434192c4a116090b2612c825b1a6e158422380c51a660eac214890d051312844714263814a10b4278856705f1072612c844080f706a426b403f8392098c03d8b910ad22e8416481f7007e091c1308dbf194e37ac6ef847f00fa08ec1118dd9106e0a241168c591e9e286c04e8b88851302e427d82d31bae359400f806e807f072416481f7094e098c03d85691722004c5db8dd30512092c6db807d047620dc27d822d18b2073401f83808593098c03d8ba10ad221745d8822d064a0c34052908f0512091c1308dbf194e377c6eb847f018a37641f790ac851301ec1318dd11942374c6e48dc5018a092c4278db7000e0a220e4c34504c601ec5c885691742072403380c9075a0e3431e84510896091c1308dbf1bbe375c23f82c91bb214c41d4444b875a098c03d8ba10ad22e446e98dc9049636dc23f82c901521d0c4fd41c984c601ec1a281c917210d1603d856905db31ac0338c58850f115c58b407b87ae01ea054cdc707be371203dc26304d201ec05480ce849f1bf4123825f19e502a603383ad050e07347a68f4f071a217c31c863d1f66122c468845101524094196824f068a158410c89e513f6286c1a982ec850f019c1d6826318b2268414382ed048e097c6798cfb19ee11fc1f8c3df19f10bb61318dc919ea371412483df1b6e0a2623f8dc6850f0a1c22542699ba2097c681407b87ae0fc4144807b045a104c4db407b85da097c12382631a060fc463b8223051201ec13443f185120bb413183f103930c5c0e443f186fe097c1238cf3204a020418b8294864f171c6834289910e083c42e82ed04be091c1318289045a0f5c03dcd0319e633ec63b90250a3a003c041823d00f615b431c834305fa0b4c16a908f191e341c67b84db07d90a261eb88870452083c176825f048e098c6818cf319f633c423f902519f202041d68cf707e200cc1ef883f0e461a440fc828b051222e2176c3d705da0c9c209cfd306c70c6c052432785da098c67a82491b6e147411e9025010602044438263049236dc23f8dc901820c9c1d6822d211e2d0c86c432784c637246e38dc507e20f7c45c828911410bb66358269862e2ec2131c41304ba0964176830d064e09a4116908f04c6409c6648e791d12111c7334263848a09641318e231962111c70c4269864e104c1768325014a0dfc00980670452018424b847f00fa15bc1d6823b00360d8c0e18ff307de03b4134449784ba091412c8e2504c6388c6f783d109da386c24c86c4864f104c176830d04b6096435e8d371a7a11fc69a8327045a31f484784471a650c9e1148d0b09da125c36242ed88260dfc12e8259064e127426480b9094e07dc0e68079012602ac271902721aa332473c8e89209a37f401084dd09da00ac5de82ec89c70974122825907ae3892264c49d1ea6091412c8bb10ad23f9c7f48fd3204e064432282631c46))) (q (ReplayFast.packedGroup 6 0x69618b81a4854b17d40b1846885330b7c17941a59126019c0d242718862162a108c673096506967998211034a3eea0fdc5cf0baa03320d2cf9d045a0c74004831f04aa07f40f981fb05760224004834903ee2e7c1e683d508d2069413482a30abe15844088ec684d32c8c4d68945163a318c58b41a5834a2acc572846b15c2065c5714263889a09fa12ccdbd0492340a10ec7a719fe09246dd41fb87ae3eec0fcc31711250726136806d070a090409181c882770e14317813b03af0cec041840883930cec04941a5854632940048349054633aa0cbc6eb1fbd060e308861b019905762e885d9019905561c28119064504a63a5842c820b065c0d280d2816f020405b40d993320d445614055a1fa0412004c00904c500fe4f289d312c6284c0aa8a1a8013002401f82e100aa03640c383d30d3103660e4831f014a015413f831701b213f463540d9813a00fa02ac31f014a002416882e1062e08ac01f81c900aa03640798c6b025215a2079cfad173503660098283201a0654079405580fa036402a815d04750366141819d032a0f540c1403f862e00fa054c2691a6d00fe01f856911260c7c052800904560b44171831d05c200fc10781c9085e07dc80b80a9043a2d1c0e480d91da2075c7128cb11ade388c71384df003e04bc1f68e1f075638620ebc24b04de3a2466487bb1d1903666f7824b1bf902a67dd805580fa20dc11d403f8012072415282d1063e0294157812904560b8c18e82e1041e075c2bc860b0dda00fc2ab81c907ae0f2c0fd8299076a0964054801f00560154349812501b2092413781f91a79036668a8e1b00e20362054c269015100fe29c803e84b336246b78d8d04de1eea0fdccad1bea37ec6b48dff003e136c1f68df307560a2412c8df683af0024115868c81b3075c015801f00aa1a4c34e877b01b238a470a83910a890366092801f0056075c27681f903f6140c1be8271097a036433f4129a04a11340418128855f1edc77b844d033a04a2152c1c900120c7c16880a50e6231ac141827f033a11347b284a4853332c41248c7c851332b46b4812f1bed0a1e1c783911cbd087619f821d05461c3a134c0c1017a3302131c1f10011098627a87568153031469b403f807e0a841458a9d06ba25f201fc03f015109662e383e8843b08741468258843b08744cc4259951a0d444be424f8cd2189a10ec35d06a22bc47b08ac284230c7c05241c9966e0022008c011115106ee08981bb088a1c1c822402f833a06540c14009801213f4017416b82d60a8414e89f113ea10fc4f6416b8d1621e414d847c81d308741ac8357136100fe1ac86ba805f00fc07480ad017200bc004809d03ee3d1c7da83d7079a0f5401781c9174205ac6508dc91ba2371c6e78223049e03ac108801f00de37141d585e71b99093e6e78dc7049e372a0b5c1c9174200bc1308ddf194e37ac6ec8de9044609640758211003e05cc03789b31bae12840b542599bd237646f0824f88ca0a1a10ecae706ba2652108c1c91aca09846b040e984b200bc0e480e904c2329c6ef80c51742235a0b5c3ab1bcd03a612c802f039232846e48dd3018a157c46b40a990c20d74462402f801200fc01780a90ad23dfc3db8ef7032a06742b7854b0d8e103c1ec80e91da615b2054c0a91f0203242b4854b0d8e22a41c2840f054a05840768129a05a0d0a054c5690a961b1c454809f07b215b431c821102d63ca2017c009007e004c0948be50152002401f8129005e09840e4826d043a377c6da83ad079a375c6ec824787be093a10ec03f001204a45f2809f07b20be40ca815903bd04a601782610012072401f8385002600e409480ad0192019c1d69029043a01f41a2801b1bbe375c07782991bb20f7c5d089fb05363f0456c421d807e04a40178261048e00240e480131b7e3e7433c8262825300e4004803f002604a42b7827704f209a2094c02f04c2091c0e481291b7d00be12c8569005d02a605680c900ba4244141801b02c2191410e402f839200bc6d682591ba6372401f826d1ba2157c26c821909da140c3b88125075a3e546e2402f839237440048013039209646e9824b1b6e01f401c801b007e09dc6e4855f070a136414480b9019203bc1d68dcb205237141c984eb0532371c054850f1076100c39b86810e3200bc368429980fa148c7ae83eb078d0a260048013039209646e9824b1b6e01f401c803f04f209dc04f826984521e3403581c3056d09661eb8008849f20fc391871d0d221cec7ca829d053e100a0b5c19502b104a61148039167201ac7c5830f10be082a004c1c9001200fc05680d10382033c24580670252152c1cb856d1efe240431c816b19ea093c4fb835706b2259a127c1c90012033c1d68cf719f633d401f9029015a03440e381c111a2122c127829b06560bf41a18f5d07e20d520b5c03f0252152c2b6863b0012240406783ad039202b406881c702ee0ae412f83b11b9a10e40214129807e00240678067075a40a402e81c904d202b406881c111a2122c127812919ea33ec67b8561173205ac1ab829b12c505ae67a801315b226641ef835119f22b0c04284631ec904a601f8009019e0eb481481c904d202b415c8b9104be37242b083b11b9a0f2c1e980a9064a373a004c1c90252097c67d800918ee03146818561172200fc0b58c7719f6340c67b83cb19f2) (q (ReplayFast.packedGroup 6 0x5fc01b80cb014a09fc317803d06de082c7e9885f016207c468240b18012032c1b68037014a18bc058817f0196027c1c281cd01a307dc0db40cb806e05fc136806d01961e343db8f29007a082c266816701a103fe3088102819700dc0bf826d00da0e1400480ad1f3a1e2c140864500823d6406580ff033e05e45b840ff8e960dd2065c1f7058a0d1a01bc0cb063200da065c00901960db401b4011801e0042065c00902fe00dc07f80cb044e3f041b0849f00d5032e01b831b0232032c0048299006e05fc0658119023a02941d382f7160203fc2e383b11db9047608c8f51006d046603e809f1f8200da07fc03701fe0624065817f03e215a45808ef30362088c08c40ff801203fc01b836d0add04662b080c5110103fe799803680e70b3c1814037806e032c2b4403782fe2ce401b80ad091a09b4036807d02aa01940fb403782fe2ce40568fa502fe2ce401b80cb04da01b41c281191eba1d2c07f9021023a3f2400480cf07b6184c30e81f100e603342df83b10a223b7208ecb3900121d2c7ae8fc9045e022412a8073023a058c139411d80120d2409a82a3053e277c4ae89ef066e047209ac009069204d414d8aeb13322bbc49a8c6315d904d60048349026903fe0bf8b39015a00dc00481190e960a0c7ae80cb070a04e406783db0072184c30e80fe8273002412a83d5065619a42d18624826b04d408e4119806e0da400440738cd2068a01bc17f167202b4004803700e60dd404e806516e101ce0e380ad023100de0bf8b39015a002401b8fa506e900de0bf8b39015a00dc31e828300120cec1c2807306160bfc33e81cf012501ce1c280370c7a002419e817f16720cac0ae82db0ce602b41418ee30c76032c0398b011dba06c40bb856108721db2039c0370c7a08dc0bf8b39015a0a0c7718009065619cc1c2833d02ba0ecc11c80cb02f6072416380730aa2281201bc17f167202b47d28009067a08e4136806d070a00dc15987d5019900de0048239067a09b4036838501a216bc066818b0b3e176c16d800906720cf411c826d00da16bc7ac858b02fe2ce409c8461006d04e61d880ce806f09e411b817f167202b4136806d070a002409c817b006e0d9209cc7b9034904d64848a1112c6318c50c41298a9609b403683850ce216bc066411d8c6227c207fc0ff0415032e15b80ca821306cc0d7887e81970024065836f06c2102405884cf04f2003c0bf8fd310be1d42065c51d02fe09b403683850012032c1b4861b0a7218442048b390252003c22680cd01fe0acc10540cb8012032c26780b108120ce413d817f015a1e3445981a102760eb41eb856d0c7619c427c830301a2133c08480ad0f1a09b403684b7034200240588409067209ec80583ad03ae0474806816b01ee105c0a5824681a305fc19540cb827600e413c827702fe0eb41eb800903ae09b40368385019612343c6856d061218ec31c8f6d099a0f4c1e58469167a04d4167829502720c3a065c17f027600e403580d104f215b4338863b0caa22cc09d827702fe0eb41eb80090a4a3e940bb837501960f4c1e58fa3076210e4021800906921f7c14d8ae715be265440883bb04b6378a068c13b007209e413b817f07ae0e14004885f16723db415c80d103820dd419e830b0cfa0984066413b80120b3c16e83d702fe033c3c6854b0ada22cc31d867102763bdc22687b9032a06841b38303065605340d2c43d0fbd04ee00481d704ee0f4c0bf80cf0f1a152c2b68639079611a433888b3001204ec0d2829b053a22ea0d2c00906921f24343887704e221fa09dc30902763fe20bfc1a50a963f4c0bf4345805a13ac77c417f834a15a40d2853902fd0c3e07b801a82ff0024187837504da01b40d2817f1e5216c40ca819d06890e2606080c518ee091463c4381956611ac5708fdf15c90c3e0d2830f0ad10d561618346868b0f5c193c3d303010c3e0d2817f0f6e0804794819d04da01b4004830f064b0b3c1a3430f8a3217dc26b417f834a0e5c0bf42f3874216ec26b417f834a23c40bf822b034a15a418f817f00d206942a588b3061e0c1c004806705e608a4226836703ae0b3c77b81a104da01b480680f7064a010c22980cb0162402c0248f9b0c76091c20b84b709f20e5419382a115ba2acc2b5846a864f219445d88d52086236a123c009069222b417c86a5075a096c123432584da01b40d2854b201a10542a5826d00da15b431d84b706470e8c27c430f85ba002217cc8bb04e22352179c4e5081d05fe00482db034a15a4117822d04ee002416e8317063e0c740bf836706e63d740eb840f16e208b40ff81fd040207cc0d2854b04da01b4004834911660f4c2b6900703020a9432a81ab061e22ec17c83890e1a1c0c1798855088a2362187c2a115c22b5c572846b15660fe47ef42f991760e24386870304e20bce46e8fb7116d09c65e788d308de236a0bfc1a50ad206942a588b3045a0804136806d04ee1a7c00482f903ae0bcc16f831d063e0c5c167838503a6024c138822d040209b403682770d3e002417c81d705be0b3c0d2854b070a0e5c2b683b3127218ec11b817f0b1509c6229843304e10be6308833d12710bce36081a4848f34346a38d43048e3522166c33b02f20dd2164cf5d07b506960d282b785b60022159c5bd0b72135a08cc26d00da0e1411b833b0232024a157c36d0ac9) (ReplayFast.packedGroup 6 0x15b432a8467168605fc01e820509ee04640bf805d168600240cf8111069215a40c4820f009205dc0208375057a0d1c23f83b107a623b40bc8a6f02163e8c4b781a28217293c5e78a6a808300240c4817f0706025c82a8513149e042c020846d179e42c207fc8b31fa6067c0c4817f041e054c08d820f1f663e042b4817f168619e407f81651eba00240cf805d070602b404b818903e20ec41e98513073204ee09d86351d7d046e02e83831f6602b404b85690cf23e0407f856d0caa3f4c02488b300120d241ba82370036046c005869f082e10542898a4f027629bc5e781a394aa247c1288a72833f083c15541538ad20174233817f033e0324063809902a5067e0bb88d1046a0c0c26b87a1057e146c208418b875e206452f403d870601cc0d0803d02ed0626185817f82fe02941078fd30655018e0048062830b17cc204417f8012018c080417b869a292a0bcc32b0d9a2062088cff3022105b66ca8ddb1d621d6474f416b85fa43541a3416789b604d20b2c343046e2cfa0b1cff3030905361d183a5054904ee09d8811029a0e7a0abc01307a61cba0aac2bd067d054e1c1811b0036024c0788302829b26bc8218b1a821f038c087413b96422c542378473135500f608d80970d8e0dd415e803c826b086c24d411d8d9a010a088c16506e903de26685a480eb145403a83df215220fa073c0e701ee261c1a9899c82070af418140ff8106090411f81610a9622a207bc34b06b22642073c35706ba0d4456340d18cd61d2c2b640cb86c21022058c11321064112030c32506e900fe3a4847b0bd500de33086571675002e16782dd01ed0026005803f001200dc2b489b6806f00242b48037001602c2004c00900c20dbc030803f001614e4635406180c200fc005831f080d01861eb800905be00dc005803f019602947e9888704520b6c2bc806106ce11341d8811c80c300241678037001600fc06580a51fa6221c0308069168622cc08b893903a603440b2834681a3032c29a8009001600fc0528fd3110e00dc2bc88b301a201a430584450ada1904024834908fe075c16c90b50126044481c8f1101fd032e01b800b007e2ec4058c31705d900fe01b800b001200fc2b482ed06de00dc00582ed063602c401b800b05da05dc0e6837f007e002416d8d0506c205b2058c03700160bb4033803f00ba019404c809d014a00dc1d6845100120b6c0058361060a08ec10380cb13c6039c058853104ba092c39c40b18162286450d89e513a6276c4b189fb0cae0de40a985e3022616a40d68542807f00fc18d80a50012040c01b80670c360dbc09a41398a6e0aca09ac00b0ada316208cd0270132027400d837502c20d52081c0a5007e3f4c005803700ce217c7d98009007e0e2c05281f100ca0d8422683b107ae0f4c258821d0f920464261821f043209246d5403f806e019c0058e2a807b0e0c0cd81a102ee025c8138102806f00dc2b4803d001600fc443831b006e002c01f803d0582221a08ec21d0232171c47b403d862e00f208cc259048a096c68d4103868e0dd201ec2b7006e14e4005803f006e0c7c05288b3001200f41eb8b43063e15e418e860b01a211140528307211e00240f983cb07a60fbc08c83671f5e423408180ff065904662bc860b01a2111400489391f46040c07f8380820700241a482a104e103fe06888bb05160fe454940d1952e0a84851403f8d8200de00580d1019e00fc1828036807f00fc00580d197620c5c01b40cb93c62e842af8561048a38ba01fc037063200dc0e6831b014a00240fb83cd06c2002c04c83d507ae08ec0a7876105b600dc18d800906da0d841b7837f0016278c18b807d0f7200fc05887c9051a157c2b089d1024e2732058cbfd121101f61758206808307040c04037801631ac62c8fbb0016055c0058c59063e0c74635803701123f240fb83cd04e6010201bc00b02ae002c63581f718b2002418f831d059e022401b8375068e18e42fd83d5001631ac7a58041801600241a4820304d100de0058c6b18b23eec01b800b001201f41b4823a806f002c62c8307001631ac62c8fbb001631640048037007b0b6c116403780161d942658009059a41e4635820d211e069c020819f039e0ecc21e800b04061972005c03d0a9600dc7e9800a806f15a401e400b81620c2401b803d02fe002c7c0854b002201aa058c3d702fe002c0f88037007a3e042a588b30f6e09b40368f6d099a059c1958f7d02d6052c10e403d816200f40588363006e002c058827f01a2089c0658009055e3412068c17f006e02c418280b281973e7481a878a8163002c01b817f070a2ce40568f9d0f160174052830b050100f61b78008801700f418280b10ad202c401e80090016152c136806d070a14cc335861105660332005c3d7006e02c479481a1032a067401e87b7040a152c0bf826d00da0e14004856d0c72002c1ba85b1064d002e15e800a816300f401b817f16721f547ce403d81620c640bf80370162032c136806d0f1a1edc794803d041613340b3800902fe02c401b80cb0f1a3ca43db803d04160b6c27a84cd070a034468280ff02fe002401b80b1019603443c687b71e5200f41058f7d0a9622cc0b5819d069207c41e983cb065a15b41c4863908d20be2068c0b1006e05fc06584fd0f19032e1c281c701a102ce42f842d016502c6065831b0012)))) (q (q (ReplayFast.packedGroup 6 0x3c00888931e86011e00485130b222242007c00f1ea6224a007c047001d00de2f4888f112a0fec530400f91260c1408181f90022003c21e8009012a037c06388cf0bd200dc27f865f036206b404881130261025617b8095156a26e44e088fb021202d2081c1f911260c1408189b6816b198405a40f98336068408f40ef8c5e2172063c18501de0ff40c2812101dd02c651c82ad145d003e007804783f207c201bc5e902a22132007c3d703f2224c0e18453087a149408b830507a60ec41d583cb04ea3d7c0c38ed51dae05640b18047035e03e47d0800f03e610ec20481230162058446780df006e031c46740b1816207ac5358a6f14da28cc482889082a30ff40a8407f80fe23ca08dc85f00b6068a063c1eb02363bd406341af9eea016c337841e8127024c0d741b5818a030464340b190de271447d89b9036a02c20f6c89514fa0ab452a41d794d628cc7ef8a6e82c305844068265049a345a0b0ccfb1b72094c6e440ed8c7603b20adcd3b017e3312043c15b010d057e2068d4080af04bc02b409381262002078d0eb02be0582072c0e51aa102de07880b706c9041e18f810680cf019c032801082631e8c3ce86bf0df604c44b4868283a703144cd409382e605d467440578126015a08dc11b076d034618680d08383352c05e8cd080e701cc19541b98b8e164a0d2c22d062a423a0c1c4ab041105de1168313211d05867b390eb099a0e620a8c1c112760fec4a941298b8e025a091c63b0f9d04861fb8862823f021c091410b82de355a04fc01302160cfc7ac809e820f0c8400840ef830a21a41fd89a281db190c324864d008103a6320856c81cb02f466b40a9815203040628c7c8103020416b40e390ca234c23988da81b3247c49188ef08422472064c1b90169031e55c8abb024e2ada04fc19d0509025e2cd84bb0b29024e53c800480d711cc46e405d815a42d202dc4d10a7500e67408e7f0ab639ca00ac0e914e2293c1ad896c8023016c18d8015002200f44dd8063085d004602d8011007201ac064805d0cea0c441c680e504aa04a202ec011007201ac06380c9007a016c4dd806305ea0174008803900d60324063906d0126038c01e89bb00c618bc36385d702ba232411382ee80bb004401c806b007a26ec03183d7018e032417a805b20da03bc090800908c205da02dc05d0762016c0088015018e0eb402480971e8600f40f8800900c60fd4133851314bd025e182805a80bb0ec402d8f43002200541d6805d001200f4366881907ae06da02ecfc120d5016e00a803d0dca41b40088015018e032402e803d07620eb402489bb00c60bd404980ef007a26ec03183d71f3a041c147800906561b3404b811f02c20f5402d83c102a21542049c0ed012500d638780d90f8100560c1801100d600d401c8f710f7a027c00a8ee10349072626e90d0838321641748852837b148428f81fa82a332940a882a90f9106be73a8d4b02de365a081c7452051032e6a9816f1b3d016e3e081ae80b318240ba805a802b018c45489b680230ec4008831b002a018c08180cb075a0a3c00489bb015a0ae402c817784ae06da02cc5b300b2437c0bb87bc8367190c31c85da823b29ac3d28a7080230ec40048015020607c403181b3002201ac7e080ad06560ae408e81b78aa229b20d9c009076226ec1828f4320d6144c52f8551138506c644483fd146d06be52b8a83124206bc53a40cb8f7a3dc44548290802b0054031810306160c6c59c89bb085e3db442f85a30cd200e413083b10bb500560f8801501963f04182906b00120ec47a1851314be26fa065c1f1019506164d2886b07f226ca065c015019606c206fcf050ba63c1422e80de81971ef4065851d060a3dc408190250812018c0d981b705de0b140c2885f037906163de80cb0cde061424841bd822e135a0dbc2d50a9e14ea0d9c2d3115218f43228b50836300541828103136e018c059862f06de19bc7fb41858cde1ef40c280e4802b0ec400a41af8cc60942094d06d007241ac0568280802b00540948139839e0f4c2574129802a040c1e9806b095a00e401a863d05060a4208dc4ff11b20fec57d401586560e0c08181290026005445181390c2a183403180cc802b07c4094801306560e0c0818183023604e43a581ed036223440de88f913763e7400a840882370cac081867d02360cac1c18103035d06c63d686e482530cac0818b390dca0c040d8874b025106c633e8383035f08cc29d418382062ce208ec3ad023904a61c1818302370c0437241038236119c5a185690a6a00f43de81af204a10242a581291dee3f4c0d08103065506be08d87b7034b00f40318fd3110d068e0bc869e833f002483e418b80120ad20c4c0090561042e2fb810a806f197c01b417f896e00f408b4179986e045a0b2c37d0f95055e1bd83c482a70024370413b84be14aa08dc03d1ef104660048a4f137e0a9c4484111993213e203ace2d1d2a381c75680751d4503c60408294812703c4049410b858a0d02070c0e11fda3c3a07fc02b09da1162068d08f0459006600c847a80830bcc066403d8d82019c00489bf0d82019406880630d8215a407f800911663f4c10781f108ce062401e804107ae13dc2b484cd0012062410781f1168605dc0ab83b107a60f2c4768513083a04ea020c4f90646062a01ec05d0ad203fc4598fd3033e) (q (ReplayFast.packedGroup 6 0x19481284091f82027c0c880d2814312941b480a281370284033809b070a010403281f7019e3ccc031840f0be600540ae809e8143010404d838500ce0054059409ba04e04ca020c067094a026c0f08041019e409c20781f70b063d62020c4a50b4618543068fc92102019428e81e10352033402087a109e61c42044c96d14e211d45354027801225b2010c021004e3252041c20f03e101260248113193901260928da7011233bc1eb8da90aba002404188971b4e0224677804907ae36a42ae82230012020c5d68015138502266d38089017a002402480831b3a033c2b08896810715a40418123193a088c6d340838246327401e80090106049443740839b4e00240918c9d007a155c03180831ace1374050845b1b1e1b543428d9d0ada031433b83771e4622541d584451b41020e1128123193a08b40418125818a3672041cda7024632742ab8d6d005613b40a9826d04de35c48128fd901060562091c12309fa33bc6d38ad31ace13746ce856907ca0f2c6c941239b4e2b4c84941138246083c08987710d02369c1d68d8f09d636745698d6705ce00cc6778ee907be0f346c941239b4e0eb46c784eb1b3a2b4c6b38009043e158417389c309fa33ba089cda7075a363c2758d9d15a61b146b34111817e059a074c19d032a060201dc7190d0200b41ef803b073902de088817e80d711d403540a5816e02941c2837f10b902de32880e8816b19dc7cd40a7800a3e2483740a580ce041202fc495022616a40b280a70666055a005c2290021001e0058dc3014a0094698800707ae3972003c0a50016370c72d84dd000e37c427682151c9a156c28187750f02002c6e180251a62396c726800914f6017a052c0071be2396c276800b1b8608547268033801207243624007800e39740198e4d018206aa003c0330016370c72d821f0012029471f8e4d0182434c698800700bd02967268033018a0eb465d40338016370c72d821f001200cc65d845b07721b5c71f86f11c9a15840c4826d030500ce11480a50016370c72d821f016a32ec0338033110102d60058dc31cb6087c004845b07721b5c71f86f1041239341368561031102960058dc31cb6087c004803d10de02941148cba814b00f42ab800b1b86396c10f800908b60ee436d86d70daa38fc34d86f10d0a0eac000818903160ddc2338e530fb609b422280a5116604c2050c4dd044205f422d40338ac23932005c1f105b638ec01981a319762fec0c2831d044a0c5c183831f0016018c726812310ba00242b680c50cd619dc426888d113622246cc86f912da0d3c769888a806700cc72d405f879a391a019c03319760b846bf801f1cba088c26c855d1c9a15a406281351be208940bc40339cb608ac008805f03ba397403281470296394c01982271be100ce1d68e3f09d6157426c8bfb0066086485787710dd21a0409280b5073a02847ca8e1707ba393c13680b683570f5c69841a3875a396c7268e3f09d606ac0088229045637c46e182e7034634c43b883d10d0220fc72341ab8012396c1d68e3f09d601a40a081f11afe370c013821f0392068e3628e4c830b08ac00a417980121d32059c179136e12942b980b282f30194008868c81471474051409f91f20caa005c00b00c6098a005c2db05a2002c04f4163815a058202ac57701ba0152099c0651f7604ca0b0c0650022034a099c011019d040e1148102801707c40b0822b05c20e1417182d1001604ca0b0c2250a3a3bdc2bf819d02b32d0c0f4413385c6032618e831f001d02760c281d11d2d006e33080c8802b0c7c7dd831702660054004801a806b00d40b084b480370b740328513013a035c00d414f819a0c0416540cb829e25dc065414f9b0a34e40b88e7c823f073c7dc411d80260f8c0d98493049d03ee7028cd50426377a06bc3d707aa18b200ac0cf002a035c167831f060e068c1eb8fc90e9618b41e7814f045a07cc01e800901f60024032811e802b035c167801501e70274079401b823a293a00ac0d7059e0c5c18f81a302b203640678099045a078c0ff801b0586401c06783d7002a002401e80fb0359056618b81339e8e036601e816281af002c01e831702c5002e06783d5019e0f5c0d182ef019e06bc11681ff0402129c0fb817906920c5c18f80990036002c0da85fd0c4a0da43a586551f3a3d7423490071e8e019401e800901ae0eac28981b681af00247a3803d01f6002411681ff02f2033c04c801b01ae022405680d303563d1c5cf820f00ca02e40ac80db0a262e842ff855d01b200845378133036106d606781af1e8e2e7c0fb8179007a0dd4030867d047209e40df84d68363079c78e86d31c8610d475441af8c8a09547ce416187ee05840d789890696264a0d7c35106ae2af20d6c0091e6e05620d1c317044a05ae01e816a833728fc52d418589d613bc70441638012058a0b5c00900c6293c536842f052e28920acc065007a248453e8a8317a6295a03dc5d5037a01ea032c0650632071c18e815882c710ac53640db9d2633546ef80db1d710586526896b069a2902076c0ed0875056601e8f31137505466a78d9b02de39e2098d09f1129048e00486e282430b74007411f83ae2462084c0090a99040e0a0801081ff302453640df8452060c1d940c7836a0702048c217012102d610c81d8812b05ac10340918aba03fa007c3d703f2) (ReplayFast.packedGroup 6 0x143c294877d0f0a1a0435b8eef1a460eac04880048097007400180070096002400f860509b615dc06e855b0a5a1df43c287870f06035435b873f0de61c243c48b9516ce03f4201840506be164c198812d0cce017c026400395a6009c00e82db05a2000c6908c7d1a7e34f469d80dd079234dc0048d3514f6015e3be87850d021adc77786f51a660eac69c400395a6009c00e82db05a2015c71c8cc901ba39e400480bf0005015e569801d05b60b4402b83c91c6a002402e80dd0005015e00e802315a60b6c16880571cee38dc6638e6d017e03740388001011a04bc3518e7f00760eac7324057800e137c00e802315a6009c16d82d100b201bc1d582870012012403b855b198238c47358e6103b603742bb805680ef15a405480cf01c222041118cbe80932b4c01382db05c601242b48f370152225a037c007003a008c569802705b60b441708cc31c6639cc01c80dd017e059c0008b37051101660038ad305b60b8c2e381f1063e012405488d880af143c03884eb001a1b3a029c60500a90146135850f00e23bb47f68052809b088c0c44007803a014400f802705b60b8c0268ecd1d1a001c6af83cd07aa3aac7658ebd018a088c2b0817300de3a741d58b371d8a38440158056800f009c171804d1d7a007416d802705c60134746816f1d9a0144168800701ba02fc000812f1d8a0eac74e8059166e384202cc02d017e086c25486970d4e04ea026c01d00a2007c171804d00b205bc03b8d5d09b235442ad8b371a26031409a4077803a013402c817300a2007c171807680b30074028801f004e0b6c1718e8b09b23cdc73d80c5026a2cdc6ff404d85c6013416d80591a823a2c26c801d00a2007c168800701ba2b4c73d815f000204bc74183ab04fa39a202cc2db05c6013474584d9003a014400f82d1000e037401383cd1e6e39c40048f0f21361e12026c01d00a2007c1718059009a01de1ea8ec91d6e031426c8561026a2cdc706404d804e15a403b805105c62b4c16d82e1017603cc05e8d510012013205ec26b112e02fc07240bb80ee01441718ad3019e21ac06280e480ef0b8c01386ef0aba3aea02cc60900b20b6c01382e308da18b42b486ef00122a1202cc2db004e0b8c236862d0c1215a475d80090aba2a12028c2e315a6335c1718ad319be009c670855b09b20b6c665801d00a23234011826b018201640708cdb07923332028c2e315a6337c0138ce10ab60b6c66583d501ae15a466d80090c122a12026c0c5112d012e06e855b0c0a007c26d80bb0186013407e812b00a2012c03b87710efa245c59740778aee03740ed860509b603545ca8b6706f20cbc198818f0d961bfc03b85290f061dfc3c486850b262e4c8224077898e143c347867e809b02ec2bb80dd03b6156c302801f09b61abc35986b10d6e03543c086850f2e2e54294859306f20ccc1978331097e131c287850d0b861714597876f009a01dc33f40b38ab61f440a440318062398a051c0a302e605bc6ac40a39a7e05c474340a18c0a15dc2cc87910f2603543c08b9506a214b2006c6b90d5a03f4006804b0119026671c816f1a5d025e7428ec90c0a3b1a049c09302e605c469e409382163a12048cd29025e31ea024c1050309007600e82e1004e366c0488ad3193636942b4822318a203141ea82e1003a2ea416d8d8b05c601246d1862d0c0e23ac0c28a1a81230b8400e802715a6326c67680bd001215a40678c51112d009e0f88ad305c6009c0c283d71e71009e56982db05c20f5c01383d3030d009e1e98009004e22440e98092803b0264170809105c60124004801d012e181426f80a119d1026656980a305c2007404c8c950182157c1e48059192d02862cc80a10f25028e04c809105c60b84024801d0c0a002429282db0792061c31680cf0146024c05e886c814702fc44d40978132024417182e100920074302800909be0b44262857719ca14bc3c287830d561e2404b80a31af2171c6be40a387620f246488d7b1aee05d40a440a18f02157c296409985c60b84024801d0c0a002404c85770146012426f80a11de1028e17182e10092002400e80990aee181426f85990f261e04296855f1b21026604882e305c2012400e86050012137c1688ce51aea143c038852f0f0a1e0c3bf86ab0f121a146be855d013213041948c910762435c6bc4099813235e41d88c911e2e35da048c3d50121028634487828123002417182e10092007430282db0a4a18b42b48c511509020e0048a70803b007416d82e101060f346c040838a1e0e4417182e100920b6c1688d730aee076c26f81f1041e08946b48d890aba109a00ec01d05b60b8467382e3009214946c48067076236146c185c70ab6041c2b480c111d1007617082db003a35bc6498ce703e202f41128d89012235a200ec2e305c2012416d8c9301060024673801d017a02847ae8d808143137c050408385c20b6c6498ce7003a0b8c0248009017a137c0418d8707923604050c0e10abe360a041c2db05c60b441e1852508da18b416d82e108da061c6498ce71b0602fc06780e2804300846b1801f1945000600e80fd0d621a540418000813f04bc002403f89a200fa04dc1631f3100fe26a803e8133136c0dc405984d60162020c4830ec2010202ec15b1ce9010644980670082026406740418136010425280a1023a420400a851d00ba))) (q (ReplayFast.packedGroup 6 0x3ca2019c06700220b9400a4025890a04e41e984ad0cda002e1e9800b0ec2013a005c00907a602240058024805f031c448402580220c5c084400b87ae002444880c70022083c0318009079600041d8806900160eb413f8263094a3e8c08085131d5a00bc75f8d53013a0094019404f87a6113c0ea81cb114621742528851001e046c0ce806080930454535400781d603d4003401180a2014c1498557009e0e1c008804880a700244df4051801229b4209804f823200f44dd802b84da00aa024c00901fd00be3528de3011601ac470847111cd0086026804f005e0f5c010402f80a20084310861f00a9008602984010012000402885a300ae0134244837306e20c742438513079a014c10785fd05aa0b941b5802f0dce00dc0b6845307620eac21180210096139c285804919aa377c75c807f1d2501260248ddd194637540cf8fcb0b1d015e244837300a20156172818680a70dcc2744051891223f4026805300a20dcc06440538cd6102c87d4051809a013e1b88b39072e221a026c067160d00ae008802b007a002453682a9137d00ae008806d009a013c0318f9d00120e1c0b581fd1466019410081f3123200f453682bb14d6065c0158a6e809f019c00a404d80220e1c06c401180120044027831b149d0046032846b00a23f040088443088a2a8c553867b009900467e08317139e00f455484ff0cbe0734032801120662ab402a8053154e3d4c08f830506c22a7c5448a8f092a14fc39040559f8240cc556803d1552149c5124053939e00f455484ff024e2a7c057816080a30024527404f95ca3f04555404d8892414a024c4e11f5101060248fc9022e01043ca833480833e9c7e48041009a3ec2020c049008218847e4848709060da47ae856f07b50106241866d009e010431585ef0be6139c164404f9f92120c7d3866d096601360ca804b80c603ba024c0490cda120c259819500963e9c7e4806310ba010431740498cda120c259819500963f2408b8fa70c5a189420c83690bde0134024885c809b090412a808507b5012e2f283348093154c317403b814a043a01cc0a5010100560528014806302940a7402b814a01ea014c0a502b9009e052807c8047029403c401f814a069a00ec0a50102090a006c0e712da05ec0cd400785de000616d802705c60004236862d000e00343038082801b009c16d8569000b3cdc001c00914d900060008003000a001c26d8ad3004e007416d83d51e6e331473a80c5003e04d459b8df8800b001c00184db00022b4c013801d07aa001475a8cd90ac2007c0628135166e382a002c2db05c6035c2ae80270ad241fc00340038002009c16d82e307aa035c2b48ec7012e3acc004855f150900060038ad3004e007416d82e10002000c63a8093003e001469e8e890792137c73b8e6d017e3a2479b800901c1001600e8007004e0b440b78d2d1ab6137c6a6855f0141000e000800715a6007416884db000600140b78605001a0f240118d2718f634942ad850f0a521df43c186810f123bbc69183ab025234a2011c01d000e136c2ae80a0801b05bc26d8d4b1a56156c05040058002000c00384db15a6007416d82d1000a348463e8d3b1a6e03741e4855b001234d402b8f0e800b001c5698027003a0b6c16882e100120124002800d198a0f2465f400d801a156c01184db022200a41e48076805338d46878029075600c2014c3b301963b8c1788142801b39d41e48e6a800b008c26d8029075600340158005213238c2015ccb319821d1c8618a7a8053143c1c884db005232cc6608cbd03b615dc78a402980e2143c1c8802309b600147188e6103b603742bb8344800b156c002400d9ce6330c01c8005817e0382001c00715a6009c00e82db05a20b840518099000634fc66483c9004605447378009017e01c404786a30d5200ec3c48e670e8e0eac7404003800e0b4416d801d004e026406e84db15a605bc6a78c8b003e09f46a283ab212e3552000c003000e2b4c013801d05a200140008d2d1912356c00f802880032b4c013801d05a2008c0068cdd1d723b1c72c80bf079203740008ea7025e01c4761808d07561a8c01d8e9a801b0074011800705a20144006802989be014a006ce550792390a002c003000e2b4c00e82d109b60014011800d0c0a09ac02880290166015472483c91c8100a602886050046136c02a8cb7079232d2006c01d00462b4c01382d1001a32e466a80dd21b604ec00e400d804e07d400e8023000e0b440148e4b1d6a076c06e83c91d420e44038800d0f321d1c75883ab1d2600b433f86a308ed00a600e8023004e0b4405f80291cae0f247228071011a1a8c354803b0d6a38f41d5809f1ca100a605f801d0046001c26d802701ba0004097802900560f2476083ab04fa3a62015cea5075609f47474029825a04ac06e81db0046136c1c88071001a02343bd86a301aa19fc5ca8b67005600a402783790662063c37f82fb208a16ac2824005800e136c5698027003a0b440028d2f1916353c00f827d1a8a0eac6aa85c7025e029a002c23115a60b4400283c91a56352c0258c86800b001c001860509b62b4c16880051906320463d855b0722143c0ed85770a521df43c186d10f1213ac3a38c7f07563212002c0070006181411884db003a0b4400f800500aa349a002c0070006181426d8ad3003a0b442ad804b1a4a) (q (ReplayFast.packedGroup 5 0x19c0088001045a00ac06f400382660f34033801103ee129c00980150006001c032803d0bae0eac16a845303de002c7b280050036000e7e48067039e000c069800900020c5c18280190f7226fa001c067019e003c0108f4b0c7218ec0e7821100ce07dc7a380d3015600040118003002a0c1c07b801e8007019c06980ab000e00240fb84a70006019401e832b013604f42658343003a00347688a6c8047019c253801300ca08b41958303057e0f82007c0211e9618e431d81cf0422019c0328001019e129c7a380d3004602ac007822d00e5003e033800f00ce07dc04a8374804b003c008402180ce0f54067401b800600f401a4019833a02b4013400b87ce430400540038032001c00180011741006600c84e103ca001c0018067007a02e400d802b0bfe00e40c18199005a3a4200dc0670065006600380670172079406d8eb909ba00640158182800700f40014019817203ea00bc0070ad1003e16f8014801703b4229400780220c7400583cb07ae001c007853500420f4c00d80e9010e005c2e58011168612047ea803d022e00bc11483ad076200a402180090061001e003800f0a6a08f4813800b0042006c1e9818c800f002c0108011001e00f41e58b43016a0f5c1e980071f5e03a477b8229005d002e007803d001614e4007c0370032004418b800e803300dc02083d30ec212941eb8007004a0ec401d81c50032060201dc041001500e62ae8002801b0554006402980521bda01bc0670d1900ce1168010805316dc01f401b87a6001a007c00f10b900660ce8fad0095003e0158011001e0c7c2ac400f801200ac00c8011063a0c1c0008029088a00cc448800f0692134c52b819702d207cc833400f80560024007801b03e6402c01b4033801202c4444402980122f6c4904019801207b200bc31f0021003e0dd801a800f005c0038141028a0eca003c0170066001c428842d05ba0b940078029020e0eca003c01700660f5c1e581170a6a2d0c233803b00720ec40818141016e0b4c16e82e50032162c21c800680730b4c01c403b9fb6002a01cc3b3028a119c5a1811700720b7400c80ed01d63ebc017c009009200ba01cc1450072114c64c85d70b160b74003c0f1000d00e60a2802908a500c602480748033064c0d08ed70075005e1d58025075a0b8400c84a510be10b44288039002e004411680d1034a011433e8030807300cc01c810d001500e601983ab0796045c00c84a507ae03e402d814d1eea10dc4518120803314d401983ab004a0eb41eb82e10796004411680191f0e0fcc06f4019822e08b427b84d708ce006401f8039030624040234039826e04fc0bb803903be) (ReplayFast.packedGroup 0 0x4418b80171126013400080670049000600883170006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24249 : (runProg 6 (evenMask 217) (s24249,get4 s24249 0) p24249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h86 h88 h90 h92 h98 h100 h102 h104 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4254 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z950,(R (R Z5293 u42 42) u106 106),Z950,Z950⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6507 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3189,Z7365,Z3189,Z3189⟩⟩,⟨⟨(R u65 Z232 65),Z4781,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z5414 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2383 102),Z6723,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3318,Z7725,Z3318,Z3318⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4926,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u92 Z1376 92),Z5825,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2668 u36 36),Z6913,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3579⟩,⟨⟨Z719,Z5098,Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6080,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2946 113),Z7120,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4426,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R Z5316 u86 86),Z986,Z986⟩,⟨(R Z2135 u97 97),(R Z6592 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3221,Z7440,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z309 15),Z4805,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1196 24),Z5484,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2465,Z6753,Z2465,Z2465⟩,⟨Z3366,(R Z7801 u104 104),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z551 79),(R Z4949 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z5849 u42 42) u106 106),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2744 113),Z6960,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),Z5167,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1796 100),Z6148,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u90 Z2998 90),Z7166,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4654 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R Z5355 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2249,(R Z6640 u104 104),Z2249,Z2249⟩,⟨(R u127 Z3252 127),(R Z7605 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4856,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1265 90),Z5659,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2515 49),(R Z6832 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z7844,Z3452,Z3452⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z5037 u42 42) u106 106),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1495,Z5922,Z1495,Z1495⟩,⟨(R u63 Z2815 63),Z6991,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3696⟩,⟨⟨(R u79 Z786 79),(R Z5204 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),Z6212,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3071,Z7201,Z3071,Z3071⟩,Z3981⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4757,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 Z1091 24),(R Z5393 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2315,Z6688,Z2315,Z2315⟩,⟨(R u63 Z3270 63),(R Z7698 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4897,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z5734 u42 42) u106 106),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u49 Z2548 49),Z6883,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3501⟩,⟨⟨(R u79 Z656 79),Z5069,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),Z6008,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u24 Z2878 24),Z7042,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5251 u42 42) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1983,Z6291,Z1983,Z1983⟩,⟨(R u63 Z3127 63),Z7281,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4286 u42 42) u86 86) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R (R Z5297 u42 42) u106 106),Z966,Z966⟩,⟨Z2096,(R Z6524 u116 116),Z2096,Z2096⟩,⟨Z3197,(R Z7389 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z247,(R Z4786 u86 86),Z247,Z247⟩,⟨(R u24 Z1184 24),(R (R Z5436 u42 42) u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u102 Z2394 102),(R Z6728 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3324,(R Z7730 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u90 Z488 90),Z4934,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5835,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R Z2673 u36 36),Z6917,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3604⟩,⟨⟨Z723,Z5130,Z723,Z723⟩,⟨(R Z1629 u28 28),(R Z6092 u116 116),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2958 113),(R Z7125 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4502,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1004 92),(R Z5324 u86 86),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2204,Z6600,Z2204,Z2204⟩,⟨Z3226,(R Z7465 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z328 79),Z4811,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1200 24),(R (R Z5491 u42 42) u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2478,Z6764,Z2478,Z2478⟩,⟨Z3376,(R Z7816 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z565,(R (R Z4959 u42 42) u106 106),Z565,Z565⟩,⟨(R u92 Z1440 92),Z5854,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2774 u38 38),Z6966,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3665⟩,⟨⟨(R u79 Z757 79),(R (R Z5173 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1817 u97 97),Z6162,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z3025 63),Z7172,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4698,Z141,Z141⟩,⟨(R u24 Z1079 24),(R Z5361 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u100 Z2273 100),(R Z6652 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3257 127),(R Z7614 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z390,Z4878,Z390,Z390⟩,⟨Z1273,Z5683,Z1273,Z1273⟩,⟨(R u49 Z2524 49),Z6837,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7850 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z5041 u42 42) u106 106),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1500,Z5955,Z1500,Z1500⟩,⟨(R u127 Z2840 127),(R Z7017 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩,⟨⟨(R u79 Z790 79),Z5210,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z6228,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R Z3094 u28 28),(R Z7241 u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R Z3987 u86 86)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4764,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1095,(R (R (R Z5398 u42 42) u86 86) u106 106),Z1095,Z1095⟩,⟨Z2345,Z6700,Z2345,Z2345⟩,⟨(R u127 Z3291 127),Z7704,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4901,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1332 90),Z5739,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u49 Z2596 49),(R Z6894 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3517⟩,⟨⟨(R u79 Z660 79),(R Z5075 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1533 90),Z6023,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7057,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3769⟩,⟨⟨(R Z886 u26 26),Z5260,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2001,(R Z6340 u116 116),Z2001,Z2001⟩,⟨(R u63 Z3139 63),Z7288,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4299 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z971 24),Z5304,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2108 u42 42),Z6572,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3212,Z7397,Z3212,Z3212⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4792 u42 42) u86 86) u106 106),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1188 24),Z5450,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6735,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R (R Z7779 u104 104) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z512,(R Z4939 u86 86),Z512,Z512⟩,⟨(R u92 Z1427 92),(R (R Z5841 u42 42) u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2707 49),(R Z6929 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨(R u79 Z742 79),Z5137,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2986 u42 42),(R Z7145 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4542,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,(R Z5344 u86 86),Z1025,Z1025⟩,⟨Z2219,Z6612,Z2219,Z2219⟩,⟨(R u63 Z3235 63),(R Z7581 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4834,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1205 24),Z5507,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2503,Z6782,Z2503,Z2503⟩,⟨Z3413,(R Z7825 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z5005 u42 42) u106 106),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1453,Z5860,Z1453,Z1453⟩,⟨(R Z2779 u38 38),Z6970,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3680⟩,⟨⟨(R u15 Z761 15),(R (R Z5177 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z6168,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R u127 Z3049 127),Z7183,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3879⟩⟩,⟨⟨⟨Z158,Z4740,Z158,Z158⟩,⟨Z1083,(R Z5367 u86 86),Z1083,Z1083⟩,⟨(R u100 Z2286 100),(R Z6664 u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3261 127),Z7625,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4883 u42 42) u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5698,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u113 Z2534 113),(R Z6865 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R u15 Z619 15),Z5050,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1508,Z5968,Z1508,Z1508⟩,⟨(R u127 Z2849 127),(R Z7021 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3729⟩,⟨⟨(R u79 Z794 79),Z5218,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1960 102),Z6260,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u92 Z3107 92),(R Z7245 u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z4005⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4769,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1135 24),(R (R (R Z5402 u42 42) u86 86) u106 106),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2352,Z6711,Z2352,Z2352⟩,⟨(R u127 Z3295 127),Z7711,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4910,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5751,Z1341,Z1341⟩,⟨(R u113 Z2633 113),Z6901,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3547⟩,⟨⟨Z689,(R Z5084 u86 86),Z689,Z689⟩,⟨Z1542,Z6032,Z1542,Z1542⟩,⟨Z2912,Z7081,Z2912,Z2912⟩,Z3793⟩,⟨⟨(R (R (R Z913 u66 66) u86 86) u114 114),Z5264,(R (R (R Z913 u66 66) u86 86) u114 114),(R (R (R Z913 u66 66) u86 86) u114 114)⟩,⟨(R Z2025 u104 104),(R Z6424 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3153 127),Z7331,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4162 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4307 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z977 24),Z5310,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6584,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3217,Z7435,Z3217,Z3217⟩⟩,⟨⟨(R u102 Z277 102),(R Z4797 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1192 24),Z5461,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6745 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3355,Z7792,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4945 u42 42) u86 86) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z5845 u42 42) u106 106),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2731 113),Z6941,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩,⟨⟨(R u79 Z746 79),Z5145,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1785,Z6128,Z1785,Z1785⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7155 u104 104) u116 116),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4634,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R Z5349 u86 86),Z1064,Z1064⟩,⟨Z2240,Z6627,Z2240,Z2240⟩,⟨(R u127 Z3248 127),Z7586,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z353,Z4851,Z353,Z353⟩,⟨(R Z1259 u26 26),(R (R Z5634 u42 42) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2510 49),Z6816,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R (R Z7830 u104 104) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u92 Z599 92),Z5030,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1478,Z5869,Z1478,Z1478⟩,⟨(R u102 Z2793 102),Z6987,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3690⟩,⟨⟨(R u15 Z765 15),(R Z5195 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,Z6192,Z1886,Z1886⟩,⟨(R u127 Z3057 127),(R Z7195 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3883⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4748,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1087 24),(R Z5371 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2301,Z6676,Z2301,Z2301⟩,⟨(R u63 Z3266 63),(R Z7630 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4887 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1323 90),Z5729,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2542 49),Z6879,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3493⟩,⟨⟨(R u79 Z645 79),(R Z5057 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,Z5996,Z1515,Z1515⟩,⟨(R u24 Z2866 24),Z7032,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5243,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1970 102),Z6276,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u92 Z3116 92),Z7270,(R u92 Z3116 92),(R u92 Z3116 92)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4776,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R Z5409 u86 86),Z1168,Z1168⟩,⟨(R (R Z2374 u38 38) u42 42),Z6716,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3299 127),(R Z7716 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z459,Z4920,Z459,Z459⟩,⟨(R Z1364 u28 28),(R (R Z5820 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2645 u116 116),Z6909,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3561⟩,⟨⟨Z705,Z5089,Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6068,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2930 49),Z7102,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3799⟩,⟨⟨Z940,Z5288,Z940,Z940⟩,⟨Z2039,(R Z6440 u116 116),Z2039,Z2039⟩,⟨(R u127 Z3164 127),Z7349,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4262 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R (R Z5294 u42 42) u106 106),Z960,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6508 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3194,(R (R Z7380 u104 104) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z237 65),Z4782,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z5415 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2388 102),(R Z6724 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3319,Z7726,Z3319,Z3319⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4930 u42 42) u106 106),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1393,Z5829,Z1393,Z1393⟩,⟨(R Z2670 u36 36),(R Z6914 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3589⟩,⟨⟨Z720,Z5099,Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6083,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2947 113),(R Z7121 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z989 24),(R Z5319 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2189,Z6595,Z2189,Z2189⟩,⟨Z3222,(R Z7441 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4806 u42 42) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1197 24),(R (R Z5488 u42 42) u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2468,(R Z6757 u104 104),Z2468,Z2468⟩,⟨Z3372,Z7808,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z555 79),(R Z4950 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u92 Z1437 92),(R (R Z5850 u42 42) u106 106),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u113 Z2745 113),Z6962,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3651⟩,⟨⟨(R u79 Z753 79),Z5168,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1799 100),Z6152,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u90 Z3004 90),Z7168,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4658 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1075,Z1075⟩,⟨Z2252,(R (R Z6644 u104 104) u116 116),Z2252,Z2252⟩,⟨(R u127 Z3253 127),(R Z7609 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z371,Z4857,Z371,Z371⟩,⟨(R u90 Z1267 90),Z5660,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2517 49),Z6834,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3456,(R Z7846 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z606,(R (R Z5038 u42 42) u106 106),Z606,Z606⟩,⟨Z1496,(R Z5926 u104 104),Z1496,Z1496⟩,⟨(R u63 Z2826 63),Z7004,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩,⟨⟨(R u79 Z787 79),(R Z5205 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),Z6216,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3073,Z7226,Z3073,Z3073⟩,Z3982⟩⟩,⟨⟨⟨Z184,Z4760,Z184,Z184⟩,⟨(R u24 Z1092 24),(R Z5394 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2342,(R Z6692 u116 116),Z2342,Z2342⟩,⟨(R u63 Z3271 63),Z7701,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4898,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R Z5735 u42 42) u106 106),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u49 Z2550 49),Z6884,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3503⟩,⟨⟨(R u79 Z657 79),Z5070,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,Z6011,Z1529,Z1529⟩,⟨Z2880,(R Z7046 u104 104),Z2880,Z2880⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5254,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1984,Z6292,Z1984,Z1984⟩,⟨(R u63 Z3128 63),Z7283,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4290 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,Z5299,Z967,Z967⟩,⟨Z2102,Z6528,Z2102,Z2102⟩,⟨Z3201,Z7393,Z3201,Z3201⟩⟩,⟨⟨Z261,(R Z4787 u86 86),Z261,Z261⟩,⟨(R u24 Z1185 24),Z5439,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2397 u106 106),Z6729,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3325,(R Z7731 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z491 90),Z4935,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5838 u42 42) u106 106),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2700,Z6921,Z2700,Z2700⟩,Z3613⟩,⟨⟨(R u15 Z730 15),Z5134,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u92 Z1645 92),Z6096,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2961,Z7126,Z2961,Z2961⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4526 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1010 92),(R Z5325 u86 86),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2212,(R Z6604 u104 104),Z2212,Z2212⟩,⟨Z3227,(R Z7472 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z331 79),Z4812,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1201 24),(R (R Z5492 u42 42) u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2479,Z6766,Z2479,Z2479⟩,⟨Z3378,Z7817,Z3378,Z3378⟩⟩,⟨⟨Z567,Z4962,Z567,Z567⟩,⟨(R u92 Z1445 92),Z5855,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2776 u38 38),Z6967,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3666⟩,⟨⟨Z758,(R (R Z5174 u42 42) u106 106),Z758,Z758⟩,⟨(R u100 (R u98 Z1846 98) 100),Z6164,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R u63 Z3036 63),Z7173,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3873⟩⟩,⟨⟨⟨Z146,Z4710,Z146,Z146⟩,⟨(R u24 Z1080 24),(R Z5362 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u100 Z2276 100),Z6656,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3258 127),(R Z7616 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4879,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1274,(R (R Z5688 u42 42) u106 106),Z1274,Z1274⟩,⟨(R u113 Z2530 113),Z6838,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,Z7851,Z3463,Z3463⟩⟩,⟨⟨(R u92 Z611 92),Z5043,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1502,Z5956,Z1502,Z1502⟩,⟨(R u127 Z2841 127),(R Z7018 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3719⟩,⟨⟨(R u79 Z791 79),Z5211,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6231,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R Z3095 u28 28),Z7242,(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z4001⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4765,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1096,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1096,Z1096⟩,⟨Z2347,(R Z6704 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3292 127),(R Z7705 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4902,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5744,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2597 49),Z6896,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩,⟨⟨Z671,(R Z5080 u86 86),Z671,Z671⟩,⟨Z1536,Z6024,Z1536,Z1536⟩,⟨(R (R Z2909 u88 88) u104 104),Z7064,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3771⟩,⟨⟨Z887,(R (R Z5261 u42 42) u106 106),Z887,Z887⟩,⟨Z2002,Z6344,Z2002,Z2002⟩,⟨(R u63 Z3140 63),(R Z7290 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4302 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z5307,Z973,Z973⟩,⟨Z2121,(R Z6576 u104 104),Z2121,Z2121⟩,⟨Z3213,Z7412,Z3213,Z3213⟩⟩,⟨⟨(R Z272 u38 38),(R Z4793 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1189 24),Z5456,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6737,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R Z7780 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z518 15),(R Z4940 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 Z1428 92),(R (R Z5842 u42 42) u106 106),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u49 Z2717 49),Z6931,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3618⟩,⟨⟨(R u79 Z743 79),Z5140,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2987 u26 26),Z7151,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1046,(R (R (R Z5345 u42 42) u86 86) u106 106),Z1046,Z1046⟩,⟨Z2225,Z6616,Z2225,Z2225⟩,⟨(R u63 Z3236 63),Z7583,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4835,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1207 24),(R (R Z5601 u42 42) u106 106),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2504 u104 104),Z6807,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3415,(R (R Z7827 u104 104) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z590 u28 28),Z5008,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1454,Z5863,Z1454,Z1454⟩,⟨Z2781,Z6983,Z2781,Z2781⟩,Z3684⟩,⟨⟨(R u15 Z762 15),Z5187,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6172,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u127 Z3050 127),(R Z7185 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3880⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4743,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1084,(R Z5368 u86 86),Z1084,Z1084⟩,⟨(R Z2291 u106 106),Z6668,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3263 127),Z7626,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4884 u42 42) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5701,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u113 Z2536 113),(R (R Z6866 u104 104) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3488⟩,⟨⟨(R u15 Z621 15),Z5051,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,Z5980,Z1509,Z1509⟩,⟨(R u127 Z2850 127),Z7027,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩,⟨⟨Z810,Z5219,Z810,Z810⟩,⟨(R u102 (R u98 Z1967 98) 102),Z6264,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨Z3109,Z7246,Z3109,Z3109⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4771,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1142,(R Z5404 u86 86),Z1142,Z1142⟩,⟨Z2358,Z6712,Z2358,Z2358⟩,⟨(R u127 Z3296 127),(R Z7713 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4914 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R (R Z5817 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u113 Z2634 113),Z6902,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3551⟩,⟨⟨Z690,(R Z5085 u86 86),Z690,Z690⟩,⟨(R u90 Z1545 90),Z6036,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2917 49),Z7096,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3794⟩,⟨⟨Z917,Z5265,Z917,Z917⟩,⟨(R Z2027 u104 104),Z6428,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3154 127),Z7344,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4310 u86 86),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z980,Z5311,Z980,Z980⟩,⟨(R (R Z2131 u97 97) u106 106),Z6587,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3218,Z7436,Z3218,Z3218⟩⟩,⟨⟨(R u102 Z282 102),(R Z4798 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1193 24),Z5462,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6746,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R Z7794 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z543 79),(R Z4946 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5846 u42 42) u106 106),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2732 113),(R Z6943 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩,⟨⟨(R u79 Z747 79),Z5146,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z6136,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7156 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R Z5350 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨(R u127 Z3249 127),Z7587,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z360,(R (R Z4852 u42 42) u106 106),Z360,Z360⟩,⟨(R Z1260 u26 26),(R (R Z5635 u42 42) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2511 49),Z6817,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R (R Z7831 u104 104) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u92 Z601 92),Z5032,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z1481,Z5870,Z1481,Z1481⟩,⟨(R (R Z2801 u86 86) u114 114),Z6988,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3691⟩,⟨⟨(R u15 Z767 15),(R Z5197 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),Z6200,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3061 127),Z7197,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3885⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4751,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1088 24),(R Z5372 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2302,(R Z6680 u116 116),Z2302,Z2302⟩,⟨(R u63 Z3267 63),(R Z7631 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4888 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5731,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u49 Z2543 49),Z6880,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3495⟩,⟨⟨(R u79 Z646 79),Z5058,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z5999,Z1516,Z1516⟩,⟨Z2871,(R Z7034 u116 116),Z2871,Z2871⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5244,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6280,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z3118 u116 116),(R Z7273 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4037⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4777 u42 42) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R Z5411 u86 86),Z1171,Z1171⟩,⟨(R u102 Z2376 102),Z6718,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3300 127),(R Z7717 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z460,(R Z4921 u86 86),Z460,Z460⟩,⟨(R Z1366 u28 28),(R (R Z5821 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2652,(R Z6910 u104 104),Z2652,Z2652⟩,Z3572⟩,⟨⟨Z711,Z5090,Z711,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6072,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2932 49),Z7103,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3800⟩,⟨⟨Z941,Z5289,Z941,Z941⟩,⟨Z2040,Z6446,Z2040,Z2040⟩,⟨(R u127 Z3166 127),(R Z7350 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4266 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R (R Z5295 u42 42) u106 106),Z961,Z961⟩,⟨(R (R Z2056 u36 36) u38 38),Z6512,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3195,(R Z7381 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z239 65),Z4783,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R Z5416 u86 86),Z1181,Z1181⟩,⟨(R u102 Z2389 102),Z6726,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3320,(R Z7727 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4931,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5832,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2671 u36 36),Z6915,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3591⟩,⟨⟨Z721,Z5101,Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6084,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2952 113),Z7123,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4470,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z998 92),(R (R (R Z5320 u42 42) u86 86) u106 106),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2191,Z6596,Z2191,Z2191⟩,⟨Z3224,Z7442,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z318 15),Z4809,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1198 24),(R (R Z5489 u42 42) u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2469,(R Z6761 u116 116),Z2469,Z2469⟩,⟨Z3373,Z7810,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z556 79),(R Z4951 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u92 Z1438 92),(R (R Z5851 u42 42) u106 106),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2753,Z6963,Z2753,Z2753⟩,Z3661⟩,⟨⟨(R u79 Z754 79),Z5169,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),Z6156,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z7170 u116 116),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4665 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1077 24),(R Z5359 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2261,(R Z6647 u104 104),Z2261,Z2261⟩,⟨(R u127 Z3254 127),Z7610,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4858,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1268 90),Z5661,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2518 49),Z6835,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,Z7848,Z3458,Z3458⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z5039 u42 42) u106 106),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1497,Z5938,Z1497,Z1497⟩,⟨(R u127 Z2834 127),Z7007,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3699⟩,⟨⟨(R u79 Z788 79),(R Z5206 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z6220,Z1911,Z1911⟩,⟨Z3082,Z7239,Z3082,Z3082⟩,Z3983⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4761 u42 42) u106 106),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1093,(R Z5395 u86 86),Z1093,Z1093⟩,⟨Z2343,Z6696,Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R Z7702 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4899,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5736 u42 42) u106 106),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2594,Z6888,Z2594,Z2594⟩,Z3505⟩,⟨⟨(R u79 Z658 79),Z5071,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,Z6016,Z1530,Z1530⟩,⟨(R (R Z2906 u104 104) u116 116),Z7051,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3765⟩,⟨⟨Z864,Z5255,Z864,Z864⟩,⟨Z1990,Z6316,Z1990,Z1990⟩,⟨(R u63 Z3137 63),(R Z7284 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4297 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5300,Z969,Z969⟩,⟨(R Z2104 u42 42),Z6532,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3208,Z7394,Z3208,Z3208⟩⟩,⟨⟨(R Z269 u38 38),(R Z4788 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1186 24),Z5443,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3326,Z7732,Z3326,Z3326⟩⟩,⟨⟨(R u90 Z497 90),Z4936,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 Z1425 92),(R (R Z5839 u42 42) u106 106),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2701 49),Z6927,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3614⟩,⟨⟨(R u15 Z737 15),Z5135,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1656 u88 88),Z6099,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2965,Z7127,Z2965,Z2965⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4534,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5340 u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2214,Z6608,Z2214,Z2214⟩,⟨Z3228,Z7479,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z334 79),Z4826,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1202 24),(R (R Z5493 u42 42) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2501 u104 104),Z6768,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3380,(R Z7823 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z576,Z4963,Z576,Z576⟩,⟨Z1447,Z5857,Z1447,Z1447⟩,⟨(R Z2777 u38 38),(R Z6968 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3668⟩,⟨⟨(R u15 Z759 15),(R (R Z5175 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z6166,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u63 Z3037 63),Z7177,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3874⟩⟩,⟨⟨⟨Z147,(R Z4735 u86 86),Z147,Z147⟩,⟨Z1081,(R Z5365 u86 86),Z1081,Z1081⟩,⟨(R u100 Z2277 100),Z6660,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3259 127),(R Z7617 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4880,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1280,(R (R Z5689 u42 42) u106 106),Z1280,Z1280⟩,⟨(R u113 Z2531 113),Z6862,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,(R Z7852 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z613,Z5044,Z613,Z613⟩,⟨Z1503,Z5960,Z1503,Z1503⟩,⟨(R u127 Z2846 127),(R (R Z7019 u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3722⟩,⟨⟨(R u79 Z792 79),Z5214,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6232,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R Z3096 u28 28),Z7243,(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4767,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1129,(R (R (R Z5400 u42 42) u86 86) u106 106),Z1129,Z1129⟩,⟨Z2348,(R Z6707 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3293 127),(R Z7709 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4904,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),Z5747,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2598 49),Z6899,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3542⟩,⟨⟨Z676,(R (R (R Z5081 u42 42) u86 86) u106 106),Z676,Z676⟩,⟨(R u90 Z1538 90),Z6027,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7067,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3773⟩,⟨⟨(R Z888 u26 26),Z5262,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2016,Z6416,Z2016,Z2016⟩,⟨(R u127 Z3151 127),Z7292,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4305 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,Z5308,Z974,Z974⟩,⟨Z2125,Z6580,Z2125,Z2125⟩,⟨Z3214,(R Z7420 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R Z273 u38 38),(R Z4795 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1190 24),(R (R Z5457 u42 42) u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6741 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,Z7787,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z519 15),(R Z4941 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u92 Z1429 92),(R (R Z5843 u42 42) u106 106),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2719 49),Z6935,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨(R u79 Z744 79),(R (R Z5141 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6112,Z1765,Z1765⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7153 u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4550,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,(R Z5346 u86 86),Z1048,Z1048⟩,⟨Z2229,(R Z6620 u116 116),Z2229,Z2229⟩,⟨(R u63 Z3242 63),Z7584,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4841,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1208 24),Z5605,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2505 u104 104),Z6810,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3417,(R Z7828 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z593,Z5009,Z593,Z593⟩,⟨Z1470,Z5864,Z1470,Z1470⟩,⟨(R u102 Z2782 102),Z6984,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3686⟩,⟨⟨(R u15 Z763 15),Z5191,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z6176,Z1871,Z1871⟩,⟨(R u127 Z3051 127),Z7186,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4744 u42 42) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1085,(R Z5369 u86 86),Z1085,Z1085⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,⟨Z3264,(R Z7627 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4885 u42 42) u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5704,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u113 Z2538 113),(R Z6867 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3489⟩,⟨⟨(R u15 Z622 15),Z5053,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z5988,Z1510,Z1510⟩,⟨(R u127 Z2852 127),Z7029,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5220,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z6268 u104 104),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u92 Z3110 92),(R Z7258 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4772,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,(R Z5405 u86 86),Z1155,Z1155⟩,⟨Z2364,Z6713,Z2364,Z2364⟩,⟨(R u127 Z3297 127),(R Z7714 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4916,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R (R Z5818 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u113 Z2635 113),Z6906,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨Z691,(R Z5086 u86 86),Z691,Z691⟩,⟨(R Z1550 u86 86),Z6040,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2920 49),Z7099,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3795⟩,⟨⟨Z922,Z5266,Z922,Z922⟩,⟨(R Z2028 u104 104),Z6432,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3162 127),(R Z7346 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4190 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z982 24),Z5312,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6588,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3219,(R Z7437 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u102 Z288 102),Z4800,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1194 24),Z5463,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6747,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,Z7796,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z545 79),(R Z4947 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z5847 u42 42) u106 106),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2733 113),Z6944,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3645⟩,⟨⟨(R u79 Z748 79),Z5147,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z6140,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2992,(R Z7157 u104 104),Z2992,Z2992⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4638,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z5351 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2242,(R Z6632 u104 104),Z2242,Z2242⟩,⟨(R u127 Z3250 127),Z7603,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4853,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1262 90),Z5655,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2512 49),Z6830,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3434,(R Z7832 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z602,Z5033,Z602,Z602⟩,⟨Z1482,Z5890,Z1482,Z1482⟩,⟨Z2806,(R Z6989 u116 116),Z2806,Z2806⟩,Z3692⟩,⟨⟨(R u15 Z768 15),(R Z5200 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1893 u38 38),Z6204,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3062 127),(R Z7199 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4752 u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1089 24),(R (R (R Z5390 u42 42) u86 86) u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2303,Z6683,Z2303,Z2303⟩,⟨(R u63 Z3268 63),Z7632,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4894,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z5732 u42 42) u106 106),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2545 49),(R Z6881 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u79 Z647 79),Z5062,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1520,Z6000,Z1520,Z1520⟩,⟨(R u24 Z2872 24),(R Z7035 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5245,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,(R Z6283 u116 116),Z1977,Z1977⟩,⟨Z3124,(R (R Z7275 u104 104) u116 116),Z3124,Z3124⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4778,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R Z5412 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2377,Z6720,Z2377,Z2377⟩,⟨Z3316,Z7723,Z3316,Z3316⟩⟩,⟨⟨(R Z480 u26 26),Z4922,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 Z1369 92),(R (R Z5822 u42 42) u106 106),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2658,Z6911,Z2658,Z2658⟩,Z3575⟩,⟨⟨Z716,Z5091,Z716,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6075 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2940 113),(R Z7104 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3810⟩,⟨⟨Z948,Z5290,Z948,Z948⟩,⟨Z2050,Z6500,Z2050,Z2050⟩,⟨Z3177,Z7351,Z3177,Z3177⟩,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4270 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z964,(R (R Z5296 u42 42) u106 106),Z964,Z964⟩,⟨Z2083,Z6520,Z2083,Z2083⟩,⟨Z3196,Z7388,Z3196,Z3196⟩⟩,⟨⟨Z244,(R Z4784 u86 86),Z244,Z244⟩,⟨(R u24 Z1183 24),(R Z5417 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2390,Z6727,Z2390,Z2390⟩,⟨Z3321,Z7728,Z3321,Z3321⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4933,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5833,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R Z2672 u36 36),Z6916,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3595⟩,⟨⟨Z722,Z5127,Z722,Z722⟩,⟨Z1606,Z6088,Z1606,Z1606⟩,⟨(R u113 Z2955 113),Z7124,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4486 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R Z5323 u86 86),Z999,Z999⟩,⟨Z2203,Z6599,Z2203,Z2203⟩,⟨Z3225,Z7443,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z320 15),Z4810,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1199 24),(R (R Z5490 u42 42) u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2477,Z6762,Z2477,Z2477⟩,⟨Z3375,(R Z7815 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z557 79),Z4955,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u92 Z1439 92),Z5853,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2768,(R Z6964 u104 104),Z2768,Z2768⟩,Z3663⟩,⟨⟨(R u79 Z755 79),(R (R Z5172 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z6160 u116 116),Z1808,Z1808⟩,⟨(R u63 Z3024 63),(R Z7171 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3866⟩⟩,⟨⟨⟨Z139,Z4682,Z139,Z139⟩,⟨(R u24 Z1078 24),(R Z5360 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6648 u104 104),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3255 127),Z7611,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z380,(R (R Z4876 u42 42) u106 106),Z380,Z380⟩,⟨(R u90 Z1271 90),Z5662,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2519 49),(R Z6836 u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3460,(R Z7849 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z5040 u42 42) u106 106),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1499,(R Z5942 u116 116),Z1499,Z1499⟩,⟨(R u127 Z2837 127),Z7011,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩,⟨⟨(R u79 Z789 79),Z5209,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1923 u97 97),(R Z6224 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3085,Z7240,Z3085,Z3085⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4763,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1094,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1094,Z1094⟩,⟨Z2344,Z6699,Z2344,Z2344⟩,⟨(R u63 Z3274 63),Z7703,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4900,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1331 90),(R (R Z5737 u42 42) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2595 49),Z6890,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3506⟩,⟨⟨(R u79 Z659 79),Z5072,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1532 90),(R Z6020 u116 116),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7052,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3767⟩,⟨⟨(R Z885 u26 26),Z5256,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1998,Z6336,Z1998,Z1998⟩,⟨(R u63 Z3138 63),Z7285,(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4298 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z5301,Z970,Z970⟩,⟨(R Z2107 u42 42),Z6571,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3211,(R Z7395 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z270 u38 38),(R Z4791 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1187 24),(R (R Z5447 u42 42) u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6731,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,Z7774,Z3327,Z3327⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z4937 u86 86),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u92 Z1426 92),(R (R Z5840 u42 42) u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2706 49),Z6928,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨(R u15 Z741 15),Z5136,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2976,Z7144,Z2976,Z2976⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4538,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R Z5341 u86 86),Z1023,Z1023⟩,⟨Z2217,Z6611,Z2217,Z2217⟩,⟨Z3229,(R Z7486 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z335 79),Z4827,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1203 24),Z5505,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2502 u104 104),(R Z6776 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3412,(R (R Z7824 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z580,Z4964,Z580,Z580⟩,⟨Z1452,Z5859,Z1452,Z1452⟩,⟨(R Z2778 u38 38),Z6969,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩,⟨⟨(R u15 Z760 15),(R (R Z5176 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1853 100),Z6167,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z3045 127),(R Z7181 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3875⟩⟩,⟨⟨⟨Z149,Z4736,Z149,Z149⟩,⟨Z1082,(R (R (R Z5366 u42 42) u86 86) u106 106),Z1082,Z1082⟩,⟨(R u100 Z2285 100),(R Z6663 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3260 127),Z7622,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4881,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5692 u42 42) u106 106),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u113 Z2533 113),(R Z6864 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨Z618,Z5047,Z618,Z618⟩,⟨Z1504,Z5964,Z1504,Z1504⟩,⟨(R u127 Z2847 127),(R Z7020 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3727⟩,⟨⟨(R u79 Z793 79),(R (R Z5215 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1959 102),Z6244,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u92 Z3101 92),Z7244,(R u92 Z3101 92),(R u92 Z3101 92)⟩,Z4003⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4768 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1130 24),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2351,(R Z6708 u116 116),Z2351,Z2351⟩,⟨(R u127 Z3294 127),Z7710,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4905 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1339 90),Z5750,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2610 49),Z6900,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3545⟩,⟨⟨Z688,(R Z5083 u86 86),Z688,Z688⟩,⟨(R u90 Z1539 90),Z6028,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7071,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3774⟩,⟨⟨(R Z889 u26 26),Z5263,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2024 u104 104),Z6420,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3152 127),Z7296,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4306 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z976 24),Z5309,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2128,Z6583,Z2128,Z2128⟩,⟨Z3215,Z7422,Z3215,Z3215⟩⟩,⟨⟨Z275,(R Z4796 u86 86),Z275,Z275⟩,⟨(R u24 Z1191 24),Z5460,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6744,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,(R Z7788 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z531 15),(R Z4944 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5844 u42 42) u106 106),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2727 113),(R Z6939 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩,⟨⟨(R u79 Z745 79),Z5144,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,Z6120,Z1783,Z1783⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7154 u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4622 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R Z5348 u86 86),Z1063,Z1063⟩,⟨Z2238,Z6624,Z2238,Z2238⟩,⟨(R u63 Z3247 63),(R Z7585 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z349,Z4845,Z349,Z349⟩,⟨Z1235,(R (R Z5625 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u49 Z2509 49),Z6814,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7829 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z5029 u42 42) u106 106),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1471,Z5867,Z1471,Z1471⟩,⟨(R u102 Z2787 102),(R Z6985 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3689⟩,⟨⟨(R u15 Z764 15),(R Z5193 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,Z6190,Z1885,Z1885⟩,⟨(R u127 Z3056 127),Z7191,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3882⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4747,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1086,(R Z5370 u86 86),Z1086,Z1086⟩,⟨Z2300,Z6675,Z2300,Z2300⟩,⟨(R u63 Z3265 63),Z7628,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z406,(R (R Z4886 u42 42) u106 106),Z406,Z406⟩,⟨(R u90 Z1322 90),(R (R Z5725 u42 42) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z6868 u104 104),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3491⟩,⟨⟨(R u15 Z634 15),Z5054,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,Z5995,Z1514,Z1514⟩,⟨Z2859,(R Z7031 u116 116),Z2859,Z2859⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5221,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u98 Z1969 98) 102),Z6272,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R u92 Z3113 92),Z7263,(R u92 Z3113 92),(R u92 Z3113 92)⟩,Z4018⟩⟩,⟨⟨⟨Z218,Z4773,Z218,Z218⟩,⟨Z1167,(R Z5406 u86 86),Z1167,Z1167⟩,⟨(R (R Z2369 u38 38) u42 42),Z6714,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3298 127),(R (R Z7715 u104 104) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z455,Z4917,Z455,Z455⟩,⟨(R Z1362 u28 28),(R (R Z5819 u42 42) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2636 113),Z6908,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩,⟨⟨Z695,(R Z5087 u86 86),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6067,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2921 49),(R Z7100 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3797⟩,⟨⟨Z935,Z5267,Z935,Z935⟩,⟨Z2038,Z6436,Z2038,Z2038⟩,⟨(R u127 Z3163 127),Z7348,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4342 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z983 24),(R Z5314 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6591 u116 116),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3220,Z7439,Z3220,Z3220⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4802,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u24 Z1195 24),(R (R Z5481 u42 42) u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2454,Z6748,Z2454,Z2454⟩,⟨Z3363,(R Z7798 u104 104),Z3363,Z3363⟩⟩,⟨⟨(R u79 Z550 79),(R Z4948 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5848 u42 42) u106 106),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2739 113),Z6945,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩,⟨⟨(R u79 Z750 79),(R (R Z5165 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R Z6144 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u90 Z2995 90),Z7163,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4653 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R Z5352 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2248,(R Z6636 u104 104),Z2248,Z2248⟩,⟨(R u127 Z3251 127),Z7604,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z366,Z4855,Z366,Z366⟩,⟨(R u90 Z1264 90),(R (R Z5656 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2514 49),Z6831,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R Z7843 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z5036 u42 42) u106 106),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1494,Z5918,Z1494,Z1494⟩,⟨(R u63 Z2814 63),Z6990,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3694⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5201 u42 42) u86 86) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1894 u38 38),(R Z6208 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3063 127),Z7200,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3978⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4753,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1090 24),(R Z5391 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2304,Z6684,Z2304,Z2304⟩,⟨(R u63 Z3269 63),Z7697,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4895,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z5733 u42 42) u106 106),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u49 Z2546 49),(R Z6882 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u79 Z648 79),(R (R Z5066 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1526 u26 26),(R Z6004 u104 104),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u24 Z2875 24),Z7036,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5247,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,Z6288,Z1978,Z1978⟩,⟨(R u63 Z3126 63),(R Z7276 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4780,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R Z5413 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2382 102),Z6722,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3317,(R Z7724 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z481 u42 42),Z4925,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u92 Z1375 92),Z5823,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2665,Z6912,Z2665,Z2665⟩,Z3578⟩,⟨⟨Z718,(R (R Z5095 u42 42) u106 106),Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6076 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2943 113),Z7106,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3811⟩,⟨⟨Z949,(R (R Z5292 u42 42) u106 106),Z949,Z949⟩,⟨(R (R Z2051 u36 36) u38 38),Z6504,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3184,Z7352,Z3184,Z3184⟩,Z4242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24249 ok24249)
