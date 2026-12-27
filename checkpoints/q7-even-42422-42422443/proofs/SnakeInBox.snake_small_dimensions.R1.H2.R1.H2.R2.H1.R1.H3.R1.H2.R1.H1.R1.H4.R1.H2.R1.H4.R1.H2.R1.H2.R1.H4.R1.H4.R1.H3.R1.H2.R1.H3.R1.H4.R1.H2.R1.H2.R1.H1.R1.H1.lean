import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s37878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 7748479277853414228004) (lf 57349)) (node (lf 1826967) (lf 119857237147676) (lf 1826967) (lf 1826967)) (node (lf 1035945575462789254) (lf 1004410478438940684) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091621) (lf 1099005865245966440) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 3457359) (lf 8560136024794692288562) (lf 9597722763)) (node (lf 129204361715851) (lf 2064508) (lf 129204361715851) (lf 129204361715851)) (node (lf 131956429406352) (lf 860280998322323492) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315731) (lf 909828284765110280) (lf 16846315731) (lf 16846315731))) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 9003056046445689634876) (lf 82814444134824463330082835)) (node (lf 1098979476094877844) (lf 117661166649416) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 68725718605853) (lf 1062972119015325738) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 8560090967907697573900) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644179) (lf 7084387477402337886232) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 81370235961352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041038983332) (lf 945863686705791044) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658067569) (lf 8560090972305744085012) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 8707773020082839044132) (lf 1409359877)) (node (lf 15100813469) (lf 123156980039726) (lf 15100813469) (lf 15100813469)) (node (lf 127556839325892) (lf 1044957718492545036) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194287) (lf 1044912086343319560) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3178845) (lf 8117513246216660074546) (lf 86321394720907)) (node (lf 11745419407) (lf 9297978763947629002798) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113170) (lf 945860936114782244) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712114405) (lf 990899676335603720) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891726479364) (lf 1179664) (lf 9003074065242245660740) (lf 1243008891726479364)) (node (lf 135801968418967) (lf 131955220676686) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 1044940128856637490) (lf 1826911) (lf 1826911)) (node (lf 139105067245805) (lf 9002857861673805905932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537051025421) (lf 8855337958876459368472) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953559197) (lf 105015977410568) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 909835982755938374) (lf 15503777959) (lf 15503777959)) (node (lf 17248952545) (lf 8117414150532183326740) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3506491) (lf 8117414160427787976742) (lf 1105927)) (node (lf 30239724199943) (lf 123157785346106) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212746) (lf 801722103908155412) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192107241) (lf 801730896981164040) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 3309929) (lf 8560172056890246201400) (lf 9731956875)) (node (lf 1378164162030911539) (lf 136351656640566) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 8120885321) (lf 1004400584578973734) (lf 8120885321) (lf 8120885321)) (node (lf 8121147509) (lf 1062977062656868360) (lf 8121147509) (lf 8121147509))) (node (node (lf 5838921751) (lf 8265123208911926280208) (lf 8707908158857985982556) (lf 5838921751)) (node (lf 1515703) (lf 131956025983066) (lf 1515703) (lf 1515703)) (node (lf 876647) (lf 909828286174543928) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 8707854071681992327180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730843) (lf 9150593950447406153752) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 122610311200776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899593) (lf 1099000917913403462) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260681) (lf 8560235087493820203028) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 7231952432688632627242) (lf 13745036271621)) (node (lf 15637880999) (lf 119860189937736) (lf 15637880999) (lf 15637880999)) (node (lf 16040714443) (lf 945860935041040404) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 828755793682972680) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 3277173) (lf 7305793462074738245692) (lf 9731956877)) (node (lf 12013838485) (lf 8265042170506912530496) (lf 12013838485) (lf 12013838485)) (node (lf 138003542139091) (lf 1098983323579875366) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 6936714439023520940044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677893641) (lf 109961363914776) (lf 1677893641) (lf 1677893641)) (node (lf 16711622809) (lf 9150666047623862812768) (lf 16711622809) (lf 16711622809)) (node (lf 7852630117) (lf 1004413780195098684) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 7305658332095684329492) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 9150422815860589019164) (lf 270351) (lf 270351)) (node (lf 15302434948) (lf 1004392886252634124) (lf 15302434948) (lf 15302434948)) (node (lf 16846266603) (lf 1044950569250971730) (lf 16846266603) (lf 16846266603)) (node (lf 3178773) (lf 8117369123332002562084) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 9002857874867945439268) (lf 155655)) (node (lf 2214830097) (lf 8043744272225569259548) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 909832137485139980) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168874) (lf 1099008059235991647) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476787339) (lf 3195219) (lf 7748515314347014651954) (lf 11476787339)) (node (lf 128654538793098) (lf 123159932829786) (lf 128654538793098) (lf 128654538793098)) (node (lf 63228026216531) (lf 828752497765449764) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 1062950674377408520) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 83572547584016) (lf 8707755023276515573828) (lf 14161191059)) (node (lf 31339772796967) (lf 136352864600136) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 882810542271004722) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084845) (lf 7453313345080875483148) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 7379562404179991855128) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 122606552645640) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 990899676537126980) (lf 7047274535) (lf 7047274535)) (node (lf 8658034785) (lf 7231952420594004721684) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 8560280132286187012132) (lf 2483134469)) (node (lf 12953329809) (lf 105565330604086) (lf 12953329809) (lf 12953329809)) (node (lf 5302214667) (lf 1098983321835044876) (lf 5302214667) (lf 5302214667)) (node (lf 16040911023) (lf 765693303332175880) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 3408225) (lf 9003001997752602951730) (lf 79174300680324)) (node (lf 1581231) (lf 8265042160611307880494) (lf 1581231) (lf 1581231)) (node (lf 135804116164807) (lf 990882084351082532) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 990900775847247880) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 136349106503696) (lf 8707809067571555745862) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 8265105228598277226574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 1062972119552196658) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 8560172032700990390284) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 8265069170114444247064) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 122608700391432) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642313) (lf 1004418178912763974) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162371) (lf 7453367392674450538516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 8560172046994641551398) (lf 4764803079)) (node (lf 1324114369164140550) (lf 109964048269376) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 7315628107) (lf 1004403881905946644) (lf 7315628107) (lf 7315628107)) (node (lf 16175194345) (lf 891802890870751240) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706443) (lf 3244397) (lf 8707755016679445807160) (lf 13892706443)) (node (lf 12282388627) (lf 9298276005921082507318) (lf 12282388627) (lf 12282388627)) (node (lf 6510157849) (lf 882796790993641510) (lf 6510157849) (lf 6510157849)) (node (lf 8121131113) (lf 6124985642184786214924) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429659287) (lf 7084252369413516525592) (lf 14429659287) (lf 14429659287)) (node (lf 12416639129) (lf 136354475212896) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 1004423675531460664) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 6125057704176870785044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506840682637) (lf 105563585773596) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559225) (lf 127558314950664) (lf 12953559225) (lf 12953559225)) (node (lf 16712081641) (lf 990902975072010314) (lf 16712081641) (lf 16712081641)) (node (lf 3522827) (lf 8707908119275567382548) (lf 3522827) (lf 3522827)))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 7453367404769078444074) (lf 9740205138888510980100)) (node (lf 1908921) (lf 138551887888456) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 990873288258060308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 846774590507466760) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187981) (lf 3449251) (lf 9002893916859104002108) (lf 1187981)) (node (lf 12685090965) (lf 117660629778496) (lf 12685090965) (lf 12685090965)) (node (lf 138003407855819) (lf 882810541734133802) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410180968632) (lf 7748371178268217606156) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3825410057) (lf 123155503644696) (lf 3825410057) (lf 3825410057)) (node (lf 32439015923739) (lf 12818571272) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 1044940129527726140) (lf 7852564517) (lf 7852564517)) (node (lf 2056439) (lf 6567806583544469602324) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 8265006121918684200988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106405347334) (lf 765688908842614796) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040943787) (lf 1062972121699680338) (lf 16040943787) (lf 16040943787)) (node (lf 3326229) (lf 6936804524210208047140) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 8560172045895129923620) (lf 1138821)) (node (lf 4362346521) (lf 9298275991627431346204) (lf 4362346521) (lf 4362346521)) (node (lf 57729259986953) (lf 945832893937762316) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211023) (lf 747674506507681800) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3342675) (lf 9002893911361545863218) (lf 13624500363)) (node (lf 25841409253391) (lf 131956428636256) (lf 25841409253391) (lf 25841409253391)) (node (lf 1522279351986053138) (lf 882795693293994020) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 1675405039932162148) (lf 909830483788398600) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 14161240211) (lf 7084252365015470014480) (lf 8707773037675025088580) (lf 14161240211)) (node (lf 30239992635415) (lf 9150548940839411433544) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 1004411580500721714) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 9002839847275296391180) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 8855301930079440338968) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656265465914) (lf 105014769303560) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040927463) (lf 1044957722250641476) (lf 16040927463) (lf 16040927463)) (node (lf 8657838145) (lf 8117396136133673811988) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 9003074047650059616292) (lf 4630814725)) (node (lf 19596091396) (lf 123157516910646) (lf 19596091396) (lf 19596091396)) (node (lf 12175328519692063694858) (lf 738671709124853780) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129856946281) (lf 882786895388639240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3162467) (lf 7231970454783723536440) (lf 1171471)) (node (lf 1581201) (lf 9150422830154240180278) (lf 1581201) (lf 1581201)) (node (lf 1108007568553951430) (lf 1044957720103157796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130743) (lf 1044946171204288520) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 8265006115321614434320) (lf 9003056051943247773766) (lf 10537312389)) (node (lf 66524816023607) (lf 9298140911126400680014) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 860290895269298232) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 8707754992490189996044) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127537679366701088780) (lf 136349643374616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516151) (lf 111063492804616) (lf 516151) (lf 516151)) (node (lf 13282196222757368004680) (lf 1044943978019749958) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3285391) (lf 9002893894868871446548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 9002902911963730853926) (lf 11208351879)) (node (lf 12282290311) (lf 119859653066816) (lf 12282290311) (lf 12282290311)) (node (lf 6241689613) (lf 882786897200971796) (lf 6241689613) (lf 6241689613)) (node (lf 16175177961) (lf 1062939679260966920) (lf 16175177961) (lf 16175177961))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 8707773031077955321912) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 136351925076026) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1549291054145536024) (lf 891817740720455718) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 70926621024313) (lf 7231790286609372577804) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429642887) (lf 8043483061248158040088) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 8265123247394833252438) (lf 12953526425) (lf 12953526425)) (node (lf 1990887) (lf 1062954527768805432) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 7231862348601457147924) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 123155772080156) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 134153237331976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 1044957722653294666) (lf 1925227) (lf 1925227)) (node (lf 3326221) (lf 6789149506826970382372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3244363) (lf 8560181056392919564330) (lf 1138699)) (node (lf 58827831894059) (lf 123159127523406) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079631) (lf 1044957719029415956) (lf 16175079631) (lf 16175079631)) (node (lf 8255332403) (lf 945853783786012680) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 3416479) (lf 9002902924058358759484) (lf 1812111379)) (node (lf 16443187349) (lf 8265105220901695832128) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956933029609626) (lf 891806191083634730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 6789149493632830849036) (lf 8255135803) (lf 8255135803))) (node (node (lf 87971199107220) (lf 6715398552731947221016) (lf 87971199107220) (lf 87971199107220)) (node (lf 103916399648939) (lf 122606687084582) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 1098983325056270396) (lf 15638241477) (lf 15638241477)) (node (lf 2023663) (lf 8560054943508725055508) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 109961632350236) (lf 1564833) (lf 1564833)) (node (lf 113812943986823) (lf 860288693293219852) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 1044956066809110620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473693) (lf 7748461263454904713252) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 8707755005684329529380) (lf 1204363)) (node (lf 6510092321) (lf 109962840309806) (lf 6510092321) (lf 6510092321)) (node (lf 7047028745) (lf 1004423672578670604) (lf 7047028745) (lf 7047028745)) (node (lf 7449731119) (lf 882782497342062600) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946263563) (lf 3293529) (lf 8707755013380910923826) (lf 1946263563)) (node (lf 11142328850567594819598) (lf 138555109113976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133055538446547) (lf 1004411579561197604) (lf 133055538446547) (lf 133055538446547)) (node (lf 16712114419) (lf 1062952873400696840) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 102264245534736) (lf 8560280149878373056580) (lf 10182728842672787832836)) (node (lf 93696104730988573316399126) (lf 9150666034429723279432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1135030266232520860) (lf 945860937054306354) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 7748479264659274694668) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 109961363914776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 122607492284424) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 1098986074036666436) (lf 16040911047) (lf 16040911047)) (node (lf 17249050817) (lf 7231970434992514236436) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074183301) (lf 3211577) (lf 7231952430489609371686) (lf 11074183301)) (node (lf 160535408844804) (lf 105565599039546) (lf 160535408844804) (lf 160535408844804)) (node (lf 128657491869899) (lf 860280997248581652) (lf 128657491869899) (lf 128657491869899)) (node (lf 1657386792662171752) (lf 1062930883167813640) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3154239499) (lf 3342691) (lf 9002857885863061717048) (lf 3154239499)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1098983323445657636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1098993765584617480) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 117657408552976) (lf 8707908148962381332554) (lf 3691192343)) (node (lf 1405189058732695606) (lf 123159664394326) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101304993) (lf 891817741928415288) (lf 15101304993) (lf 15101304993)) (node (lf 139104664527069) (lf 8707773006888699510796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186389) (lf 8265123213309972791320) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 115455096930312) (lf 1564855) (lf 1564855)) (node (lf 136904835915977) (lf 1062958370959122502) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 8117477200926966628372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 8707908129171172032550) (lf 13356032135)) (node (lf 12416508069) (lf 138551351017536) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 891803990382395400) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224988445433233416) (lf 3539313) (lf 8707854095871248138296) (lf 1224988445433233416)) (node (lf 16443187379) (lf 9298167921729048674362) (lf 16443187379) (lf 16443187379)) (node (lf 1794139) (lf 1004418176765280294) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 8707529812508821061644) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13745439023113) (lf 95667712540696) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 9298167937122211463254) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 882810542942093372) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 8707601874500905631764) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 7084369465202851627036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15302459589) (lf 666609717040283660) (lf 15302459589) (lf 15302459589)) (node (lf 8255266859) (lf 1098989367538212938) (lf 8255266859) (lf 8255266859)) (node (lf 3457297) (lf 7231925407792333471780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885804043) (lf 3457357) (lf 8707908131370195288106) (lf 2885804043)) (node (lf 1342130966160039946) (lf 1785946) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16174882961) (lf 1098983322371915796) (lf 16174882961) (lf 16174882961)) (node (lf 16443662547) (lf 1098976173398310920) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 3359103) (lf 8560235109484052758588) (lf 5570224147)) (node (lf 16443023509) (lf 113263120072776) (lf 16443023509) (lf 16443023509)) (node (lf 68725987057755) (lf 945860936517435434) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 9002758782482003574796) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165808427156) (lf 7379517368183718068248) (lf 101165808427156) (lf 101165808427156)) (node (lf 138001260109995) (lf 105012755791880) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676901) (lf 1004411581708681284) (lf 15906676901) (lf 15906676901)) (node (lf 1958079) (lf 7305712375291212873748) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 113260167282716) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 846753702135431180) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389501035) (lf 1099000919389798492) (lf 8389501035) (lf 8389501035)) (node (lf 3408159) (lf 9002839860469435924516) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 8117414159328276348964) (lf 90117)) (node (lf 1564815) (lf 123155772080156) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442438) (lf 891817738975625228) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1135039063399416036) (lf 1099005860212703327) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3490127) (lf 9002857882564526833714) (lf 10403029131)) (node (lf 129205167022219) (lf 123159664394326) (lf 129205167022219) (lf 129205167022219)) (node (lf 1080987069697294480) (lf 860285396368900132) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16846315699) (lf 945857082320945160) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 3506559) (lf 7453376426261984362564) (lf 10134659219)) (node (lf 1098981675118133396) (lf 119860189937736) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8389402717) (lf 1098983323848310826) (lf 8389402717) (lf 8389402717)) (node (lf 16846119099) (lf 9002812825677532119052) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 7379535382582227583000) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 122605478772744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 8707664924895688933396) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 9002920925262728740900) (lf 2483101701)) (node (lf 10805780625) (lf 136351119769646) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 1062954524816015372) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1062926485121237000) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3293533) (lf 8560235103986494619698) (lf 86321394720901)) (node (lf 16040452263) (lf 105564793733166) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 945846088077295652) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1044942872669356040) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891927830532) (lf 117657408552976) (lf 8560199086184591867974) (lf 1243008891927830532)) (node (lf 135801968320663) (lf 136353267253326) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 1044957721042681906) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 7305793435686459179020) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143888187405) (lf 9150485864056349065240) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980123837) (lf 103360468844552) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 1004413780866187334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952513) (lf 8560136008302017871892) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 8560136018197622521894) (lf 1006706695)) (node (lf 56628540203047) (lf 131953878499386) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738821) (lf 1004400583371014164) (lf 6241738821) (lf 6241738821)) (node (lf 16175194349) (lf 828752495148040200) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 3342697) (lf 8707746009480191049784) (lf 9731956871)) (node (lf 1378164161762451474) (lf 138550679928886) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 5839069209) (lf 860288695038050342) (lf 5839069209) (lf 5839069209)) (node (lf 8121147497) (lf 1099005860212703240) (lf 8121147497) (lf 8121147497))) (node (node (lf 10268893331) (lf 85772107743256) (lf 9003056064037875679324) (lf 10268893331)) (node (lf 16711622839) (lf 136354072559706) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 1004413779926663224) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 8707908114877520871436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223348365) (lf 9150666008041444212760) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 127550328659976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016101) (lf 945866978798223434) (lf 16712016101) (lf 16712016101)) (node (lf 3293449) (lf 8560280123490093989908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 8560118005998136262698) (lf 40133852274697)) (node (lf 1515685) (lf 123158724870216) (lf 1515685) (lf 1515685)) (node (lf 13893197967) (lf 945837291984273428) (lf 13893197967) (lf 13893197967)) (node (lf 7986913395) (lf 882798990016725000) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187983) (lf 3309941) (lf 7453367414664683094076) (lf 1187983)) (node (lf 16443138213) (lf 9150485886046581620800) (lf 16443138213) (lf 16443138213)) (node (lf 121510733439131) (lf 1099000915765919782) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 7231862344203410636812) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410069) (lf 113259898847256) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 9298240000213807661152) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 945860937725395004) (lf 7315693637) (lf 7315693637)) (node (lf 2105583) (lf 8560036929110215540756) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 9297996768450533867548) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 860278797688422412) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1044957723190165586) (lf 15906726091) (lf 15906726091)) (node (lf 3195157) (lf 8560090981101837107236) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 7305793448880598712356) (lf 155659)) (node (lf 4362346525) (lf 8265105201110486532124) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 909804096918732812) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371817700) (lf 1099008066416705644) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624270987) (lf 3227987) (lf 8117450195821876772914) (lf 13624270987)) (node (lf 128655344099466) (lf 131956025983066) (lf 128655344099466) (lf 128655344099466)) (node (lf 63227757748243) (lf 1004403882979688484) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250681444) (lf 1098979471933243400) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 7084234350616960499728) (lf 9002902928456405270596) (lf 12013723795)) (node (lf 31339772796951) (lf 138551887888456) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861148) (lf 882803389875388466) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019261) (lf 8117396131735627300876) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550643867) (lf 7896071238244798824472) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 105014500835336) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927751) (lf 1004423676336767044) (lf 7449927751) (lf 7449927751)) (node (lf 8658034753) (lf 7305739396888977145876) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 8707854084876131860516) (lf 4630618117)) (node (lf 15100813457) (lf 109963377180726) (lf 15100813457) (lf 15100813457)) (node (lf 7181262859) (lf 1098955282677751820) (lf 7181262859) (lf 7181262859)) (node (lf 16040714415) (lf 801722100888010760) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798154) (lf 3473761) (lf 8707908135768241799218) (lf 85771571798154)) (node (lf 1433745) (lf 8265105211006091182126) (lf 1433745) (lf 1433745)) (node (lf 118211661586583) (lf 1004423674189283364) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 1044943972181000200) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321931657349) (lf 138548129792016) (lf 8560280150977884684358) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 8855401038958056620110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1098976173398417458) (lf 1843423) (lf 1843423)) (node (lf 139105067049149) (lf 8707745985290935238668) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 117657945423896) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 108864469516296) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205487820872) (lf 990900776048754758) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3187075) (lf 8117450179329202356244) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 8707745999584586399782) (lf 2617368583)) (node (lf 12282355879) (lf 113262583201856) (lf 12282355879) (lf 12282355879)) (node (lf 6241738765) (lf 860290892853379092) (lf 6241738765) (lf 6241738765)) (node (lf 1974511) (lf 909817289648668680) (lf 1974511) (lf 1974511))) (node (node (lf 11745222791) (lf 3309933) (lf 9002902921859335503928) (lf 11745222791)) (node (lf 16308953267) (lf 105565599039546) (lf 16308953267) (lf 16308953267)) (node (lf 8120967193) (lf 882810541465698342) (lf 8120967193) (lf 8120967193)) (node (lf 66528306077753) (lf 6567707499954620760076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 7379400274593406222360) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 138553498501216) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 1044940129259290680) (lf 1925349) (lf 1925349)) (node (lf 9445872510601273245884) (lf 6567779561946705330196) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 109961632350236) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559201) (lf 129755190755336) (lf 12953559201) (lf 12953559201)) (node (lf 16175145161) (lf 1004423676739420234) (lf 16175145161) (lf 16175145161)) (node (lf 3195149) (lf 9003056024455457079316) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205143286557491204) (lf 3342663) (lf 8560172049193664806954) (lf 9740205143286557491204)) (node (lf 127555698213028) (lf 1687630) (lf 127555698213028) (lf 127555698213028)) (node (lf 15101190345) (lf 1004423673115541524) (lf 15101190345) (lf 15101190345)) (node (lf 7986896979) (lf 882803388063301640) (lf 7986896979) (lf 7986896979))) (node (node (lf 1319057) (lf 3187075) (lf 8117459208518689669180) (lf 1319057)) (node (lf 16443220153) (lf 119859653066816) (lf 16443220153) (lf 16443220153)) (node (lf 120410684874907) (lf 882798991828877354) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 8560027917512914272268) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094462613) (lf 131951596797976) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924883483) (lf 105012756471820) (lf 67623924883483) (lf 67623924883483)) (node (lf 6778560549) (lf 1044957721713770556) (lf 6778560549) (lf 6778560549)) (node (lf 2056431) (lf 6789167512429386874900) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 9150449837458353291292) (lf 1319067) (lf 1319067)) (node (lf 12027736550504451858438) (lf 860285394758287372) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16846250187) (lf 1098993770618060882) (lf 16846250187) (lf 16846250187)) (node (lf 3277083) (lf 7231952429390097743908) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 8707745998485074772004) (lf 1204357)) (node (lf 6509830169) (lf 100067235512366) (lf 6509830169) (lf 6509830169)) (node (lf 7047028805) (lf 1004418175020449804) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 801717702841434120) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 7453376416366379712562) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 136354475212896) (lf 61026049810471) (lf 61026049810471)) (node (lf 1522279352254488594) (lf 1004410480049553444) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 1675407238955417700) (lf 945859281344233480) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14161436819) (lf 8264843985735028801552) (lf 9002920942854914785348) (lf 14161436819)) (node (lf 65424633258023) (lf 8265123239698251857992) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218653) (lf 909832140035276850) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329235005) (lf 7231970430594467725324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 9150449835259330035736) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114716) (lf 93464864047112) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577798375) (lf 1062957277017636932) (lf 16577798375) (lf 16577798375)) (node (lf 17249050873) (lf 8560117993903508357140) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 7231925408891845099558) (lf 10000375941)) (node (lf 19596607525) (lf 131953610063926) (lf 19596607525) (lf 19596607525)) (node (lf 129207314800843) (lf 1004392886789505044) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926084186217) (lf 909808493555515400) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140973575) (lf 3195235) (lf 8117414170323392626744) (lf 1140973575)) (node (lf 1974465) (lf 7379562420672666271798) (lf 1974465) (lf 1974465)) (node (lf 999917328870719638) (lf 1062954526426628132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 1062960569982205960) (lf 16577880279) (lf 16577880279))) (node (node (lf 702645114753925252) (lf 7896107262643771342864) (lf 9003074066341757288518) (lf 702645114753925252)) (node (lf 66524279136281) (lf 9150593980134220103758) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 882810542673657912) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 9002902897670079692812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280084) (lf 138548666662936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 111057050353672) (lf 516143) (lf 516143)) (node (lf 13282196226605860044872) (lf 1044943972181205062) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293443) (lf 7453376399873705295892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8560199068592405823526) (lf 13355835527)) (node (lf 15503646887) (lf 123158187999296) (lf 15503646887) (lf 15503646887)) (node (lf 7315431437) (lf 1004410478975811604) (lf 7315431437) (lf 7315431437)) (node (lf 17248952557) (lf 1098968476816801800) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 3457393) (lf 9002920936257845018680) (lf 1187857)) (node (lf 12685090995) (lf 138550948364346) (lf 12685090995) (lf 12685090995)) (node (lf 1549304248956272664) (lf 1004411579695415334) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8121032761) (lf 7305577262904345001996) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429905047) (lf 8264843990133075312664) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 8855419057754612645974) (lf 16711688377) (lf 16711688377)) (node (lf 1990891) (lf 1062972119954849848) (lf 1990891) (lf 1990891)) (node (lf 1007735) (lf 7305649324896429572116) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 136349911810076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 134148203995144) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 1062960575552520266) (lf 7315742795) (lf 7315742795)) (node (lf 3375377) (lf 6936723459416915230756) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1812045835) (lf 3260747) (lf 9002902914162754109482) (lf 1812045835)) (node (lf 58827831861259) (lf 136353267253326) (lf 58827831861259) (lf 58827831861259)) (node (lf 15101190289) (lf 1062954525352886292) (lf 15101190289) (lf 15101190289)) (node (lf 7718199347) (lf 990889780730806280) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 3473789) (lf 8560199080687033729084) (lf 3422724115)) (node (lf 12684927125) (lf 9150593972437638709312) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956382669815962) (lf 1004411579963850794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 7231871351402665394188) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278484) (lf 7084333434206809341976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399583387) (lf 105014769737770) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638241445) (lf 1099000917242314812) (lf 15638241445) (lf 15638241445)) (node (lf 2023647) (lf 9002776801278559600660) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 7896107269240841109532) (lf 1826977) (lf 1826977)) (node (lf 127008023060679) (lf 828739303625916428) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1044957723861254236) (lf 1941613) (lf 1941613)) (node (lf 3490077) (lf 8117396144929766834212) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 80273610948740) (lf 3260715) (lf 9002902910864219226148) (lf 80273610948740)) (node (lf 10805813401) (lf 113261375242286) (lf 10805813401) (lf 10805813401)) (node (lf 13490512069) (lf 1044912086343737356) (lf 13490512069) (lf 13490512069)) (node (lf 16175194347) (lf 891789696731021320) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957189) (lf 3342681) (lf 9002902918560800620594) (lf 1140957189)) (node (lf 11745452199) (lf 7084369475098456277038) (lf 11745452199) (lf 11745452199)) (node (lf 119861130453138) (lf 909832139095752740) (lf 119861130453138) (lf 119861130453138)) (node (lf 16980549875) (lf 1098981670956531720) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182728842672787832836) (lf 105562780467216) (lf 8707854102468317904964) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 117661569302606) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 990896933328093234) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 8117414146134136815628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 7896107267041817853976) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 105015708942344) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 1098986069003329604) (lf 16040911015) (lf 16040911015)) (node (lf 17249018097) (lf 7305757411287486660628) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 8707691956389057855526) (lf 13221666949)) (node (lf 1351813) (lf 109963645616186) (lf 1351813) (lf 1351813)) (node (lf 119860593516682) (lf 1004396185324437524) (lf 119860593516682) (lf 119860593516682)) (node (lf 1657395039200723052) (lf 1098959680723648520) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301723147) (lf 3178857) (lf 7305793459875714990136) (lf 5301723147)) (node (lf 32439284424723) (lf 9298023804341949300790) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510272585) (lf 1098968476817285156) (lf 6510272585) (lf 6510272585)) (node (lf 16577650871) (lf 1044956066809085960) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 123154966773776) (lf 9003056054142271029322) (lf 5838675991)) (node (lf 1405189058262908952) (lf 136353804124246) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1153045214564941984) (lf 891813887665029176) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664527037) (lf 9002920912068589207564) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230805) (lf 9150566928849641881624) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 122609640030216) (lf 1564847) (lf 1564847)) (node (lf 16712016103) (lf 1062972120894373958) (lf 16712016103) (lf 16712016103)) (node (lf 3178761) (lf 8560199058696801173524) (lf 3178761) (lf 3178761)))) (node (node (node (lf 891803995751956615) (lf 3260741) (lf 9003074048749571244070) (lf 891803995751956615)) (node (lf 15637733541) (lf 113263120072776) (lf 15637733541) (lf 15637733541)) (node (lf 12322920488879339945998) (lf 909832138022010900) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 1044926379994693640) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971784716) (lf 3178869) (lf 9003002001051137835064) (lf 1224996691971784716)) (node (lf 12685041829) (lf 9298276008120105762874) (lf 12685041829) (lf 12685041829)) (node (lf 51133398278219) (lf 1004423674323501094) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 9002677717688710758412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677910037) (lf 100065759117336) (lf 1677910037) (lf 1677910037)) (node (lf 12953526425) (lf 8855446081551400173658) (lf 12953526425) (lf 12953526425)) (node (lf 7852597349) (lf 882808887433527356) (lf 7852597349) (lf 7852597349)) (node (lf 909407) (lf 9002749779680795328532) (lf 909407) (lf 909407))) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13423386756) (lf 1004384090159480844) (lf 13423386756) (lf 13423386756)) (node (lf 7181262891) (lf 1099000918181838922) (lf 7181262891) (lf 7181262891)) (node (lf 3490065) (lf 7305712384087305895972) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885902347) (lf 3539277) (lf 7231952437086679138354) (lf 2885902347)) (node (lf 1342130966965346314) (lf 1835104) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131956429406408) (lf 1099000914557960212) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443662515) (lf 846777889042399240) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422773267) (lf 3383707) (lf 8560280145480326545468) (lf 3422773267)) (node (lf 846777896962130068) (lf 7896134315027861192776) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 53332555816989) (lf 1044940128319766570) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 7231889365801174908940) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 100065759117336) (lf 1946378259) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 76972189384712) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 909834889686761540) (lf 16443547845) (lf 16443547845)) (node (lf 9445859000902036996286) (lf 7453286327881157722132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 7896134290838605381660) (lf 1826971) (lf 1826971)) (node (lf 1035945575865450695) (lf 882782497342480396) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8389533805) (lf 1062977068226936936) (lf 8389533805) (lf 8389533805)) (node (lf 3440927) (lf 7231970443788607258660) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 8560136017098110894116) (lf 155653)) (node (lf 8191210140627507527822) (lf 136349911810076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646665) (lf 891789698409218060) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 1099005867393450088) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 3539279) (lf 7305793456577180106802) (lf 11476770955)) (node (lf 102266259726474) (lf 136353804124246) (lf 102266259726474) (lf 102266259726474)) (node (lf 131956429357200) (lf 1004400584444756004) (lf 131956429357200) (lf 131956429357200)) (node (lf 16309182643) (lf 990893079265738760) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 3539327) (lf 8117459212916736180292) (lf 10403094675)) (node (lf 1098981675520786580) (lf 123158724870216) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510321693) (lf 1098971775352168490) (lf 6510321693) (lf 6510321693)) (node (lf 9298289549712696230074) (lf 6936804511016068513804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85232590957988797898440714) (lf 8043618169236979400728) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1548349) (lf 105014366601224) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 1004418178778546244) (lf 7449944167) (lf 7449944167)) (node (lf 8658067521) (lf 9002812830075578630164) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 8560235096289913225252) (lf 4630585349)) (node (lf 12953329817) (lf 138550143057966) (lf 12953329817) (lf 12953329817)) (node (lf 6107553867) (lf 1062926485121916940) (lf 6107553867) (lf 6107553867)) (node (lf 16040943791) (lf 1098955282677071880) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 3318163) (lf 9002956961756329164850) (lf 702640716170477700)) (node (lf 96218744414351) (lf 9150449847353957941294) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151175) (lf 1004418176631062564) (lf 5839151175) (lf 5839151175)) (node (lf 1135043461982863588) (lf 1062957271447273480) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657363) (lf 119856431841296) (lf 9002920943954426413126) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 138552290541646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 1062954527366152242) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 7453367388276404027404) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537319477269) (lf 9298059816646293913624) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472861) (lf 107764957872136) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908841) (lf 945864786217418822) (lf 1908841) (lf 1908841)) (node (lf 17248821441) (lf 8707709960891962720276) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543577607) (lf 3277117) (lf 9002857875967457067046) (lf 1543577607)) (node (lf 1324087980348203014) (lf 136351925076026) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7315480645) (lf 860288693830090772) (lf 7315480645) (lf 7315480645)) (node (lf 16175194349) (lf 846766893925957640) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892722831) (lf 3539307) (lf 9002893914660080746552) (lf 13892722831)) (node (lf 1378164162030886930) (lf 9150593966940080570422) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 8120885273) (lf 1004403883113906214) (lf 8120885273) (lf 8120885273)) (node (lf 66528440295481) (lf 1099008059235991560) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893319) (lf 6715317487938654404632) (lf 9003074085033454960744) (lf 10268893319)) (node (lf 106115288719513) (lf 138553095848026) (lf 106115288719513) (lf 106115288719513)) (node (lf 942187) (lf 945860937456959544) (lf 942187) (lf 942187)) (node (lf 9445872513900345000124) (lf 9003056020057410568204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682645) (lf 100066027552796) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 127556167467016) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241481) (lf 1004418179181199434) (lf 15638241481) (lf 15638241481)) (node (lf 3326217) (lf 8707854076080038838292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 7231970447087142141994) (lf 9739988966106397196292)) (node (lf 1908901) (lf 131954818023496) (lf 1908901) (lf 1908901)) (node (lf 16040714439) (lf 1004418175557320724) (lf 16040714439) (lf 16040714439)) (node (lf 8255348851) (lf 909820588183601160) (lf 8255348851) (lf 8255348851))) (node (node (lf 10805715085) (lf 3342709) (lf 8560172059089269456956) (lf 10805715085)) (node (lf 16443138197) (lf 113262583201856) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139083) (lf 860285396771553322) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 7305649320498383061004) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31338296188937) (lf 1245208) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064487979) (lf 9298276029010826690656) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 990895278490615868) (lf 7315693605) (lf 7315693605)) (node (lf 2105567) (lf 8707610881700160389140) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 7379562406379015110684) (lf 221199) (lf 221199)) (node (lf 12027736550504854519879) (lf 1004393985764278284) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15906726059) (lf 1062964973599031378) (lf 15906726059) (lf 15906726059)) (node (lf 3277077) (lf 8707664933691781955620) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1161938600137375748) (lf 3326245) (lf 7453367401470543560740) (lf 1161938600137375748)) (node (lf 6509830173) (lf 9150593952646429409308) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 1004413776973873164) (lf 7047028807) (lf 7047028807)) (node (lf 138554573168868) (lf 666609712007053320) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476885643) (lf 3277139) (lf 8560172053591711318066) (lf 11476885643)) (node (lf 1053944579064422538) (lf 136354072559706) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1522279352254513235) (lf 860290893927120932) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 13724936103172250681444) (lf 882808885621522440) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161207443) (lf 83572547584016) (lf 8117477227315245695044) (lf 14161207443)) (node (lf 65424767508531) (lf 8043744296414825070664) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103322218715) (lf 1004410480989077554) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492541) (lf 8560117989505461846028) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698127515) (lf 8043645190834743672856) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 91265840758792) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 1044942878508122180) (lf 7986798631) (lf 7986798631)) (node (lf 8657969249) (lf 7453313349478921994260) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 8707908128071660404772) (lf 2483200005)) (node (lf 15101075617) (lf 113261912113206) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 1099000914021089292) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 828743699054886920) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771370446980) (lf 3490145) (lf 9003056040948131495986) (lf 85771370446980)) (node (lf 1974447) (lf 9150593962542034059310) (lf 1974447) (lf 1974447)) (node (lf 135804116164759) (lf 1044940127917113380) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130791) (lf 1062958370958917640) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537345173) (lf 100065222246416) (lf 8707854103567829532742) (lf 10537345173)) (node (lf 1515577) (lf 8265123242996786741326) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1098983324385181746) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 9002893890470824935436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569869) (lf 119856968712216) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 108858027065352) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 1004423676470984774) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 9002893904764476096550) (lf 4764852231)) (node (lf 11745419399) (lf 1572928) (lf 11745419399) (lf 11745419399)) (node (lf 7315480589) (lf 1004406080929234964) (lf 7315480589) (lf 7315480589)) (node (lf 141303419347177) (lf 990882084149297160) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706439) (lf 3285391) (lf 8117477220718175928376) (lf 13892706439)) (node (lf 12550824083) (lf 9150449853951027707962) (lf 12550824083) (lf 12550824083)) (node (lf 8120770585) (lf 882796792805621798) (lf 8120770585) (lf 8120770585)) (node (lf 8121131065) (lf 6789068428839538032652) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642899) (lf 85772107743256) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 136355548954736) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990885) (lf 1044936275599810616) (lf 1990885) (lf 1990885)) (node (lf 1056891) (lf 6789140490831622602772) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 1277980) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559293) (lf 129749620613128) (lf 17248559293) (lf 17248559293)) (node (lf 16712016073) (lf 1044946177043005514) (lf 16712016073) (lf 16712016073)) (node (lf 3244301) (lf 9003074038853966594068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205143287027277830) (lf 3162443) (lf 8707746001783609655338) (lf 9740205143287027277830)) (node (lf 1400875) (lf 117661569302606) (lf 1400875) (lf 1400875)) (node (lf 16174932169) (lf 1044940126843371540) (lf 16174932169) (lf 16174932169)) (node (lf 7986896947) (lf 891810587452260360) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 3219847) (lf 8560181066288524214332) (lf 1204243)) (node (lf 12416491669) (lf 136352327729216) (lf 12416491669) (lf 12416491669)) (node (lf 8191345281055680184474) (lf 1004410480452206634) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 8707601870102859120652) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 136349643374616) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 122605479125012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 1062954528037240892) (lf 15906709733) (lf 15906709733)) (node (lf 2056415) (lf 7231889370199221420052) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 9298023790048298139676) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511622) (lf 801717705861644300) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16846250155) (lf 1099000918718709842) (lf 16846250155) (lf 16846250155)) (node (lf 3375389) (lf 7305739405685070168100) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 9002893903664964468772) (lf 1138823)) (node (lf 4362346513) (lf 102266258800686) (lf 4362346513) (lf 4362346513)) (node (lf 4899512329) (lf 990896930777956364) (lf 4899512329) (lf 4899512329)) (node (lf 7449960527) (lf 828739301008310280) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 3211609) (lf 8117459203021131530290) (lf 1155085)) (node (lf 11142112669538808283150) (lf 138553498501216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512453668972421138) (lf 891817740586237988) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1675407239156768868) (lf 990895278289027080) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 7748434236364146507923) (lf 95667175669776) (lf 8560235113882099269700) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 8855446071655795523656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 909824987639660594) (lf 138553499295962) (lf 138553499295962)) (node (lf 68726792364093) (lf 7305757406889440149516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 9298023787849274884120) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 105015306240008) (lf 12953559227) (lf 12953559227)) (node (lf 15638257863) (lf 1062957271447494724) (lf 15638257863) (lf 15638257863)) (node (lf 17249050865) (lf 8707691946493453205524) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 8707664934791293583398) (lf 11074117765)) (node (lf 160535408844804) (lf 136351656640566) (lf 160535408844804) (lf 160535408844804)) (node (lf 120410416439435) (lf 860278798225293332) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 990873288056143880) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 3260771) (lf 8560136028093227171896) (lf 3154255887)) (node (lf 1974417) (lf 105565330604086) (lf 1974417) (lf 1974417)) (node (lf 1108007568553951382) (lf 1062939679261450276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 1098989367538040840) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 113259361976336) (lf 8560280153176907939914) (lf 1237015)) (node (lf 66524816023577) (lf 9298276019115222040654) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 882806688410271800) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653501) (lf 8117477196528920117260) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280076) (lf 8265105198911463276568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 122609103093768) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860028488) (lf 1044957722384859206) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3318163) (lf 8560181044298291658772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 9002920926362240368678) (lf 11208417415)) (node (lf 1035927981531652230) (lf 131954281152576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315628045) (lf 891817739512496148) (lf 7315628045) (lf 7315628045)) (node (lf 17248952557) (lf 846767993437601800) (lf 17248952557) (lf 17248952557))) (node (node (lf 9346855575561) (lf 3482023) (lf 8707809059874974351416) (lf 9346855575561)) (node (lf 12416606373) (lf 8265123232001670463546) (lf 12416606373) (lf 12416606373)) (node (lf 1549304248285069336) (lf 1004413778718703654) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 136905775554793) (lf 7453151215494289850380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026202252887867526) (lf 9150287705672744402968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515673) (lf 8855446079352376918102) (lf 1515673) (lf 1515673)) (node (lf 133056612319460) (lf 1098983324787834936) (lf 133056612319460) (lf 133056612319460)) (node (lf 1007727) (lf 7453223277486374420500) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 138548935098396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259681832964) (lf 134155384815624) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7315742763) (lf 1062960569982378058) (lf 7315742763) (lf 7315742763)) (node (lf 3408145) (lf 8707610890496253411364) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885787659) (lf 3342667) (lf 8560235099588448108586) (lf 2885787659)) (node (lf 1342104577880973322) (lf 138552290541646) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16175079625) (lf 1062930883168428052) (lf 16175079625) (lf 16175079625)) (node (lf 16577896691) (lf 1044932977064558600) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 3506557) (lf 8707773033276978577468) (lf 5570207763)) (node (lf 16443220133) (lf 9150666030031676768320) (lf 16443220133) (lf 16443220133)) (node (lf 1810525) (lf 909832139498405930) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 7305658327697637818380) (lf 16980599019) (lf 16980599019))) (node (node (lf 101165338640532) (lf 9150368770466037219352) (lf 101165338640532) (lf 101165338640532)) (node (lf 138001394393259) (lf 107764958093380) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443613413) (lf 891820491177246788) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 6789203541226405904404) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 8043681221830785957916) (lf 1269911) (lf 1269911)) (node (lf 118210990497927) (lf 1004403881369075724) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930667) (lf 1062970465587028060) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522845) (lf 8560118002699601379364) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 8117477209723059650596) (lf 1089541)) (node (lf 10805813393) (lf 1425454) (lf 10805813393) (lf 10805813393)) (node (lf 15638012103) (lf 1044940126306500620) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 909804095508938760) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946296333) (lf 3391835) (lf 8560199075189475590194) (lf 1946296333)) (node (lf 11745452175) (lf 100067235512366) (lf 11745452175) (lf 11745452175)) (node (lf 133055269986450) (lf 909817291058266148) (lf 133055269986450) (lf 133055269986450)) (node (lf 139104933028069) (lf 891820483057057800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1243008891927830546) (lf 109960827043856) (lf 8707908145663846449220) (lf 1243008891927830546)) (node (lf 100617327796375) (lf 119860592590926) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944732) (lf 1004423675128807474) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852565098911132447113276) (lf 8560136003903971360780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15944730714125) (lf 8043681219631762702360) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 101161445556232) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 1099000917779185732) (lf 16577781959) (lf 16577781959)) (node (lf 17249018081) (lf 7453331363877431509012) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 7231970444888118886438) (lf 13221798021)) (node (lf 1876133) (lf 113262180548666) (lf 1876133) (lf 1876133)) (node (lf 128656686538890) (lf 801722101760671764) (lf 128656686538890) (lf 128656686538890)) (node (lf 1657395039200723048) (lf 747687700647411720) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723143) (lf 3211625) (lf 7453367412465659838520) (lf 5301723143)) (node (lf 63225878470707) (lf 109963377180726) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967255) (lf 860280998456541222) (lf 8120967255) (lf 8120967255)) (node (lf 9150697582724241866934) (lf 1062970465587003400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 136349106503696) (lf 9003074068540780544074) (lf 3691175955)) (node (lf 1405189058732695576) (lf 138552827412566) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 843877) (lf 1004411580903374904) (lf 843877) (lf 843877)) (node (lf 139104664395965) (lf 8560235083095773691916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 9298140881439586730008) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 120959097602056) (lf 1581121) (lf 1581121)) (node (lf 15638257865) (lf 1098987173548294214) (lf 15638257865) (lf 15638257865)) (node (lf 3211529) (lf 8707773011286746021908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 7231925411090868355114) (lf 13745036271623)) (node (lf 1515687) (lf 1638472) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339913230) (lf 909808494965243924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974505) (lf 1062940778772611080) (lf 1974505) (lf 1974505))) (node (node (lf 1224996691971784712) (lf 3195253) (lf 8707908139066776682552) (lf 1224996691971784712)) (node (lf 12685041813) (lf 109964048269376) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357895706) (lf 1044940128051331110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 6567779557548658819084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619751945) (lf 102264782405656) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 9298167939321234718810) (lf 16711688377) (lf 16711688377)) (node (lf 7047258181) (lf 891816086688284732) (lf 7047258181) (lf 7047258181)) (node (lf 115457138689183988937637950) (lf 6789149498030877360148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 9150404801462079504412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125357748953220) (lf 860277698176778252) (lf 125357748953220) (lf 125357748953220)) (node (lf 109412288176133265261412394) (lf 1004423677276291154) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522833) (lf 7453286336677250744356) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033517067) (lf 3359055) (lf 9002839868166017318962) (lf 5033517067)) (node (lf 102816082649227) (lf 1966192) (lf 102816082649227) (lf 102816082649227)) (node (lf 123159128375440) (lf 860278799299035172) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577880275) (lf 882806686598234120) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 3408255) (lf 8707854098070271393852) (lf 5570256915)) (node (lf 1098981675520901284) (lf 8043708267617806041160) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8389369947) (lf 1044928579018416170) (lf 8389369947) (lf 8389369947)) (node (lf 16846315707) (lf 8560054939110678544396) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 8264961083723387158552) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 122604941836296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547813) (lf 909834883244310596) (lf 16443547813) (lf 16443547813)) (node (lf 2105473) (lf 7748434233061047418900) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 8265069172313467502620) (lf 1237135) (lf 1237135)) (node (lf 963883583378350214) (lf 882810539720867852) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13429788193594314408036) (lf 1062977062656868447) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473695) (lf 7305757420083579682852) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 8707709969688055742500) (lf 90119)) (node (lf 2214830105) (lf 138548935098396) (lf 2214830105) (lf 2214830105)) (node (lf 4899528773) (lf 1004411577950584844) (lf 4899528773) (lf 4899528773)) (node (lf 131957302051044) (lf 1099008064269221996) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624254603) (lf 3162451) (lf 7453367409167124955186) (lf 13624254603)) (node (lf 128655344124075) (lf 138552827412566) (lf 128655344124075) (lf 128655344124075)) (node (lf 1728595) (lf 860288694903832612) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1044936275599491080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 5756068777307456864272) (lf 8560181070686570725444) (lf 12013707411)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 882803388063408178) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 7231952416195958210572) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 9297996766251510611992) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 90166329114632) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 990899682979577924) (lf 7047274567) (lf 7047274567)) (node (lf 8658034801) (lf 6936804515414115024916) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 8707809048879858073636) (lf 1409392645)) (node (lf 15100813465) (lf 102266795671606) (lf 15100813465) (lf 15100813465)) (node (lf 7181295691) (lf 1062972117002059788) (lf 7181295691) (lf 7181295691)) (node (lf 16040911055) (lf 738671705165299720) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 3375457) (lf 8560280139982768406578) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151127) (lf 990896932388569124) (lf 5839151127) (lf 5839151127)) (node (lf 8121147447) (lf 1098986069003108360) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 123154966773776) (lf 8560235114981610897478) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 8043744299713359953998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 1062947375842844722) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 8117450174931155845132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 113259898847256) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 107758515421192) (lf 16980091037) (lf 16980091037)) (node (lf 66527500755017) (lf 945864779774967878) (lf 66527500755017) (lf 66527500755017)) (node (lf 9482761497348356702400) (lf 7305793440084505690132) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 7305793449980110340134) (lf 2617319431)) (node (lf 1324114368627269638) (lf 138550948364346) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5033730061) (lf 828743701672427540) (lf 5033730061) (lf 5033730061)) (node (lf 16175194345) (lf 882795691481792520) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 3195245) (lf 8560181064089500958776) (lf 11745222795)) (node (lf 12550856883) (lf 9150666024534118629430) (lf 12550856883) (lf 12550856883)) (node (lf 8120967241) (lf 860290894061338662) (lf 8120967241) (lf 8120967241)) (node (lf 8658034805) (lf 6051198665889813790732) (lf 8658034805) (lf 8658034805))) (node (node (lf 12282175639) (lf 6862891440528599253016) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 131956428636256) (lf 136902151184567) (lf 136902151184567)) (node (lf 1594336947366314084) (lf 1004418177973239864) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 9445872513899808129212) (lf 9003074034455920082956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638221) (lf 102265050841116) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705568800) (lf 127550328922120) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803273) (lf 990902981514461258) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457291) (lf 9003001981259928535060) (lf 3457291) (lf 3457291)))) (node (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 8560136020396645777450) (lf 79791760533807327459983364)) (node (lf 15637880997) (lf 136352864600136) (lf 15637880997) (lf 15637880997)) (node (lf 13893165199) (lf 990896931314827284) (lf 13893165199) (lf 13893165199)) (node (lf 7852679251) (lf 1044928579017981960) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 3252619) (lf 8707746011679214305340) (lf 10805715085)) (node (lf 12685090981) (lf 7896134310629814681664) (lf 12685090981) (lf 12685090981)) (node (lf 121510733373595) (lf 860288695306485802) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186360) (lf 7453223273088327909388) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214797321) (lf 117657945423896) (lf 2214797321) (lf 2214797321)) (node (lf 33539064487963) (lf 9298276037806919712880) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852564549) (lf 1004423675799896124) (lf 7852564549) (lf 7852564549)) (node (lf 2105535) (lf 9002758786880050085908) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 105563585773596) (lf 778255) (lf 778255)) (node (lf 12027664488512367419398) (lf 860280996711710732) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040943819) (lf 1062964968028889170) (lf 16040943819) (lf 16040943819)) (node (lf 3293461) (lf 9002812838871671652388) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 8117450188125295378468) (lf 1106053)) (node (lf 2214797329) (lf 9150666010240467468316) (lf 2214797329) (lf 2214797329)) (node (lf 4899528713) (lf 945860934504169484) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 738667307118723080) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3293523) (lf 8707746006181656166450) (lf 13624369291)) (node (lf 1433647) (lf 138553095848026) (lf 1433647) (lf 1433647)) (node (lf 1522266157846519826) (lf 882810541331480612) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1675407239156768882) (lf 891816085010481160) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 12013756563) (lf 8264825971336519286800) (lf 8560199085085080240196) (lf 12013756563)) (node (lf 65424767508503) (lf 8265105225299742343240) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709890977949) (lf 891817741525762098) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366109) (lf 8707691942095406694412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 8265006119719660945432) (lf 12550627475) (lf 12550627475)) (node (lf 1423172670715281436) (lf 122606686879752) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (node (lf 8657969217) (lf 7748461254658811691028) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 9003056033251550101540) (lf 4630683653)) (node (lf 1351717) (lf 1490998) (lf 1351717) (lf 1351717)) (node (lf 58829174300683) (lf 860277698713649172) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 846758097832804360) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798148) (lf 3514795) (lf 9003074055346641010738) (lf 85771571798148)) (node (lf 16174669969) (lf 102266795671606) (lf 16174669969) (lf 16174669969)) (node (lf 135804116066455) (lf 1044925280483532836) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 1098987168514752520) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 105562780467216) (lf 8707908146763358076998) (lf 10268876933)) (node (lf 35737953558553) (lf 8855419053356566134862) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 1098976173398679602) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 8560181039900245147660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85835946946058649289785356) (lf 123155503644696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 122608834625544) (lf 516155) (lf 516155)) (node (lf 13282160193960349040712) (lf 1044943972181000255) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3219847) (lf 8707745989688981749780) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 8707755006783841157158) (lf 4765048839)) (node (lf 15503581351) (lf 117660629778496) (lf 15503581351) (lf 15503581351)) (node (lf 7315628101) (lf 882810540257738772) (lf 7315628101) (lf 7315628101)) (node (lf 16175177961) (lf 1044925280483049480) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892968591) (lf 3375473) (lf 8560199078488010473528) (lf 13892968591)) (node (lf 16308986035) (lf 113262180548666) (lf 16308986035) (lf 16308986035)) (node (lf 1549304248956272712) (lf 1004410480183771174) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8658034793) (lf 6936642381429482881036) (lf 8658034793) (lf 8658034793))) (node (node (lf 12282159239) (lf 7895909108658213191704) (lf 12282159239) (lf 12282159239)) (node (lf 1581241) (lf 138555109113976) (lf 1581241) (lf 1581241)) (node (lf 1925351) (lf 1044957721445335096) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 6936714443421567451156) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730837) (lf 117658213859356) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248559289) (lf 129757338238984) (lf 17248559289) (lf 17248559289)) (node (lf 9150666052579048063176) (lf 1044946171204460618) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293453) (lf 6567788577942053109796) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143287027277828) (lf 3195211) (lf 9002893906963499352106) (lf 9740205143287027277828)) (node (lf 32438747488267) (lf 119860592590926) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893181585) (lf 1044916484390510612) (lf 13893181585) (lf 13893181585)) (node (lf 8255332435) (lf 909824986230177800) (lf 8255332435) (lf 8255332435))) (node (node (lf 1543675923) (lf 3391869) (lf 8707755018878469062716) (lf 1543675923)) (node (lf 16443187365) (lf 138551351017536) (lf 16443187365) (lf 16443187365)) (node (lf 9224371956933029675162) (lf 891817740988891178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266875) (lf 9002749775282748817420) (lf 8255266875) (lf 8255266875))) (node (node (lf 828750302635278484) (lf 138548666662936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 105014367084580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 1062972120223285308) (lf 16443580645) (lf 16443580645)) (node (lf 2056383) (lf 7305676346494193844244) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 7600959364060951412764) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 1004400582834143244) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 1044956072647655516) (lf 15772246187) (lf 15772246187)) (node (lf 3391773) (lf 7453313358275015016484) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 8560181053094384680996) (lf 1204359)) (node (lf 6509830161) (lf 105564793733166) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 990868890211549196) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927727) (lf 846753699786227720) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140957195) (lf 3277145) (lf 8560181060790966075442) (lf 1140957195)) (node (lf 11142328850567594852366) (lf 136355548954736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092909203) (lf 891802892548751396) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 1044938474622779400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 100065222246416) (lf 8707809066472044118084) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9150593976835685220424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 1004413779524010034) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672658419804) (lf 7453331359479384997900) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 7600959361861928157208) (lf 14698373275) (lf 14698373275)) (node (lf 106115557187741) (lf 97862910623752) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638257831) (lf 1062972120760156228) (lf 15638257831) (lf 15638257831)) (node (lf 17249050849) (lf 9002839851673342902292) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 9002812839971183280166) (lf 13221601413)) (node (lf 160535408844804) (lf 138550679928886) (lf 160535408844804) (lf 160535408844804)) (node (lf 129206509461643) (lf 1004393986301149204) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 1044916484389896200) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 3309923) (lf 8707709980683172020280) (lf 5301739535)) (node (lf 131954281660560) (lf 8265006136212335362102) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553853078) (lf 1062972118612672548) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 1062964968028782600) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910023) (lf 7896134284241535614992) (lf 8707854105766852788298) (lf 1677910023)) (node (lf 1405158271937331224) (lf 119861129461846) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 17248821469) (lf 1004410481391730744) (lf 17248821469) (lf 17248821469)) (node (lf 141304224522429) (lf 8560199054298754662412) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86322065875085) (lf 9150548914451132366872) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 115461539381256) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 1062958376529264710) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326211) (lf 9002902902068126203924) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 8560280133385698639910) (lf 13355901063)) (node (lf 1368229) (lf 136352327729216) (lf 1368229) (lf 1368229)) (node (lf 1495254456089526340) (lf 891794096455729172) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1974509) (lf 882796790993436680) (lf 1974509) (lf 1974509))) (node (node (lf 18143082815497) (lf 3506545) (lf 8560280143281303289912) (lf 18143082815497)) (node (lf 12416606357) (lf 9298140900131284402234) (lf 12416606357) (lf 12416606357)) (node (lf 12691900407449786056728) (lf 945860936248999974) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 136905775456441) (lf 8559955859918876213260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 9297861658262689251352) (lf 1253401) (lf 1253401)) (node (lf 2039993) (lf 9150593984532266614870) (lf 2039993) (lf 2039993)) (node (lf 1876069) (lf 1098979471933562936) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 8560027921910960783380) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 9297942725255005323292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571875973) (lf 860268902083624972) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960491) (lf 1062972121162809418) (lf 7449960491) (lf 7449960491)) (node (lf 3440913) (lf 6789203550022498926628) (lf 3440913) (lf 3440913)))) (node (node (node (lf 5033271307) (lf 3391821) (lf 8560280135584721895466) (lf 5033271307)) (node (lf 1342130966965370923) (lf 1753174) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 15101141137) (lf 1062972117538930708) (lf 15101141137) (lf 15101141137)) (node (lf 16846332147) (lf 1062947375842476040) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422740499) (lf 3539325) (lf 8117513251714218213436) (lf 3422740499)) (node (lf 16443220117) (lf 9298276011418640646208) (lf 16443220117) (lf 16443220117)) (node (lf 6510321755) (lf 909820589593149482) (lf 6510321755) (lf 6510321755)) (node (lf 16980599003) (lf 8707610877302113878028) (lf 16980599003) (lf 16980599003))) (node (node (lf 101165808427158) (lf 6863008534118911098904) (lf 101165808427158) (lf 101165808427158)) (node (lf 102816351084699) (lf 122608834625599) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 891820484734795844) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 7231925398996240449556) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 8265042150715703230492) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 860290892316508172) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194667) (lf 1062972122370768988) (lf 7584194667) (lf 7584194667)) (node (lf 3359007) (lf 8707691955289546227748) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 872488965) (lf 3326251) (lf 8560199067492894195748) (lf 872488965)) (node (lf 12953329821) (lf 117659421818926) (lf 12953329821) (lf 12953329821)) (node (lf 15638012101) (lf 1044912086343999500) (lf 15638012101) (lf 15638012101)) (node (lf 16175194319) (lf 990868890009567240) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 9002920932959310135346) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 9150404811357684154414) (lf 16040452267) (lf 16040452267)) (node (lf 133055538421906) (lf 1004413778584485924) (lf 133055538421906) (lf 133055538421906)) (node (lf 16980582645) (lf 909834881834975240) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243006692703223812) (lf 113259361976336) (lf 9003056050843736145988) (lf 1243006692703223812)) (node (lf 135801968418983) (lf 123159127523406) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295900) (lf 1044932977064665138) (lf 138553499295900) (lf 138553499295900)) (node (lf 114852675792886373586534460) (lf 8707709956493916209164) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025429) (lf 8265042148516679974936) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021021) (lf 122607894986760) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 909835989198389318) (lf 16577781927) (lf 16577781927)) (node (lf 17249018049) (lf 7748479269057321205780) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 882795696851353733) (lf 3391803) (lf 7305757421183091310630) (lf 882795696851353733)) (node (lf 1368103) (lf 1523770) (lf 1368103) (lf 1368103)) (node (lf 128657491845258) (lf 860285395295158292) (lf 128657491845258) (lf 128657491845258)) (node (lf 1657395039200706664) (lf 765702099425329160) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 3260777) (lf 8117450199120411656248) (lf 5301985295)) (node (lf 1378133375436873746) (lf 9150485880549023481910) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 6510272537) (lf 860285396503117862) (lf 6510272537) (lf 6510272537)) (node (lf 2039929) (lf 1098999263142838280) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 8265105194513416765456) (lf 8707908153360427843666) (lf 5838659603)) (node (lf 12953526455) (lf 123159932829786) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 909832140437930040) (lf 942181) (lf 942181)) (node (lf 139104127525053) (lf 8560280119092047478796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230797) (lf 8855446045267516456984) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568160) (lf 120952655151112) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803301) (lf 1098987168514957382) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227913) (lf 9002920916466635718676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 9002812842170206535722) (lf 40133852209159)) (node (lf 1908903) (lf 117661166649416) (lf 1908903) (lf 1908903)) (node (lf 13893198023) (lf 1004413777510744084) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 1098969576328445960) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971768328) (lf 3228021) (lf 9003074058645175894072) (lf 1224996691971768328)) (node (lf 16443220147) (lf 7896107289032050409536) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439179) (lf 1062972118746890278) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 6789140486433576091660) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184537) (lf 9298276025712291807322) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258149) (lf 909830485197799484) (lf 7047258149) (lf 7047258149)) (node (lf 2105595) (lf 7231871355800711905300) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 102265050841116) (lf 270363) (lf 270363)) (node (lf 125357748953220) (lf 738667311078342668) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040960235) (lf 1044950575089516626) (lf 16040960235) (lf 16040960235)) (node (lf 3391763) (lf 7748434241857140441124) (lf 3391763) (lf 3391763)))) (node (node (node (lf 80396297311661228071944203) (lf 3408207) (lf 8117414167024857743410) (lf 80396297311661228071944203)) (node (lf 129205167055019) (lf 2031736) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955221397648) (lf 1004393987374891044) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880243) (lf 891813885987192840) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3441023) (lf 8707908141265799938108) (lf 5570453523)) (node (lf 1098981675520901268) (lf 8265069196502723313736) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6241869853) (lf 1062942977796333610) (lf 6241869853) (lf 6241869853)) (node (lf 16846250203) (lf 7231925394598193938444) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 8855256894083166552088) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 105013292728328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369543845) (lf 1004413780731969604) (lf 15369543845) (lf 15369543845)) (node (lf 8658067577) (lf 8117369114535909539860) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 117658213859356) (lf 1564823) (lf 1564823)) (node (lf 1035941177416278150) (lf 882782499154460684) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104396091627) (lf 1062977070374420584) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490079) (lf 7453331372673524531236) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p37878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463e296918ea4830ed492052438a5649628bfc3b724850d461a8917ea41f085c90751c78f22471a911c5db244547d634291f4a52715948d4519f806e467a8c3c3b7230d456e288915a854f0eec15344698a6211a2193c3b9064d0cae1dc832a87070edc1c1437d876e0df21bdc3b706f50a9604482a4897314bc25c44b78a5e12da25ac52f09690c961dc832486530ee419444b18a5e12c2259c52f09650f461da83d08a7714ac29d44f38a5a13ca277c52d09dd13b629684ec89e314b42785275869a49d28ccc52f233146961dc91a4a52300dc8b3528f80764592946c2c32517480c09047f98ff207a2933c02f07a923a69338120906b23a441a528980a20812943c691250b0f5442e88e2a507196c47145978b3e165c3705281844e05da93fc5ff0c02155293ec195231d49ee02c8420a4f301642d08402a4ef1be437982d08197032c063801aa4eb0ee43588147065149ce37b85110e8906ce0be81b28feb214c3fa52718df20df230dc61d0c361552937c3b9028e0c9271ad26f1c6a06ac0d68e0c9c6b38d40d38e1ea4df38bc70b81a91d2949b614d82869e7711142298f3aa4d71d843b48740a4d300bc08f9267a43a0f52931c68524c5499629786b707e612da931c11309394986019918ca4bf14ac11387970a750dfe1db837ea4bb07ac92dc1f502dd4966113853aa4af175403a854704f222e440fc847103d495601e83e0a4a7492c10d81f503ad4946084849ea49f0b4400d827d03260e02926c52d0a5e12622cdc59f0b361dea925c21b02dd4926502924795a20e1c576524582121272921c6f906fd47063ca91c0a4831e641e8523f8b0e01242d8923d80d648ee46087c3914a1f0a8bfc3b5044a0e8c1e84821a2fe208291cc0b5053116362c6866d0626151c12487b911710e061db8380a46f0edc37c8380a46b062c0ec52338bde024414552318a261212917c55d0b6148b631486250aa948ae25284d49e8301d413d4f35884211942014f2b899a2c3a58bc4c5097e130c58b4f2782d205847664f259e4a3cac79384451e813cae7928f3508863caa7b5c4171e7315741ea4f3588923c9679c8f35089e3c92730ce6102c23daa914c7690ebe1b9a913c7810e31446e2258447223548960f581f502e1488e03e827a90bb229442e522183d607d40bb521f81ea00b48cd87e7a32a047a32dc8a50fcd192632d86490ef5487642f87e9908e1fa290dc44f08a2388a90cc54f0aa21c1290bc3b50f4a08b41e852158f321d1a909c613076602d414b521191de23c4468520f8a461e3429a520d8ac2482e0118234a41315942ea8075235209e4903c8171005481633480f3023e0b0c901c8290fc148068ef87930ef547fe298852f08051b760b481611f111b5e36b86dd0ef547f60b0811ea3f701f413c482991d620a28fcc5fb152947de8fb85690aca44828fbd0130ac240520bcc5550d2e180a0bac17503da05e28fac11309410c561d88314a3e71ef442b51c7875a471a8f8c053019e100a8f7c087087547b60c68189087547ae47d8820a3d3148c29a81b111521fbe47887eea3cf08948f2c14902ed478e31e91e1a2fe21f28efc6f523bb1bcc2aa40af8bce18b2055c0ab002202ba8edc087087947662f584390df615528ebc1e501b5475637b85110e8d474e0bf84dca3a3021c21f51cf8ada47362f18606a397148c10c91c70a6a472642788ad915e22b28e3c219078d4716019917b0035470e0a38225068a05da8e0c61b0ef50f7629683b70e061dea0eec03b07b9076e0ed81eb03b946fe0798120846f157c11b51bd8b1e013c1f551bb844605da8dcc235236f01a48dac8050f7b23b43de51b381d202a28d8c19b235f1364374c7070a391b9637487610dc946b63d58854a3571c3c34951a9805208e242cc8591193239c46451a78e221a4a3dac85d0f6a202c11a51a58d76054c19451a3900608d2436c86d11d6200a8d0c02b0ad608d28cfc54d07c1193632686410ef5467607a8120a33715a411c51998d76054c25a51978242465640487e5919a1f928c9c6d50db21dea8c8c03707b9463e37b84eea31b0214052518b8bde024421e518985ea0b6c7c251878e020df28c2c08505360a228bdc1050206081240ac82911d6236a407d17b101d1d2e298862b08d11d263a4875f0e951ee63dc8814a307204c434c8a510d146063ae863d11f245fe47d88ce90c323ac43647ab8f5621828bec86122f723ac45d487991aa21e240bc8eb102d45e62bb83e0a2ef21a42d887b5118122360a482048f631ec444651758b0e0fa28b9c01d22e315fc1f048bd8b621ebe3d788bca2df16c42a1868aa2db095c824482d8f6220b2431c7af10c545ae43888e7111545a63c0863ca2cf15c420f83dca2cb15ec1f0482b91d6203a40cc82b11ce20628b1c5890b61458645587d991aa1f62306c14d02a2006a304c60d0a9618228afc14f0296006a8aec1450286006a8adc6f7031a13ba8acc0b501b90f161d683c4854b0a94142515783da07d40ec5155a2aa42fc22390cca2ab112c22890bca2a7086c0a38176a2a3454486884532179454622684472185438e22990e2a29f156c365868a9e373c6c78f845121f93c6e229844f1e3545363b3875f03160dfa8a5c05100aa08128a4c03707c1451e8a39149003e008c7635149a28e389c0148e0ca28f0084013802d1c1d) (ReplayFast.packedGroup 6 0xd949c9c5d51e814e463e68806a71f0214142538d823e465411b538b8822161c02483eaa71300b49c3c11f270b465411a53838812161c917538187760ed415b537f8b2a10029bec67301fe12429bdc7670eea1b8a9bcc8b910114dde33c9250a6eb184c31d5373875e1bb440044b99066212224bc55107fe125c25c467f8d0619fa9b8c02d04614dbe2bd9190a6db089c0a4853b26d71d8425b53698f521f8408f5367817e4b929b2c7b10a8d4d8e0a48170a6c3104c917535f804615a49aec06b26b746d411a53598f3a1b8a060c0c10186006a9abc79d26a54a7694e83c6a6ab05f4376836ca6a7088429d4885910a21440b491c6862f085c98041418d52050418b47f58a121fd29a8c56b07a91fd61c587f4a69f457c00d82c906514d36308863aa38b02148e25341a3f22a42795c33302721a9c18b4b5796ae4374366914496af1b2436990de936b131459c499f962e27044cf84c113692c5e58b8f2b16ad2c465498a63099a25a24dbd3411361266e4cd84c9136d266e9a68b110996266a9a6c4bd097e268a4dbc4c7097626da89bc18703a5443679288ed221a114c89b534b8222043410253498bf62a629a3c96f0bf625aa9a2c5030a0a255a9a1c4c916114d062638998a67f140c2828a06a67b062c1cd81d282571e1437584fd02554cee0c58380a673087c99bc34f24814cd612582a6907f20fc4255333810a4cc62f28288a5db0e7c976529b84324a6a959c6f125654cbe0c5917ea65b21241e3532b84121e0404e92fca5e7200497951d784121f6c3f991d6a5a702dc10492d322c3458406d52f5a5ea036a994c04704914c9e2f6828a8e371bac38d53258a0614245065323910222aa990c153096d4c7e0a484b6906f20dc45b52ff841e4bfa98ec7df11091fd60be86ed0fea06d298dc36f09ba211c42053198f5e1ffa98bc27b008e20763d9881ca62b1dbc3a35179806e45e2989c59d08014c462738204a61f051c0b9530d831a143c0ec530b856a182296ad2d508b54c2613183d0915322744545307908e1372982c3c5036a4c0e3f9884ea60302dc06d52c5a58a0f5297fc611016e45ba97ec5fb25ad4bee0c3818900354be60c681d8a5ef19e492252f58fb21faa43fc89d10fd4bce467863aa5e30d6c90b52ef8f4a14ea976c18b246d4bae3b087690e8d4ad63c2838925694ba6359877aa5cf1094972c61908b519fe33f877aa5c7186414b52e18b624b7e3d78804a5bb1c041c052db8dee14343a352d98f52468a96bc0b50c2645ba956c38d25594b568f480daa5a7141c3c18534a57b0e3495e52d18bca0a1a446c52f11194b3e3c2812b878a1c6c462884a824b04ac092801aa59b018c06e52cb84324722463c7af118d4b2601b83daa58f079495a52c5901a217a961d1eb0fa54b06378842509b94afe05f845ca57b082c28391c8a5771c0c27952b9816a4ad295bc033014d4ad61e2929d01b523de94a863a8feb1c6c3fa88f68fe306d43f880daa567060c26e52b1828e0caa8ebd1d703694abe2bb83d8a55b1e141e252ab831a13c2954c61108b54a9e2d08400a54b05fc28092a38dd6137231fc7e9113518e631f874f0c714a86105929f8f1e0f1294ec7db109d4a6e3c883c4a3931e441e291c90a694a66466863ca52f021c056529590a2236291fc535247322b446b51fb8fba03728f4c87d0fa5474e30c8298a39703743ee863c8fe31f643f851c18f62216a8dfc1fd02ed46e642e87f6a3571ecc3fb518983d222ca8b7c0db0c761f763ee88d8a2b30fbc25b48d38dd6234a88dc0b701b93dae136836e920b1c642b0871a82f315d40bc49038ab645ba480c411247d23fe10691e891fb008c8dc48fb804247f247cc561235523c62b491a691df0eb48e548ed889a446a475c0251ed5239e37a91c091c30ecc91c48d58bb647ea469c52523a522be016919a914b00bc8df489f85e646221e3c3ad078d0a5e1d9829690a708548ac45358a4614d218bc3b1062d0a661d98298852b0ecc14a431987620c621e1c3ad07850f061d683c0877f0eb41df44dd8a4a137222dc52908b51f7e42987de80ff214c03f485190a62142421c853108520de4298836904f214c41347dd90a61f720f4c8af03d11fce45787f2910722bc4414847915e227a3edc8af0fb50036423800c901b211c40647d1908e1f423e2c8470f8920c642388308f6722943d948a3914a228a44cc8a511311f3e45287ce911f229444747b791aa1eda466c8d511a5220646a888090472354411410191e20402462c8f111dd2276478889c90ef23c443b483f91e220fa400c8fb10011f1e47d87c690fb23ec43e483d91f620f2419c8fb106506164668184917323344704897919a225a422c8cd108920ee466883a90e3239c43847cd91ce1f3244ac8ed112920e647688388ffb23ac3fe47a991d61ea2443c8eb110d1d76480875c916f24143ae48b591fa1d72459c9030eb922c647f875c900323e43ae45dd918a17722a3c8b50a8d1ffe45985468ffb22c42a347fb9172151a3fbc8b70a8d07a63ff81e88fd71ff40f447df900207a23e4c7fb03d11f1e3fb81e8830b1fac0c241018fbe040203fc7c900fd1ede3e3807e801b1edc00647b38f6600323d6c7ad00191ea63d4800c8473158411c527d80760f821b6c3af06d90dbe1d7836e88bb14a422e52718a5a49f292cc3b724e1)) (q (ReplayFast.packedGroup 6 0x217ca08c80d046d503e20b940d80624f02a05d3ed191e32cc2228c9b0b0e4ffc64085d5280e1fdc330867319420ee41dd844f08a6329c5ee940989be021c24f843f002e153c12a5407804a104442e83d4a5ab0094229844525a94fb62c384110092008c9f68236a80b008c2c3841100920eec1da885f10ae1f143d780690b5e034c31782b6a5ab161c20880491006202c40287ab0f861ebc8ba806b00d216bc10780b70c624b52a01c0232803200c11b53ff876e0eec9fec5ef01220a329fcc3b707760a129f6c803101620143d587c30f5e0fac0358d19898a16c267cc99327aa0edc1dc83bb19f215242ab854b0a9a15fc2b8857b0aee09540208015002e0a3416893f927fa101468c8dbd1c0234b465c8e071a06161c01185d5046a200c3d587fd07d619cc251849d1bd5346620283b707720b441dd828d27da343c6418d2119ca34942c380230baa08d440187ab0ffa0fac3338d18a7db10141db83b905a207fc3ba8669096e12749ff93ed0d920edc1dd828d0b0e4fcc2d88c8127f622ea9ffc6691b6232b46ef8023094a03fc11a93db09214fee2c393faa7fb264c67c83bb0772152412a800f07b54fee3d587fd22ea176c2ea8459087a374a9fccbd117962eac5e28b8517222e542ea85870cd21ff44018232a7ef4b7c2d753f58baa1ff29f9c40f0b0e16c446193f1901a4fbe0118236a7db36c464a8d0f1b7a008c33486c90d224de411b53eb80260f82996c54f087920ce419932ca7d3095400783e0a7cf49f40b84cf999f2264a9f2c0f324aa4f8e94188faa4ab156c92a53e187d6150c24853df8f62219a970c55f25c208da9eed1b500d54f6643187aca71b03cc9c652558cd24ed204cc80310161ea432d8099024133e69ea81ff076e07c41dc8775077649541f083d9001e0044009801d007600dc12a854f0aa2160c2de828d27b210f421f845908de136425b8171093a33e45eb8c0f18062de40b084a5135533e63ba81ff096e12741db83b905a24f7c67c8c6d16fe30bc61c8c3f18c2157c024807501fe4b6267cc49d19f201d49ee93e1170933e624e8b9119f24f74252809712714f86202807504624f744018bb70f5612941f253df9b62315464a8d0f1b4a157c0798673046a124c9edc88f10154f661db83b905a207fc3ba93d927b601dc9f093df27ba36c46778c951a1e157c2ed8235096e200c24e87fd0ce636929efc3b707720b440ff8775170a2e445e28b950bb6157c25b8235093a200c9ef8bb6a7c30edc1dc82d103fe1dd46368c2f187230fc2af85db096e08d424e880318c24f7e33987fca7bb01241db83b905a210149ee8c8301e61ea40b087bb00d54f7602483b707720b449ee87ab0f520fac07a80f31a33128c24e8d18a7bb200c9b853db98b6367c67a8bb11936344c03a804901e64f5c9b853d9983a2f5c6018beb18122de45ee8be701e6012403e823727af1ecc40553d587720eec9e9c5a100b209529e8c02d02be4e329e7c54f002a09529e6c5e323a14f2e00a80a699bb0eec1da865719a303a415b4ccb901a08d265fc80d046531f620a83d4986b05a4035499399a2337465f8c352776264c6654b8b8cba11ea4c9c99318fa33845c553bb8ae249f2670c0230ad610549e04cd788be462a668d3bb19ae169465f8c35132631f40ff87670eea12d49e38ccb00764a3c1ed8ce10dbe106c3648cd12793129459d53c78abe4f129e0d2c504694eee4c98c7d0abe32fc61a93bb24fa4f029e2c031046a202c42e93bea787161c1f253bb997e30d44c98c7d0abe153492293bb2783332c0188235101621744c98c7d0062157c9dfc41307a94eee0ff877500760f6c20d84b6a74b137c8e84ad3870e0e345694cbf932631f40168cbf2776202c32d93a5023d4ef60e883a8a777264c9b88c7ca773194430453b782c6047a9dac6c90d21331e0cd8cc6a7670d544c053b18af645229d7c38b14712a6e40488b90d1925ce54d833312e54eb63ed80dca757107c1ec53a98cf21a9265fc0f501e6335c9cf8cbea74f15c41ec53a582c22e2a9d1c69127431314248539f876e0ee49cdc1130d0a0b429c7c5e30c05331e38383a89987202445c869295eb23242fe40038006001413d881905892ae657a8333157132f61dd83b51563197415b4827904e22da4c9c2651326275465e826319860edc3b383b90eea0ed466e938f186a0be417082f319c21b8465f8cc70d9649241b28ab1025a2b34197896ca71f264c4ea8cbd04c6330c0ff83b703e2045c9c782e305ea32fc6638365171605bc0af895ca71f045c66e8263198607fc3b381f10eea338437086cb171605bc5f1c15f12d927561db83bb271d264e1318cc303fe1d9c0f88775076a275417982f5186a33845f1826519ba1b843658b8b02de057c4c94be397c6099466e4be397c627541798c35004e0bd467082db197e098c661855b273527565f1826319860edc0f881f907720ed4663939f05f230d40e981a7138a271c4e483310712492434f89d4a73f2f8c663826319860edc3b381f103f20ee43ba83b5273e30d40e981a7138a2724198924904ca1b829cfcce104c6330c3b3877504ca337437086cb076e0ed4924939f025a25b29cfc3b9076a4e7652b832f14694b461db83bb25a14e6e33480f327320b0c41788290cb6236c08f83350d214e66198832f272f047c9418690a72b) (q (ReplayFast.packedGroup 6 0xee4069806528ba51841978335144e0e24346546180fe0edc1dc83b5145228e4a2fc24304e21ff2a2ec07f07760ed4122832f142d516e38885d50bf9332e66588e492e30cc419a897086cf15341b3541d876e0eeca0e545585ae1bbc2a6855105ca00c411a880b10ba1d9c3ba83d50dc65152a2cc5fb22dd515e03f823f04d55156202822f00fe08fc13594538cba173aa28c04700d551163658690a827504c47553c5a78a5112a27c19b0026006407480a6a89b3374703544584662ff4a228cdd1b25512e1db83bb0bca5072a22c07f0b1220143d7880911722ff4a2285ad0c5e51260749380a88b1694117807f047e51146cc944785b209aaa22d39f1b021b2c3338d3305a623c46ac54438822501aa20c0d3270150fe034923b0b5d50f636985b0a87717542e98cfb27fe3732001c365000550e645d85aea86f50dc012801f17f950de5d2802b16f150d65f393ff181150ce2c385aea86346d49b854158cf212729afc16926bd264e197891680ff264c12f807e95c700c4a0a4ab395660ccc571542d8aa60a326f5c0f5076e0ee49cf82d10cf637aaa13c0f301ea508e641939f1941505e03a807719d24ffc6bd5405804a0f548f98068a7ab193c2e7407f9326095c03f53cf8f8a01aa9e0c333066a28a296ac5d10c0d36f62a7860a9aeb0a1c9e7828499f31f0ca03407f99f201fc5d5cbab0abe15746474bab9b1a15ac656407f99f2264c03f8bab1aea36326d8c8350f9135d601893d5278236c25d5c99319f201fc6de93d50ece1dd496a86bf06ae1b8434f8bab1aea509ca184bab806208d4a0288050f5e2eac20b942d0b692eae9ea8baaa7f7153c30152d5932633e403f941725aa00c411a880b10ba23ac03f868927aa2eaca02825d27f54b5667c9423100a1ebc4c993d519f235d42c392d5284e16c2a12c3050dde0bf296ad2d51325505e4c98cf927aa5094a0b543193264f5467c8d750b0e508c40287af0b5e50b63178608a847508c11a5417932633e403f9417197f32fc4615417932633e49ea94171aea161c2d7899319f201fc6de8d990aea18bca14869b0e72181c3b783b703f20ee41dd854f0bc6179412a8d7b09e233a4020801700fa127c1688ba5046636046848023100650ae07f87a8a85315d435285530c05508e0118ba4a82f264c67c940d00fd503e21487b2a81315242a786068ddf0edc1dc86d1820e0b4203fcc8f195a01fc3d588550ddd01fe6478cad27aa3254204807f185e00bc933885f0f8a30bc9ea8c95170a501c0af825d190d01fe6de8c8f00fe32b4a0793d5192a1b446539423190e5024a0b8cb8a8474f5464a8c8f195a10241788cb908421b2458446d1a7aa325420494150da232e41ea885b1172505c64382d705d2320c64686690e261a4aa0bc6cb27051b46a0a93d5192a10242c385f305e2505c643885f0f8a2e1402483e9270616bca0380690da218440b280b708a245baa0dc5e323b5505e1ea9415804a2e12a07ccad1182217437754098aea10ba377c8eb170917762128b42885f1ce435283678aa6182a139c5750e721a9203fc3570d7e4f5464a8cad0be61d9c3ba8c870dc21a645c284090b0e009402489012706057c45d88c1185e1eac41487c305ca0bdc1f483eb00d2320c64680b709464914650867301fe1ff416287a90c2a09cc21786ef06ce025c03f85dca80b00c4a028234a80f012403553fb97a21b2c5cd51b9805a057c9ae4dbd9b7a4f548dc8d751b1a323c2c38ba50822008c11a88050f5e16c496ac6cb04ba34ca8dccdbd27aa46e4334941525aa3254a0793d51b6e1114a0d8bb10baa4ffc67752d5a82a4b5465993fb1795501640287af27054fee0188409280a0f5296ad4150cd24b545c28587088a326c9ff8c810baa501c3fb51b99b7a4f548dc8db1195a00c49e0c235101621741ea840b178946e69ea91b9192a343c6db8031273e369433382351006202c404885d117223ac34994170bf21ff28dcc409285646e4a068cb2a3734e7c2048587076e0ee41dd92d51942199c9e082550a9e15441688019020e0a346178c81005e17548dc83d4a78310241db83b90776010400a801705a22e142a988eb051a21549fd8c80a5ab00c420493c09b7b4f541db83b92812508ca14942b285a005c168867b1b3236f45e88cb91c0e009496a8234a85b50ac9ea83b707720eec12a855105a2041ca168d991aea323c62782d9046600b4699880b0f862e94024815f00d550b61db83b9077609542a882d1020e03b4a168cb9185e0b649348c87285f057c5c2542d80624b1411b542ba7aa34246878c831a4a00c411b92d5172950a69ea9425a84a35d4a13c411174950969ea8409082e2eaaa11c3b7077236346568e011a4200c433d82d105ca0b640768c6d2843352c11a880b0cb6047c0af8bc4a81350246c69415995a37ec5e29415283f114c60e5415a82a11146e6541d810a0a32a0ad3d51b62102c024803107720eeca0e8235001e200c12a87ab2829507604393d51b62102c024803104ba08d46a5880b0f8601a403580d302be113c0538c6d039a37baa0ac54f0b06476ca05c45907d15026a059415174a2f2c2228bb127fe50242ea8b90a81311145d8941b0cc219cc1dc83bb176e113c2298bbd28122de2a0dc031282e5066a0887faa82f4f542c38baaa82b2e14a05d3d5281635d4a078c94a827) (ReplayFast.packedGroup 6 0x3252025c079009600324edc365144d24b62a585530d4920be641807f06122f74417853f0ac6159c6598cb9289632041db83b511960d94646873b07520bdc0cd8c2f01e600bc94648cb876e0ee4557482f990601fc1848bdd076e0ee41da882f185e232c0ab8ab5155e0cd4560892d05ee1a7c6468389158524b6641807f061200cc1968cb905fa19a434881cb11b604cc41480ed0585232e03f830917ba2dbc46580fb01ee03a41d583b907760ed454e8ab5125a02d410a92f4919730bc5ee80e900fe0c241db83b907760ed44658cb90cd20b0c41488db0d262a744968ab5155e02d446fc2152569232e1db83b9076a2ad44bd8aaf05ee04b4646838713b520be641807f06120cb45ee811701e600bc4178ca101d2058c08f87e110520b0c3308cdd1966113c2228ca71936137c24f946703a20bea417c02f01e601fc1848673058620bc32d942f023d0d9e1db83b918ce2a845ee8367197219ec16887f7802600648d9436798ce2a845ee836713aa32021b3cc67273e2a84650866728422f7464783670dde30bc1db83b905a2004c0768019005e2f8c4658cb3279a136424988910fd21fda465cc67273e2a84650866728422f7464783670dde30bc1db83b905a2004c076801911be1a4c38383b5234e23e44654be39942199c46f86910d7e09b4017807f0ede1de464d85db18c2216c2a38be307aa160c2c485f1080a4f546564c61805e1f943fb4be380fe151c2c18589088a1554656856d1965237e01788e30cb61fde090819b01590d9e9cf8ca10cce154c2a6941d19021fdc6598be306ce1a4c46d8887092613648e88c9b0bb6237a5f1c7f719664e7ca138c2f0aa61534650866717c61a4c1b3c70706cd2f8e46d8033283a32043b781f911be176c64d8087279a13bc0e680ac91bf01fc3fe8589195a194430347f78aa65074640854d0aa24e7c650866700fe17545f18005284e30bc16e8c8d0e221a4c3fb88db11be21743fe88c907aa163c2fe8445080a32543178c9b01d2117c23f4be38aa64e7c650866717c6238c349870718c12f8e3338be298c30edc1da87110e1e232e64693bd194d1fde03f88cb11c61fdc2fe868b0b1e162431786bf192a32b4625c41d0b9d2f8e447849309b211148e88c9a95432f8c1709421273e01fc16d82d51ada2a846998c451a8a2fc4698802f0cce03d44ea91a719ce236c47185d5110e1ff442e84910b06163c1ea84a31a72111420283fb08be34fa550cd6d05aa0b6c5f182e305c250849cf807f15422ff46c08d5913aa199c8d38ce911b617543fe858904ca3632550c07f154231845eb8c4b0cce27543888c390d26175446d87fd04ca16246364aa18ece17cc3b7874307721dd40178d631bd6199c07a8cbd13aa09943708cfb1ad21c448d38aa111b62a64a308331146d32f607a802f17ee469c65e88e295430ee41dd83b5154e4e645504deb84ca377a6b1c7670be61dbc3a1807f0eea16942c486cb0dc237ac3338d630e222a626f5c69111b623743fe87af0bee16b26b6c2d505c60b84a108c67278a31e46aa8deb04ca38045e8815f24d12f8e1718be3289a30a25f1c2e128424e7c1db87670eea0ed43448be328aa31cc6f2802f01ea199c1318d5105b635b413286e1248e37eaa2ac2e119ba51541318bf0a8cb20ac123545585b607c40fc8bf703a60cb434483b70ece1dd41da8265183a513e37086cb249149a620b9268a48f1b2c9238691250604825f1c68903fe1d9c0f8877505c20b546278d3304ca36343708ba502de1b2c5f1542198ce50842ad85671b1a0994647542198ce4e7c1db83b9278a1574a27867b05a20b8c17280ed19425084617544f997209947005421805e158c29f807f05b20b8c5ee8cb3190e512c64093b70fc2221c24984d9279a326c03e87a9008e2e129e2cc8f05c63662633cc670ad615a46cc82d905ca34cc627802d1bd64dc44058cbd8cb64eda633d39f278a515465e8031289e319c6078bd701ea508461482d917e208d4405865b023e057c5bc5421997a51549e2944f18ce2f5c9cf9465181d319e9cf8c6728da377ca10946580625192a10d39f1bbe03d40188e0105b25082a36c031273e09a411a880b0cb602ac0cd919d024635140af8bb6a8d700540545469833602aaa33c0130032029a633cc6718d9516e8e0849098cf4e7c630803118ce312c11a88091172519c63c866711e2516c6395467876e0ee433d82d128c7006400980a898cf516c63980ab089e0744633544fa8aa513c0748bd6a89f01fca3180d3197a00c411a880b1012196c3e188b928ba519ca34807f0062034c11a880b0f86517432d944e9bd703b46f5544f80624e7c1db83b9176e2f4407a867b0242513c1685469a73e2edc07a8667023e1a441dc83b52781519e03f803101a608d440587c328ba2de2a31ccbd006251549cf80e9181e2f5c5f8946505b230a29eac56d27a932f6a2a93c5273e36346c08c4f005a32f4a319465846a199c07a880310162024443865b1172124408f84c50d21518e069802d00fe366416c8d33046a202c3e18ba528bb011c0af8064a8b70eec1da8651056d469e33391a6a8ab4f1417286ef0cc2154c16b82dd28aa36345fe8d991a663564a0e8ce90466200c4058809100e1f0c45c88c9174a008ca2e8d591b320eec1da82b70c5e1944a2d8d92a8bb01fc023882b076e)))) (q (q (ReplayFast.packedGroup 6 0x469c0d388e30cb646725eac66727692dce32d88fa96d71be43a14ad78b124ca202fc557003a017c56b8e2495b3161c20885b095af03d477782351016196c8fe4abb88e60ffa02fc0f50aae007455d90311d8a017c11a4abb8a9a152c00e801300222aec72992931006221c56b8e7901f6136421f844d1d692b5e07a8e532526202c32d812103523afc0d38e9b15860b4c7458ad705a22f545e8844d013a09ac75a8921063a03ac0719311087d2b5e1638395145e0cbc5264abb80222b5c226801d0aae08d440587c31006152420c80f527a200740078abb008e012456c83ff08be434c12e905495b3432c0b0835513312aee55d87a895af03d42a58419089a408c21f843d1092136422c901b094a01248ba8ad1a7be123a55dc09700d12ad62089174813317ec583405f9016196c08f809900be2972557c54b0aae152400e8011001e2abc7e48fcb1eae3b5c55a84a3080212947da4ab58cce4a4c4018809110e22e4248869111e203fc3668fa31f020b4c7c94aaf955e10042518ad1156a3b0455d914495a33d147108abb82c22aea55ac0f515a2058455a4ad181ea2aec8178ac38fce4a4a55dc0f50cce124444887e9023d2abe557901722623aac0b0921e955f03d42528aaf081e2ad67618e4f0cce12449ed88ae955f12942438b01096605244cc81611d823b0c7278e21089a2abc40588ae955f129425884b30ee207f40a48aaf087a26647dd81611d612abe447886908b211a41f383e5087e00242a184d909292a9e3b48761138f1a8c3a1497b811e02441c048498a96152422f83ff105f005421e481d8052008c70c47b781fe0b143db8234834b2fac0d282f717ed200633c870b89be49420d2c07f076e0ee40d28365155e0bc41848bf0834b2f9ca1a8445034909be3c885348173012c05c826f0e151ede41488028e170d9c6848c4f01e620043db870b05d63662385c02d0ad21c2a400c6691b320bac3dbcc4f00fe07fc0f883b9100234ca137c0b900960d9c03f81ff03e20ee41378beb17ae1edc5f88801861205cc0b1897a8f6f1edc1758c288f6f0d9c5f580f30ad600c4334870b8e1608d2386c44518451b6e3e388488ce303a4055426f93aa15ac018826f187219c411a880b10ba23ac5c8467193aa339433886db19cd1c2e1db83b51016202432d88b90242331c34946db93aa09a467d467181e615ac01882351016196c08f815f172109be13793c71a420eec1da865d19a119b632891ce84df19b403f83b7077628fc50e82bb04de15ac018824125b119b61dc8a2e88574e1409040fb81fe03ea139c56b048700c411a40fb8ce6124a05cc04b01723564018856b046a202c42e83d5082a2e8205cc04b06ce02e45fe8beb17ae00c42b580f3046a200c4058809100e201440688290cb6211446487af05f60c0c12182c50a86198407d8c2304e61afc36d9361183909ce2ba82730d4a305438381ab072503ee414881716d603ec2229434848703cc0908365286a2f9c07983b907760ed40d5838b070e30542228c230e722aec55382bd00fe0edc1dd824304821fec3d485d100e20a320d2d2d1184502e6025836701720692188c30906750696627802d1a122dd417d83030f6e20046c98565046a200c4058809100e205c414865b119219c407dc845065a03cc03f83ab06ca17540d282c5057e09dc13d870d0e1619b41888293052201ec459842b03d2081c07d480181e600b403f83b707720eeca258ce906ca06145138a151af6090403e881d24451ede62783b703e207e438387b71b26512c39c8ce91b0e075c1b281ab138d1ede0168b750aca08d44018809100e205c414884511920694338c9d519d110be0b0806a834b03cc03f83ab06ca175413b827b058a0e441c982bf0bfa0a4c148807b0cda19c43c781a50622462205cc0310ad60bec18182351006202c403885d119202e43db83d5100220bc6928575085e30fc0f881f91a36075c0d589cc905f20042ea8445089e344c68d8087105e2ad435287070bfa18bc20283b7076a03a4918924904d216a46904ab58a9615bc21e8d2108be1024687482f80fe19842a987fd087a163c22f8d0e90031b6c2098d208f6f33949ff944b1a261114692438f80160b120c2c5750bc6182a07dc365108a0e3c1088785078e213c42481e9100203ec03d86eb030910ae1db83b502320e349d940b98ad600c44178ad1046a03cc03f83ab07720eec1da88031016196c42e8121023e0f540d2819f15860e1c55a8aa306220af412182410ffa1ea42e8842b017250743db8b730fd52b0e1db8ac295a303cc2b58031076e0d9411a880b0cb6217408f83d515870d5c2668ad0905f0edc4ea8c3906ca28fa025c36717ba012c41749e395ae2b6427d89e2905f20bc6414aa1a5160b1254ec78b078d20be64689d519020d941db8a3e80970d9c647882f190e320c5ee83b7076a0ba41758c2f197203cc0178669153a238c32d81210336012c1d44a9d8ace00bc1db83b50d261c1c1d4819b03a2048465387e511f2216c65983d50886182464d864f010e178c656843d08122a72472c45f010e137c21d404b997219a42b3802f01e60e145ee8b6f00fe1dbc3b383ab0e0e1a4c4ea88db11c6239464088290cb6217416182c50242047c1ea813906d2081c02587c70fda06d427a84430e82326c04385e3170a10f42058a9d88be) (q (ReplayFast.packedGroup 6 0x32c6297852d0a620fec1fe854f002a11024c6c2f90e8126164c28df30eda1d940f981fb131a32c43a282f103ae2532658c70705a61cec17482e71a4638146388cb101e619a42b4802d1a9f047c4ddd2830d2526363b687650e8e0bac3a049859be61db43b287730a5a2614370898d0e8a0e9c4de8d4f137613ec4aa4d4f9a9e26143668e04937b14ac4d742cb86520cac16582530aa926366f9852b25c614b44d649859be626144a6c52b0a5a26b44d784fb129926166f9876d0eca07cc0fd852d260a35ac1e881d903ae0b948fe837f1bc626143a393cd1ba2136c4d649858a5a4bfc4c68985071226f2982c52d074e26b497fc52b25c726bc27c89b2a58f02fc97152b58eda1d9493e81cf251e15dc3a14ae795ce080429781f302ee26aa946c20d21a7434c29a521da43a046a5a9c4d1112a215a573cae7056a14ac297852d0a622d4c5948b51084a3744865c43908764a642a5801107c236425a9cb530a5e14c458d4b53a19608040f98171251a37cc27b8b52a51b4a346c892991ba2111c61092a7839a02aa94cc52d0a6247bc8c78c2108a637fa946c52d0a622d4c93e84250a9610e46e84ae795ce2d4e297852d166d2b9e86582010a5614bc0f9852d0a622b9c9468b289657491c6f14ae7a19614c4595878d065a14bc5a984f711de0d6c5734b538f1a184431e88d7115a2d4c27b853496a71e34308863d11ae220c0f0842508b52cae100852f03e614b42988b2b16a64a362128dd123de10e48c78c210a9637fc22993e71b214a2e3c78611042a4a1e5f083c6a3631e3490790d3a47218f2865c52f12cd2f8694c884c962f4d6c03742478d7e14ac29784cb162d090e610855d2196090c5f083d50be6217c42b87af0f8a21544158c210d9e14bc2988b7d048e49e460391b1280d091e5be8c210d9e2f942c48047048e16bc0358069016a184c0b3916e97c300945be424384864a1c61090cb0aba434c460885d07aa00c417c8be0a50f090c61090cb0aba30b4364928d250e00c49458be0a51b14bc29686610cce304c08484a0a51715741708bef0cd2434c34888b9117d090e61090cb0aba2f6c01783d510ae1ebc1218c2d0d92434a121cc2117b600bc865855d07aa215c3d790d317b600bc865855d07aa217c40686d317ea0bbc1218be0a4d314bc29680ed01ea03cc6098bef0d0a12828fec52f0a5a47f2923c6792499480e0e98516a3fb042424d51b190ae1ebc42f87c510aa1eac2c38bf7009216bc97f8068a32f301c93c8be4a31f14b429891758bc610e28adc52b0a5a1cfc28a50d38aba14bc2989383180e49e45f285890b62432e20b8b7ca0371e5c28993529c9b142404e82090f020e3496393049c7f281c27c8a009bd71c0c0cb838093030e341c589809b0f14f41ea4d6d80b24a9a6b1c39d22fd35163cd86e69a7f0d241954d3981e619a408f9203058934c6209855d2879319e2ad93b4911f196c4478c669a37013c1234d138b2a0ffa668d1972525319e9d0811e982b1b2434546e980761ba460a8e3a987f4f7c2464c158cce0f5c1ec803d0076389c2b4801d046a202445c841f0d221b2471b46e987ae0f6401e801d01ea1ba461f86671a2630547228d310fc2221c6334c15807a344c008801d07ae0f6468d8cd11c9603d439f8d0f1c7e176c333803d0836107c60a8e491c9e12442ad858726c9334633380f50bc610fc26c849311221fa46988cd11c8934c60d3919c9a3700f46898b8907ae0f6400884871c9a06a468d8d391a6210fc8c7915b03ea106c60a84b313fd34c66988e4c9a7339342f18d318896392a68dce4d0896392c2f1843d08da180a689c5690cce03d490f88af1006202444388b92745343e2f2860a99cb17943034c3f987e3b0c01e8e530dd20f5c1ec8405003a004420d8eaf094a3abc2c380f5046e33944014ce78cae181a672c7ab110e0f942478459084a320c75a4cd18e7e182a663c1a70855320e2f1843c987f0f5c9d546e987ae0f6420f80f507ae0f64202803d003a30fc33386e91c9e39442ad8c831112221c3d788db083639242c386c9197b1a2c650c5fb0b55320e33383d707b2319e2488c15807a106c2528e488dd3199c07a8569182a3b04949880310162024443865b1172124c8ce88f90d2613640cd86e91d7530562b4866701ea30546338ebd046e200c4058809110e196c45c8493233a46c43494c67835246743f28809115d31862f7843e982b15a460a4c3f87ae0f64762803d1ca603d400e841b1d5e12949498ac31006202c0b188870cb63a2c24881210ce6069c73c82d31d352dce406929287af00dc01e803b0af615dc1eb857100bd01ce07e80730f512abe28a851f0a8f0634279405f80222abc02f8b730a8d2f562c48047048d2dce20c8a5c8a8f152c2ab8e391c4e38ec70686672526200c404888711721a4447886cb1c5e38b41698e2b01f6136421f844d1c65017e2a585570a920074008800f01ea017c3338b730a8e39447078c3f110e236c5ea4c3f8926136421f8c39889a392a2a3c66701ea30e47118c3f0922124c25184d9080210fc70d8e1d0b0e174c26d85471c3e22e43f28693233a1c1c0cd851c987330e461fd411112130e660a866701ea12442518401094a3ab260ac6672526202445c93b496e7155c5b94bf78b0e104402483e896e7199c5b988e327692dce07a8b7297c7) (ReplayFast.packedGroup 6 0x4e8c6328a6d186e49e462c8075005214842ea855f046a200c40288170f561ff43d782790cde19ac2d786310c661d74411888105324d9c02683e894db175403a80290abe14bc290852d0a6208d44018805102e1ff43d782790cde19ac2d78291052618cc3ae888125ca29bc2448a6c9a2f011c47e4d01a74208e2667cc9f047202f42968531274210e42a5845324fa00a42af92031b0a468c2ea87fd198719cc3338d0d05ca367264fc239270a1ed461d8d01270a14b429884390a9649f42298cec99270adc12e82a68f6b463c11ccd231b821ed4667915b089a08e24dac19b0a2d08e668b8ccf193e08e46498453136a35fa11cc0bd0a5614b46ed82392732358211cd1fd1b8a199c2ac8711198608e28adcdc10f6a456c66791731b821ed42268ccea2e7114c6bf515b807245c268bc029003e00ac5c491731751333e6eb807723fa37a405e8ccf05da0b5c65b8d29005231c407f88031a2e1ea26a9cdbb24f2337a68bc25d179e011c66f4ccfa3fa37a405e852f0a62354c66782f905ca32dc694802918e203fc33988030f5220a4161830919be49e46dd8049179d333e6a980bd0eca1dcc70586e10d9629fa649c1cf0a5614b49b047fb8b1216ba3dacdc1277a02f43da87fb0aba156c64982f91b391fee6918dc10f6a4ecc9de91fd017a1fec42a8829199e4bfc22392991bb6327c68b86690af2195c96a87fc9bdb37b43658d468ff71ed49d993bd23fa1fec418915b199f36146498d0d01fe19cc13182571a6e0b0c1848cce8ff71ed49d993bd23fa02f48ad8d852406324c68686730af21fec32b92d48f6b47f401480bd0abe4ef493687b522b549b601480bd0abe4ecc9de8d7f1b0a480c686807701fe19cc638880310521ea43fe82c50ba2176c1b18ced24da333c0238ba8a76b176c3fe515b817a111c8ad4c998b12161c63fcc7f24f232629d9d3bd27660b846498447193d4ece17293bd017a157c0148235101222e46b582d7276a111c6e28d432766376a9dac55f1b3a361469b93b38cce51128adcd7f11d62ed24c2c52b0a5a26144da4b8388222e0a6e0cd231b82317a6ffc417170537060f981fb012a4c440e9915b089a31da691c09503e607ec6918dc118d607546ff53a38a5e14c42c48587186e49e462c4dff98f602f43b2852b0ee61b7c3648dff169213ec502531d88322e0a6f9c7ad10c62fda6e0cd231be6370422580bd1bb64e8c364931ca7471d943b986dea63b02f48fe8dc5263a2c2420c8bb4a63b14bc20d93c91b454a6629785310b12161c66a92791b454a0e98e845aa40714bc29885890b0e381666792791af122f645e88dc9b8337cc69180bd0eca1dcc36f8dc11afe36743648dff09b647f46c24dff8a5a2d0a6e0c4511be5338e297853119c649e46e04df39b9637fc9de8df29bff11346fb4dd185c234726c8ccdb24f236b2691cd23251e36446e88df3888e362a6f1c047178137462258d919b9611446bf4d2398be112c6354c718abe46a2610c6570c092f26296853123dd2cf63d588870922123c2a1842507c92cae595852b0a5e4a0c59d4b2b8a5614bc57349b5a76214ac0f981fb0a5a4a3c90149858e7a145227cc04f0b1e0fa205ec98517921dcc3b284f90a5614bc4c289b516921b9c17880bc89f32614295852f0a5a12fc59b8b2b167a13e428a8df29657261425f852f09962cec34f80bc914b2c0425f8b04817b14ac297852d1c0a2cac6c892990ace02f46e88dff0886111c6f98c210a2e14540cd81cd0e0e31c401789bb1bc647d49268d230cc222924ddc66713764672595c52d0a624e8c61091ef1ba24ecc6ff8449165637ca9d9d3a322f230829d1c98525c637442268dff277a2f26638816117914ad6074847ca50712fc5a44b1b9646131458d50cb8a5e14b424d924d002e15448ff4db588fa0ad423d4ae7899626d24c2d0cb1ba24a0c4c284451b212616295852d15ce145428b92b513092cae3b687650a5614b428a851703a21d0a573cb2b1bc62b9c70292830be6432c6e8876d0eca14b46f9874109b61c3c5a24b2ba3fa26164c2820103e605c2573cb2b0af62614573820103e612946da8171007626f26dec5491b794a0e9d18c211bfe14bc29693b51bc647d48fe849b249a491c6918c71002619842a68e05114a37cc8658dd107c24eca452c52b0a5a45e428a85171b221c1c0cd85670d264a0c45253b5a74630846ff852b0a5a4f147028667276a37cc8bc85150a2e3644383819b039a159c638802f1376048a9dad3c52196374457384db27694f166ff90cb1ba22b9c295852d25fe37cc26d84a5167e36d425d8b0308364ece2218d90a5ff1ce497f53a3a19637446ff93a31be64ecc9de84471b214ef62bb927ca76b14ac2968b3f0eca1dcc36f84bd16854ece04a852b03e607ec296851722b6074a9d1d0cb089637429d0c52f0a5a14c421d84390032154c25050cb8a5a14c48655399839e145a9c2c52d0a624d9604885ef08814d8639e8518a62314ac2968516a5ff14ac2968514937b106c1ef4985937a4bfc4c25305874e1d0a97fc52b0a5a145428b8dff0eda1d9405e8d9125c637442268c2103a24ec43a152e38a5a14c421d84390022152c1f040bda53211146e840bb817602f43d449bda31e37442968531135a10944d34985930a37cc29689bd09f226b24c2c985136535ae297852d23e9))) (q (ReplayFast.packedGroup 6 0xb42154ac99c7e280a4dec00107a9185605d83e30b4a1082290c8af240e2352253c8691015110601e91708177110456480bb0aba2f6c01e855707c102ee05d8cd30882095c564448982e21084216c161133102ee2d28441159208e45a782ef21962d7c216803d017510b62208ac90b4a08e45bb8ce30afa432c5af8b4f05de26f405dcbdb11d6215442f87e9166a2d3c010811716560804295852f03e61484296853102e205844d589af134e26b408d8489094e02ec3fe817f041a10b430a928296ef1b245c186890a6214bc93c87650ee6169436f8b4f05de2ddc20c85b096ef14c4591852d16862d3c17788bb11821ff442e842d11d633549718bda959314bc2988c7e888316945fa84db088247f45af44418b4a2fd40268ac9169e008c2af82ef1866338c3338c3719a611043fe91a2888317442208b771b4530de5fa85a509b62d3c297853124f230dc61d880b10ba23ac9de8bda98774fbc5a74c379866338c33385a517ea01345648b4f0046157c1778cdf283217442e9844119a930ce5fa85a509b630cc9478bda98672d3c616c02328252f6e29785311c092cd607a80f317b62d7c3428b3497eb2d3c011855f02c24e3459a8d6b16be03d49c34bef8abe4f4400491b897cb4fdc11a4bdb8a5e14b407680f509422d7a5e4c73b0c092e3e0e592b6970714bc29686670cd22d7c8fa8b3496ef176c8c28cf296e300b411a4b6581ea4eda59ac52f0a622d92595c52f0a622ddc93c8b7085df2cac2c3858905de338c36487730b4a1d9436f8b3506aa26c2595c7730b4a1d9417786df16550bbe2c3858905de491c5af47e38f7a1f8a536c02d023d0bbe59a85870b1214f417782f114da4e8c01680f5270e05845a74b358b12161c59a85a50da61dcc3b286e7040207cc595817713612db68fe84da96cb344493c8cc096bf14bc2988cd924f236a25a7c52f0a622ebc93c8b8e966b14bc2988d3d24f23312564c52f0a62465a560c82b0f7529b629785311931278e04282888c63013431882438f6a090a4c6c7c510d51c4e011804726b9090e1218c008c634a3c26dc04d017a2f6c26d8c770e2618c23dac52b0a62195c3ae4713880a37fc6298577232118c605e82391866157c318940d18a518c60268bdb09b645e463b42af855e02a226dc0bd263a08e461984db0c6231ec38980bd2746157c3ff87af009a2f6c07480bd047230cc2af93a30a5614c424086c90c5e16aa318c04d131a2f6a220c52d0a62021c22044db8ba6175462f9385187508e627d80bd0472136c31887b518ee26369d88c530a5a14c48f7844518bd1ed69d88c531bfe15749238c650afa4e8c39c82e30c12182c621862f0ba219cc98c85ae8c63098c318475d81d21202389c52f0a5a199c3348c6523ea310a318c0bd09f6136c11c87650ee61b8463d8c490d9614ac296853123de317c318871303a2145a389cc7718f61db43b2852d0a6231343a18711166a10945af463198f6312436580350a5614b431881d105fe35ac63286670a2a156c9d187070d1a45e446e8c530f5e37fc91746318eda1d9429581f303f614b428d80ad0e7e021462683d10702492227dc23909b6073498844db809a2f6c13180bd04021d943b98bf504ae0cac5f282f90dc230b43658ac106120b845f742e78ab24fd211cc76d0eca08e4173898d05ce08e426d82f905e613ec7058df90e2a35ca27dc4fb0e1e1c4c1798d6e89f737dc38882f31acd136e173804d017a1d943b982f904c61b8426d8df91a921b2c12b8d4904021dcc1958cdb15920c246e844db85e61d943b982f904c61b8405e84fb0eba47f43da84db1bda2d3a26dc4db017a18c45e48dda8f6b351c5e484db1a851d762968b4489f714ac0f981fb0a5a30b45fa81d90d962d945af84fb14210b9e635823918ee0b9c63d870f0eda1d943a080bd0ee6098c62486e10c631b2c5a742e7847231dc0268bdb006a31ac3b687650a5607cc0fd852d05c60bd4621837f03ae31343a3871513c60d9461d8085050a0b56155918c847301340f981fb0eba2f6c11c82f503ae19c211cc04d0eba14b45ed93cd18be00d463580bd274615e43b2877318f6156c11c82db05ce310c62486e10cd21b2c16a83a70c1218c430542d58d96156c9d1852b015a4c94042914f18764ed446d4239809a1d7463d8bdb006a31ac3b681f303f6075c62680ad010a30ec1c082d50472310a3aec2f90eca0bcc3b687450cd7195c30446318c5e174498c85ac85ab31ec05e876d0eca07cc0fd877305b60b540eb8c4d070231241e8944e84731db43b2852b03e607ec29683850e260d940eb874513c5013611c918f0472013431892e308a6314a318c0bd009a156411c93850a5a14c497191fd0c6219ac67692031b0a17543ff8863087610e400a854f23fe35e420684a507d601245d445f58bea16aa335c453009918c622991fd19863612026c04d017a31dc65b86310ab619aa318c0bd047231dc0268cb723fa37a4318875d0a5a14c421c85d125c6365c01587b510aa0f523dac7fd0ce60b84694466b85f2382a026c239017a1ed40268c770eba19ac8fe8de88ebb14bc29885890b0e354a335c52d0a62157c3ae866b0ba210e23aec029280119ae3fe86730cce34a41728e0a8c631014658840d1b75013664f8239017a333c680804d080a32c45c18c58809b14c4297842316da) (q (ReplayFast.packedGroup 6 0x15bc9d154738b320feaa30c22b0a75267e2a494609337266c4cf5471931e081c4f4546f95d22bb42608adc9e6b3cd42cc8420a8db15b49d154658ef21dac3bb876318924e8ca30c54b0c5950863bc876b0eee1d8ca10545b8bce10f2a2ad12b08164462a27c08301020812a26c00f00220342a25c05307fd51162f48288a85f023410254218b3609529e8d15d27a2006aa0ec2db07055066096835524a5504e1638d63282307d4194540d801e00540564cc399862d22a00c033015a4ffe00c8132a7eb17a41434d2987360b3c69453e79106213a6e8c5991ba14f6e1aa8174a7a3049c0b753cb816a286a658c5510aa618b244ec52919621bc444e53c99496109452853c594d6109453c4f1f83260a223e4cf1f0f914ede420836ca2e745cc53d53b58bbe1812982c18b07360b1c1bf48b58ed61d8c982489d913a22d29d9c7790eee06ec09880c104094e8e2c885cea743177c30351b7804646dc9f74b5f8c4e2d7a87ac2cf06fd340687a8d0121cd4e761978a36a7330d5c34c9358a71b4c7452e538794fe25942668a5ca70b00cc09953838ec61dc41ab86990dc14d8625a84b102a20ffa9aaca49065e28aa9a1d3c127394ce62e686e6a64b010c0345173a2e62592990d32115262a1625d8a84a643131c2608a82a63b29dc2608a7ea633132453d53118a0a14d2986c60d096d4c1e0688204922308344885299896e4a6425852ff81120a22977ccb110ff21fc660442b81ea10aa973c38d13a136761ab8d9ca5cb144495552d5813a272a960ccc114c14ae62878ebc906f01249c5898d00d11aa67028d1a82830ec4354883702812c6658c8b15099a2d82563c335065e2b1a956c34106094a660a6849ea4db0b1c6b1520782720c52901c0690f7a1eb28ffc50d09e147f64e2838d146d47d60a88254a393161c9705197a2f605528c2c503150145ce2658a7e962f008c58b5151a2a23c3c78384451e11456e7608eb1089a38828a7ca17066a256289ec58f07d9432e0cb818f093d408601193ef082201248db501d82a60caa807d4651005403601180291c45402e7a18e2308223cc268ccd1923792bd657a88069a37163c68d4f47a2723d0c223911c909722744254f2ba696127a756cf2b1d5a101c7524f2b882a103c88449c78ed61d8c4e34f1f906a0c5278bc0f311f53b9e2798518935713044d54ee3a0263bb422390209c97065c1c14d3d9a7a4084809844320550f0e3c582110785268626389a0963313242658b18936f330c4db4e3f801e4f2a705c969097a259a702c81310d246f26ffc4451c9537b66f68e47080e39226f6c40f082a402a6edc44d08b53746232805907fd12e6533833514910f0e79584b90785370653f8335149936a6198895a9b3b1d8c3b886a10b861b826b9c7ab07d535be0108e469acf0dcc1454d6183a202aa6a9d23b00d1351e9a584a09a87092c1954d3f8496327a69ecd3d201e11248064d3d888a113c80e4d3185ae074a694c18b06fd348e78b84451e253446688900d089a3b8a688c453088a3b9a680c4471e3d33ce04280a899db448489e84471e8d338e0128417008e2f54560806899bf08740e94cd988c2476a66ac0f30c290196011806482571e1409547b78ce61eda668c02919a12b0e0148ac299a7156ca2241a586ce0692663c029198d2f8e2b08be2999f085495c4c138b22304a5e4c575179112262ae8488998b16246984cc389964d0a660c0bf25cd32c60c192c0994b085c8e44b89829e2e2264fc1471a7d2076018881c99330e2c9aa4c8587424ce263fc20b255931ee110930c98ef089c8f244fb822e13ea1a8c79906a1319603a8c5f8baa09e262cc56718f9314e26f843e989b1aec9904c498b22164c3bd43158d4e0c52621c0190026039c0e480a6987706342774c3780ae0ff2619c1f503da075224bc017029a125a609c5df0ada15525fac59907fd2f6e3bc87710a5e054425b8b9980a608125c4c251065526ce58584c91365030e10e80c304092e0e079842a80cb4d6c03241a5834a2ff2483c20b042a08444834b778bde0244288843e96bf188c2aa48ef8f2223ba22ec0b70c2211725a7c22d25dd2cae33d86a49413023c273843e93830214145471b8ec61dac3a041df8f261b7a095c4fd0dd61c6c09588f503be4c1a4c2c21f07a1253e198832f138125363d587fd084e2fda30ac669058512262049266848f091c9238615091226146ee44898c2a02ec2068489048e0bbc2d284a5040214bc0f981fb130a4a3c26d81d5129a05c45e08161129d253660c8027013a2f04024816107d62634033461581761224123852b0a5e07cc0fd852d09ea1854252928f03aa253428284ff16a12536295852f0a5a282427b8a0a8c2b13d4244924703e607ec2d28c13009a045c0ea8117040207cc0b88bbb02c22532244d3b1048f2d3c2d28b2b09b647f424485a50472091c05d840d0c2a32146528b5f094a19cc07f945a8c2b157401883d510aa217c44387c5280e2eec5cc84a526f9091e2ae80bb081a18541239383118221745af803107a92d7e4758b88969f169459582e509b52cae05d840d07c614ac29785a50842229408b81f3040205c405d83e30b4a10842068998891302ec20683e3040207cc2d28b2b022e12245d44b3581ea4e22595c0bb0b4a136c8fe8d85094a02ec20683e30a5e16942108b008857) (ReplayFast.packedGroup 6 0xf6aa66c5eb0871532e1d194c9869e485aa63c5c30b76477aa62d2c726ce23de44188248783091c05e41238f1e23dc1e0411d8246001408e54c3808e4a369eb82308dd71e349464635884a18443c085fb09fa1bac31a88d7108e220c26e845b83ca116aa60c0f501e6422263ec02118f95176010945ca97f15848d34be3804e2f8aa53c643294d52762b5949ca8ef0734a3b49dd8be627724aac6f912a947fe37b91fea8db1904a3652078666481a95fc619257d125e359849698b3009462c4d298dfa34a2972c6f725c9407635d901c99b3179c66c532f873e4cba941c5292505223e07a888e97eb11945fa54bd85f61cec1804b498e7e1ce41824b3b95ce2cec5a454bb8962137c94c531992ca4c6452e54b9960a2c2425e8b00a96f259453d84bf14ed52d62f38438a9670fbc62654b1a4a2144456354af89fe141459f53d9809e4f62a54d4a91dc14a162b3802f250a1a5291fc78d247e18ea94ad295129552b64b284c314ed4a7e94f9295a52a525aa55ca4d139a0e1c51f54a99ff6111c7ff5271a4e2320aa53c577274146ae02791aaa94b46d411854a384e64b162b58031258952862b3902e90a30c1442882fca6b7008c9ad8066a93f157c8a2549d8ac61574816549b8abe15942b5911ca927199c3348e70a91303cc07a8e70a8f719a4349547780662b1a9d9c6670d2501960238064938f1dac3b18743138e1a6c30d50d38f1a434a5edc3fb17ea25f49d984e317b551c63b1877129214ece5fa897d002e127a6b1c049008e3bd2661c049008e413a342c68529112f860168e3095b7159411a4a0f85f61cf418049dd8ac647da4dbcd63149122d64ee8ada84df4d0c4af40c584de031445a869f136e0e9c10e8355025a497407481d2818b1d8c3b880c506ae524246cc78f17c24a82062c26f0ed61d8c4db835511b20aac15a80c5136e088c1aa8cc301d211ec4cf826f0a2e283c9fa91e5133e05dc0ba8145025e49f479a910d0b2202ba944c3311389283e3b58763073a283c3a14cc385560ad406289b706aa088c137876b0ec611dca328cc30e8e1d0417a82f704d652140b74cc38446143466193f501d23c940bb8175025e44326b1c9cb070e28ea661c76b0ec60e743a1922102ea0b946b140c584de1dac3b18cc306aa031446cc7470e820bdc0ba40c5855609bc23988d927ea330c11180c501d211849448093032a145a944c3552471496611d801aa47305d4795c12f1b5345740bb48d98c460e744e388d8998711cc23789a0936f038c4db4b19a68636a44b64955873a0e024a2c94512a92c46108833512952b6ea3d9470936f26dc8b94a0f8d361de43b587770ec61dc46f58a0f032e358ca2285e905b20b8c5af80150c5a5084624826a936f11dc4db47eb919a1faa548d34b0935251619a8944936f26dc4d04a118b5218f24dbc2b505561d8c3b8822b08e632c4a30850d136e25f494c89bf93562664a3b8b0892fb1dc42cc936128e5253e4a78a11066a25f24dbc7790eee3caa25cc4b912c126864db8b10933708f4303494b8f1e0f1a43bc87711a122b691c863890a3041c099426f81d60ad415585df0c0e08f42b6826f06aa2144135426f85560ad42ef8607133e11bc2398d9d04de0ac445648d996be0e741678f1e915b330c4db898e84df0ad415585df04de22b430383a7043a1dac3b18549047a1a8c2b6830504d61d1417e812903764ecc18e9288915b09bc56d82b50556177c1ab83550c0e0e9c3b187710a9a267c351846f08ca49cc94c899a84df26fc0758adb056a0aac15885df0c0e08f46ce856d04d609bc428d48502ed09be2ef8607133e11bc2f9860f0ee22774137878b115a504c42888d9109a2334265863b134123663c583c7078a0cd4a49894a90a31e2c548863b11b221441e383c5066a524c4a948ad8be6177c303899f08de09bc92c88ac937f2b6c15a82ab05620cb41ab8355115b27742ef85f30c1e181c4cf846f04de1e2c1e3884d119a18ec45684cb134122b658c89be84df2774307877104de22b2a4cc1611f0d2cee59d84bf136152562c492e0a9231a7c3714e0ba52a4a7a573cae71c150b2e1a082caa4b30cd419894909e3f496478f917e941f0d04a09426f909a233413794990f2218ec2828a0e915b2774a4a832d115a504c924929b253e2d82456d34312d909be427884d115a2334137949996c2525e3c7863aa92b0f1c3c78a96a9270e1c4ae494b9296131c4a9549192f2131c4be4adb856a0aac2ef860708e6267a4eed47b0422082c4a9495593ba0cbc4aa4ac585a20c0a508c94f158927865088389071a2782508ca11070e2b6a91ac5030a69444627a9234a21b07d40fe809322b93c962f38461087123b6792910d11da11542289110a91f013c124548d83da14eaa45c50f255551f63f488c2968b142427f8b44a5131de43bb947d25120952463c8c70bf94c8e9918534a913044c24f54878a1a1d02a42c14728f9492e096924aa907045c1805411858e50441bf513d809e44f2661c157136e330c2668b04928b252419889449a63062c698837ea9034374786845321812b1e08481329323111c7d7497f92fe0cc44c84ab9958e2ae2a3fc565237151f602a9420a8f70864106821312914d3e5c4934ea8f351e420984191d1951e687284151d2d51de2628b00935726ac26184cd167526ae4d589b0a8eb))))) (q (q (q (ReplayFast.packedGroup 6 0xb0403f481184820d94377cce925a22f046c9461584820924647807f076e0eec1da83670052185462782d705ba1bbc1728d331ab219842a98d99050e15a41188ce91006202445c88111196517c50b48cb87120cc4346481187720ed4514838707122714346812d2782256a30ac3b9076e4e6c6c08249191e01fc1b38029282e03d4160d4c3174909061248c8f00fe0edc1dc83bb11960b0462780b9005a505c50a82410462200c3d480f301ea34249cd8d80858301fc46583b7076a28e43b3877505820cb418483311a12291417286e285830edc699826906ae0bc46c68a450d923662124c07f1832342413282631b1a2e946998589008e0c241248811105a185415f82c101e619a462782f91b31185665589d519d201fc1328d8d0b12306468482631a660c245d28047049220444168a3506ca356417a86151b3132ae03f82651b1a162460c8d0904c634cc1848ba5008e09244098bfd286e505c3d98a3580fe09946c68c191a12098c69983090ece0ee43ba80f3189e0be46cc86e10d9628d260ccc1904c634ca60cc07f076e0ee49cd836705c23604a0b8c4f01ea009c5d2804702be4da25e0c3b7246627546bd844d17f92c66197896a921f0ef458c44838422085448743c18b120c242d888bb105620a412480090585096660c8d8b04b256045e042599832362c2418cab1b2208e401780bd0aba0f5442a885b1172347466d83c11bf235ac66982591a91347660c8d8b0a5a14c468e80710876372c22384452afd347660c8d8b090632ac6c88239005e34746f187a89b5b01d43d44d91890609946554c6b807a539260cc483088232aa241c52b0a6231ac23d8405090602f4635852b0a6212045e080d31b2246da241c48318324a446c54c6b98d615942af8df70ca202f2635c62f090630646c58c6b1b5a4a4405e4dad85de16bc461880d27de2f02635c4830a5614c420292b49833120c60c8c6b0a5a14c48f78dcb0c9e11146fb4c6b983218bc5e095810ad602f417793f727dd3066241852b0a621d72241cbc1183200a46d68df90ad235ac2418dcb046a202c42e8c6b1b1656041ea4c6b805208d4401852d0a6210e421d85d10a9600441ef87fd083e0bbc05e44839b5a37e42b48c1900ee3644014852b0a6208d422388031016362c3d487c31a3a31ac02685712b0a034c241558580d210140ee4dad9b5a36462978531008e01246c84dad983200a429585312b0a372c03b8447089a362c6fb928f0cae31ac23d8d1d080a106c3d681611b5a1ef4a035585a31e37dc22992e31b15560e252938a8907197420f8482ab0310142978531082e102c05e81951b59332e2b48ccb276555fe60c87b51bed37762b686510c09347607a80f31a3935ae33486671a3b34746b58ddcaafb03d43338492aaf74214844840f2a094fce2af93f2a01f403c11a5579831a088428781d6aaef02d497a55758d5e12c20cac59507f506460ca8190aae70524ab8c21b02e155beaac954709e155b62bd86a4aad746943429198aad315d43015567aab2155421984f08fcf4dc401680f30fcd0cfe19f9216987719dc33c8c3aaacb065c381837e86bf0d7c11283d0aac715bc3525561837604caaafc57b07b1551e2ba9546aabb540433c867503fe12d204cc099161506460c8801a86b30d640ba52bb832e4aeaaadd4771b85556637d86ff0aa9555e9ef83e6aa4b159ca9253ff80224ffaaaac5fb1b29554e2c986b30aa9554615a80aaaa9f0ad449a554d8a52148c58f554ba7862eb2aa4c80d1135551e2f18554aa8b0b8462e55438d22225446e55418c8a1deaa9fc5290a4a01f42ed8430965b14a429285270a462d441f78b2caa7b149c2918a82aa771e6ca9cc6af0dbd54de00b8132aa6b379ca3b8c74aa6715042d85531894e4f0aa97c0872a5b00cc054552b810e02a2a94c1cd256d549e8e083d4aa4b0f548e095238a4a149c333848caa43149c291816109a2546c4438892aa3f225c43353c38a52149c9e1551d912e1342a8dc5250a4e03d424755198f564e2aa8bc04907cd01ee40b807b04f606043d455158ce60b0a24dc4e3093e126c359931eaa27007c0345511a7e221aaa87c7110ac217f247bc0bf11ed1f2607880ef01e61f22a86c6970d3a2d7aa85c3b90d621dea630c09118c1542602c95088b7f0e9c3a445b78b7e16dc2aa514ba2960952a84c5a107fd541e35b84b6a64f0dd49935505894a1aa2a81ce6d080e39aa7d7cfc51f5e110c7de467d8d0219f43bd55018cee19d43bd54ff825204c406551d3817e474aa7ec56d0b9d53ee35686ab0aa949fe3cd927f0d561a5c370529d842a4a728e5c215016e1e3c30891ca869b0d34958529da53a03722e0c3a1130916e62dc85c0a9f310d423445c18b82477a66fc21d19be1cfc0ea54f78956015c200406f8d5e12da036c06f000201b2a7ac39b267553ce2b883dea9df153c2a994eea9e315242a69361253253be24f801707fd53b61fd947329d716743bd54e99892173a912d22503a9539e2bb83dea9cb15fc1ef54e38f3a14eaa70d233054d537e12e816ea9bb085494f54db8692454aa6cc21507892086309863b10420a62508c787142123de30c936711ee0a62413c529076618644138298a32b00b411a91950231535e33c8498a9ab15442e754d38c224a7a091c6110245534633d82d0a7f715249fd54cf8076) (ReplayFast.packedGroup 6 0x113484384dd09b2137c27290890ff215cc8c990910cce2e2c22c845f210a163c02784a5187e0fb22b9c45300be1154845844d210e40cc26e84df2112139407b8d0d0cb22e2c22c845f210a163c02784a507da21ac406865d29d215cc3ffd2931fb11fe6323846108f519663b0865908f6117c84284b12972103ca8144dd88a6017c22a908b089a421c630851520ba175426e87f90cb21cbc23d909108b2117c2b090850b1e013c3ff90890e1630f62a8854d0b9d1ffe84286670ffd1fe626e805f08a611348438c6120ba175422a908b0a2e073c28a8f2501ee343409f90890ff21dec39194cd2122116422f85610cce42142c7804f0fff1ffc252886307d91fe62f987690b261d0c345c56f28a5137622a845300be422c28b81cf0a2a17cc3c984dd0ed21b543a144dd88a6017c226908708aa422c68680f71e4a14543c994c70ef504fe33e870a8213114c02f825f2119040627294cc81f3139c0dd851680e7197423f405f80e6533c02f807301f24e9c7c040f980e6113422a8d59089a017c0398d8b18d633e4a678f4b01f21a2c7be407399f2017c226841f00e63dec84e8e6f24fa4a3c2bf909f1fba1b249f94073883e101467c805f00e63e04715855901f23df42fa95831f0a459401e95111e9503e667c8049003e017c22a8f7f188230f424384df088231847a58f6900ea175481094032a221ea406b80d500f64e2c09f81010ff101ce20f840519f20f8c2268455251e00ec03990a91ce6429c2b085f52142042422083e10a9a3602039c03b251e107c2028cf924fa155c2a6857f0e1632f426e8fe31a3e39d48568667094a0124014844d2526200c40587ab110e01cc3e183eb07ce1244a0380690b1603e40b380d5250532f62028cf91b1a17d47f38e790d175444ac145f5894a161c3648667197a00241f588670f56218c45c88bb0ffe17d43454d8d9fbe39c49f986c9214933e602f844d1b1a101467c8559083639b47bc927d251e15fc84d8fdb0d924fbc404880511721ebc2da85fb120536366c58d49299e3de26c5d4cf1ef53526424845f07be003c008932d07fd33e620f841b212d32f633385870ac2129436484911112221c3d788db197913768b390a28237058407a80270092103c252811b0a8633e41f5411b82c203d40138049094a124408d88908927117c1ff419d813a047202fc44d08aa11040ce8493002603b400c83e10a96017c0b08ac31fc2314c7ee44938926017e02f8405033a110420f841b09ba428c7f1816101ea2b0a26ec02702c213747ed8fdf009212949c580f519f321ac08dc7e90f8a046c04e806680bf067422081170be602549d383d92abe0f6c02f8fdf214605846c544939a92124c0ce8441089a12746b584a302c23f7467c93a7213a362e20c84dc99f3107c20d8cf921393526249819d088211547f08d8d214212742518d8b115e202445c8d4919d2429a6c6c16108823f8490f8d8b21521294aaf841b2129360624e84a319f235ac6c08fe099f33f7467c90929b1711048548fe12abe107c20d90a71b03425467cd5112715328667c880a8cdf54445fb45ab88b22fda249c54d07c200441ec85530cc2067422684550b56101420f841b214e427484b8c53087a10fc02490a308b2136407a84a52aae124a2d5c19d02c215341ec840507c200442a986610882113422a84dd1fc23f7421f841b09b23f6c2d58c531fbd16ae07a849327be560a26ec559004e4fbc4058b170cb61f0c04e806b0012046a0cec441089a11546ac84051c8239cc737841f083639d47368587194215ec8b28011002635ec73880f5094a06743308553092210f4444845910c60f920cec4551ce615942268e6f1af639c407a8cc71cd21cf435286bf252620143d7880b1132200c44387ab0b0e15942268e6f08aa39cc2d585f70c661ff43308d6b1ce203d4252922b0cde33441f2848f099e081c0ce84dc994339042b28e7925261b24404880511721ebc65086949af719e46b5c4df093d35661ec83db0a9639cc737801107ae314c7384d49805a1b2463384190a864b821a4c227028e0d240bb434d8d620d32699c1391b62481a68ec32f252906d60be838b03690d7e3cf835e9a13021c8d94ce98ae24eaa66dd3b103a532ae13182fe835f06bc9ca4c8f8a5e4ba2627c67f05a130663c0945897fb15343014bc18cce03d49cb41e1895e100a06fcab91385036606c81e101bd1f7e1d881390fbd22a60fa837e89bb13dc2128535115213725d2c6fd21e92dd637c9214952f157420b9404915b22b49074a35a3c2330250ac285011250ba4e2c69f0dc90d1e1a3895b8d621b9a487c0ff2a29232e2af8232902316ec2e185548fdb465c102426f921e09ba377c5630aba159c8a246158aba52821b4c029046a4e4404f412b884a04aa160d349152d0aee2a7854b0b9d09262e4879b06961b9a120c2c9064906be40b8803252503de1208249191e2dd403f83ab07720eec1da86151a120aec5098a2905822ff405c89d5022e33a41b283690522356417b81cb1b3227142b48669041608cc0d788030fda20a43e380f705850b0630a8d09058203cc62786ef05761854684824106ca35641748ba51a6607fc0f883b902ee05a44ad42c18492323c014941705810aee30a8d0904820924647807f05760c2469988111ab20ba462780b9005a505c1248c8f0583)) (q (ReplayFast.packedGroup 6 0x14d2738c613247d39b610f83a5248138ae1a99216836b02740da4df9858e0bf26fbc1490965378e11394e29b9707d40f681d69b8f10448824db18f424d4a3a5c0cf0e95061e0c3812903ad36662e3953a9b274b24a6781d49a2334447714d918aea181a6c6c7330e4e1dea6c5c6a10dc9360622f8c828a37146c4764d5988ce513268fd41f1bf5343627b85051401341e22984471ba533e62708704997b11442238dc6986b177c2f0877a9717513c98346878ebe1a1a5b5c7930dcd2b4633c849e936b022404585f092fb1dc43b186e69163526ca4e90130ab2404234ec6970d3a15521a3c79f068d21263cc8b6a8fff167435784028ff30be437247b396560bea38bcff50d923fe2361c6792a8d18de0cf80f10241056e0ad80ef14d90e3e1b2838f04f518ce39c956887af0f6c1eb83d889171abc25a43c18bca27021b5c717242218da18ac6690781068e26f868480bf0894987400d88a6017c00684051cd6068c3e2880d2526122c7ec41a39186017c2298e6b003e003420281a31fb24a4c40587c3062a423420e82690f650c56229805f1fb24a4c4018817001a113484385a50842335c22f905d18ca0a3c18a832d04d649ec01c9278862b4a4c401881718ca4e4c40587c31056159402f84531cd6007c00684051a0e342c83d825d2066162402393291a2e0a4c14885af0b6201ac09c831501ae18cc3618d33106a0dac45841a380be114c0d188c3001a101402f845304ca095c84690330ab21ee62c4943c8917007c24547b3a10a41ec272c169280d122e12b8263206641ec03dc047186900e62d0825d234a0952006c45300be1154845844d210e00e42ac848b001a14e403d9085081a03ac23e848508b218bc7358bf70f5650e2084d2d5123901ee29c845f01d611f2006c05f08a6113484381090116023c00a80f71a1a11548458205001a421422f8bf509320ffc257854f087213943bd85370cbe11ea006c05f08a61ecc8198e6b089a421c084808f011603dc6868205026a024482e80190072341c22a908b07c601ec36490911af64224252800c80f7011c00f85d50ab2240456c81671176205c3d5807b18ca2fdc148829325051ece02f8453007239ac226908700ce421412b825d1fb241ec36993f28933117c61b448b8b12161c81980672109060691d85b0821300e402f8453021240cc7358047003e16242ac84190302122c2d886d3098a41ec03587bd100a4fbc1318fd88917017c2298e6b007210640849033008e007c245418180be114c7358039083204248198047003e16242ac818121221b242d8848b9182230c3e1880d00d64fbc0b48fd90347098c83d418180be114c7358039021240cc226908708aa422c0d1905d0302122c006845f1b69122e26f93770cf210ec24c851708be52ecab986af13410606229805f01ee343422a908b089a421c29c818109be04fc9a58d7a83031154229805f211614dc735844d210e00e408490330346417403980f71a1a0034424845f29da25f421d8c8f0ef6143435786a4801b114c02f8419008e007c03a85591a0e342c842957b271620dc148886b0f56035c40f87b90f8a003445d939315ae501c0c08d3315b1068e2f78cd718a642143e89089051e1034a82410980be114c226908700ce421411f803904ae3f647359293101621a42c3855908aa114c02f908b089a421c00f804917ee4e2c22c88f7231610ec82e84df00ea495c844848b0f6500e6229805f211a00e412f903280e717ac272843e80cf117ca84403980be114c22690870072118c08480e308fd00e602f845300723ddc22a908b089a421c03990850b1e013c0338459034641742f7809118c2314c26c94c12112129456883ec8fa302442f782888347114c02f908d0cba114c02f84552116423401c8f77004e01cc842806708b201d422690870346013c2c787ad10c60fa42078e6a83471184a6084df298203b407b8d0d0346121429b85738cfa127a26ed51d10cd068e735802701a611cc4da809f0f961ef4a2e826920f5019e02f845300e64214027858f00723ddc0138d07089a421c8c5905d00ea1754084847f01a639ac0b0840f00ce1eec3df88170f5601ec3d487cd18ca0fa4077809f05220a4c0d192828213017c229865d211901ce02f8453211a03dc686845521161134843845f1a26005402b843b09ce081429c8b8a8073114c02f908d089a421c084903309ba00e409f8073210a117c6898015087504fe0458463087501ce02f845308aa422c26e844d210e343407b90330072318429c917b00e606ec0478a09033214742f5839d06f901ce22a845300be422c29c80f71a1a1134843853700723c9409f9089094a318482e80750ae653343fc819b1cd6007c20791bd10d61f4404f80d300e515ce027858f08a6017c22c83ed10d6203494982651fb100e602f845308aa422c29c853701ee3434226908709be1394273850f211215cc22c845f08c642148bd858f009e129465e83ed026621ac01c880d0ffd15ce229805f1a1a03dc844844d210e15cc84284a50ff207f42598e6b081e2c023fcd0891a1a03dc2b99085094a31248bd87f9197a04cc9ff89bf001e516ca8587ec997b055c735801f081e46f461fc98d280d1fe6258888d0d5e4ffc21e86598a96514a2b9cc4929da344ca2581510409137602f8453206603dc68684552116) (q (ReplayFast.packedGroup 6 0x1b5a3b9c04d24011d9602691928c9b01343264531809a45ea297c04d0ef5081602682048a5b013433e8d468a571cfc30444fba9f61b8a1b4c04d17320ffa12cc55b117a1a42100c79d2a7107ce0d383688177163c3fe404d81760cb410081f302ee013412c852b0a5e1dcc2968b3b1efa1452121c8050f5e50ca05dc0bb06ae090a123c355167508e601192e0832b2b7c25f8988817702ec64582010eca14ac29781f30ee605dc59d86e719d234dc0ca94a2830319a41848cd5102a334a05dc263040214ac29781f3017606040b78b3a8303099427d40bd8b7a155205dc0bb04c61d943b986e2817702ec13280bc8177098c2d2823909f606044a982630b4a13ec11c81810a62091c92380bb0882361205dc5a50472057c05d802100d61f043f28b648a63101463587b4848f098c2d2823909f606042208ba88303091c92385310aba16940c04531805e2e7c5dd8cc528fa2d9226dcba50aa90656298840509b602f40ca8baf082a35e24c6c98d0c610bbe01182ef26a1136e20987b485df47cc5b64181817a106405d82ef040214ac29781f309b605c42178ae703012db6011945092a7110469b494d881a25324a8c3091ef52536252863127be4df2298c40f080e2ea2001c36500050656297853103291ed620c8ba88c6312948de44f787460ada23ec56928f511e60b0890084870d54295852f167507ee2a9854d0c0d013612184f703f6013420f84790a5614c423d424388f214ac298847b0886112422582431b2e1ed46004243883e013627b804d089611f4121847d09ee013422584790c6214ac298847b08361ed4603463188fa13dc026844b0c621ed45be463188fa13dc026844b017a11e44a6863100421044024852b0a62120406980690f761eac5fb84290f521ed4934494d88fa25349de84da929b045c10087650a5614bc0f987730dbe05c459d447d89ee11f23aec7c3085d13de8c792e283f7507c6bf8dd708a21ed4606404d88fa13d4100852b03e607ec2968bb50f6a303402681a9022e05840b881d512a613dc4a8447d88f214ac298875d184d11e6295852d0a6218bc23c8439129a197405e8657184e375c074941f0ab211f4202841b1b462ed402480bd05de16bc45d88c10f561f0cac1842f16da371205dc047009202ea4a6c94d0a6214b423c84390a56195c95a8c26929b195c22484431b2e106c6dd8bcf0cba18bc05e894d088232da4a6c2ef080a157c4a685af0cc222ec3d59583249a37a24a6c55f0b5e253445d44798cae11e23bbc00f28d51db602493e088f31ddc3b692e30be2309c23c941f1bae110c6cb541f889e11246bf4479806e152c8c8847919e5309ea0f8c270896375aa0fc45508923032971c52d0a6247bc971941f1b2e1154600541f889e1144613541787b60f64007854907fd260628188ee8c4f1dc43b186270c46501437149479302251c1c489488cab1954aa054058d421a642aa53e1894a058407a84d111261eac44393e0a117422c9c5540385a20b7c6f553f785a20b4c6f5490390b6215c45c87af12054f760968174a783140c96553758f0217ec9ba53998d5e1b8a9cbc3c9056d234e2fd9294836b082428481b4827704e409d85b490ff21fc4694b9980ae2e628ebc09d23ad4e46879844921f54da697d81d4855f4f3421f85eb0e8d0336066801a823f021499982af19c900060008009023d4d8e01893dd04e54ce637b874288b713f4308845aa3f71dc43b186e09c0b083c03191fb142116d67028f7a8b6716d429e85b2885f008421745998b3253aa996c25f054d4ca62878b4ea64f141c8d845c78b8e4c1e3578d44a5fb1e0497e52f9842a0f1a941c7852505234e27e88d2a0bb184c82e403980b200e28ddc52f2ab907862ce81e08c2b00a48cd43458ad6185202fc34500bd120e2af8b70828b05148dd42418432120a0a5c14b04814ba604293269a93106c6a44bdb8b322f6a4a2c3bd128934c61cd8d308283149c0a04837882220da96dc6ab27310f0e19783c29f8b3af40b08fc4a5ab423c0068efe86df1e5c96d436d8c264a7a138c36d04e20dba961c4491d41000e33980030f6d4a8e19383250ec207b41e8458d843e4be2138c2710b194a761129240929708544a55287842a534a941c38929b1496e28292ca8e9b1894153471f8f164a7238ec71f0e9a1c7292bc37f06f648ae2f689e2a2cf08643089166a43f073490ec087256d48562c4855f0b614846017921d07a9483e95b9362a357524c73c86731d71465e2c791aaa30308341058209126145f627984ed0dee147a8b3c78f250d45862b383d4946b184c51a9496a2271ce4305485390a64b0c470483990722012882c76b0e8943d63cf879b056d42963ce9338a1471ac41954397872e2612850d1551e153cee3b4874499db33b479d9113089a3cb244ec3af0f0e227284bc61323014256108894a913b184444e509388b21202845d17d15b142267508ea908123aea22dc883108e109422d92a283670e2c0d950878436496c0e9507b8f0a4a7282ec78f0c79234e21288d2a067101ca5148198d620c9a162c365058a20649114ff583160dea7efc0f5232912562938525092922a61638327064a1da44544fdd8cae266a124c6b104913f6e8d683d49eff1da43af86e29efb1e4ca484f7b8b1e523a7bcc6e11ed31da43a14ee3842e036a739c21722c2) (ReplayFast.packedGroup 6 0x42ea55bc67d09691ace35984b0929f253c55b52e3a5c61a749bd50cd888a4332ae9c10f0409465e3349196aba339f42298e88ab9f113486655cd8a122d2aae5c98f09862bc2ae4c5530bda2acc29755c78c3655a2759ceb31c3a11147114eb388a6111c7594a858a6652e4263c4c7150957163da857293db140c28289ecab8703dc65e80b8ab83299c5248331145556fe4b48a93066a294aaded5b122ad323e647852eab774b9454455a5ab4a257aadcc96114ce132c53155b78f2a1d1a973d2e714a556d6180839d05a156ce047843aab630284051801aa30b461453d49439286257aad5cc4d12cf22944b395ab12d1513ea27830493a7274c1c68a98ab5f04b41ac55ad8df2268aad5c9671507130c54155a98ed61d1aad3c50312dd56964b7838912b94b9e9738a94950f0e2452049cf939e0e3454355a3825204c400d55a18f161e1454c494392de0e344a1559f94d20e344e54967914a12ec2648966897b29fc25e8a7aab3b04bc093801aab373a5c2068e8e914b22944b05599a3ca375a2cdc07f0b3512f625e8a76ab2f297453f84c714f556562cc94eaa9a747b4a69544f8262513a8afc1f50126457a3f6d2fb0fd906960d280b8ab2715d4ac64827817e209aac8c303267a0b42ac7c5310265563657386a4ab170ea41ee851cab131adc2d154c18d6e5302ac3c6df05d625f2ac2c0570292100a871c5490aa21a923c4c7891b51146ea66851a9a47348c22690e2a16f42dc78284532161555e14382850a96555aac0c1490d7952662a583d89567164c35e4957928e255a4d1c7950e8525e655989a312f20cc44c446838d060bf255fc6af02a92ace559832f066a2afa9e8c35504764f42714c16302d238a25c7d3ff171d3c9e7939498a83b50741d44d67811a359aabfc2f302e955ee254852eaad317c42aa550baa160ea25b1c56d0c0d1e2601981748eff1e243bf8b6293bb159c2b589dd206155762b7872516f90e0e1c186fd2975555e00883deaa831dc43b186e2aa731bf43808810aa0f1654a83551f8eea07fc25b551d8dfa0e0aa81c7692a05517ea2f8a14aa2b178c886550b85a60e0aa82cbaf0c09165e2cb86e10d6209521bac5ed06e9540e2f886b89c971c0c725546b802a51aa1bac375050d540633e849ca9f70e9c05554ed8a92254aa75c04d080153a639586f7299a23b2a72c59b12a51cde395873686870d0ca0286e0a9b303141d454d58aa21272a69c1c111d9530e2f086fd0aa9323e64786b70aa953061f985a29b2f00d46794ab7956e365c579490b8426242a845c55b0d96422aa5dc7010aa952860b481631c713c9e79381631c1952767878f0908923c2aa4dc7b509391cde39b852ea9333c9c70a4fbd8d923c324c8c9911f793b567688ed9088a3b52a4bc59907fd1ae635c86b50aa9524e1dd827d06e6457410254918516154c16845eb8bd614baa47d1650dc951f635e852ea8f717942aa546b80320552a2fc373040906560ca8ae0a8b71ca439a852e9b2f0ccc4c7416f83de07f46cb816ea81b05a4a064dbb80ae36eaa26ce7b082a42c254fd44d0da61b348804975953e0cbc4ba54598d9643a2a28d45121ca10348705451880e104c87651dda3ba182a65bccb7216d513e09480c0a89b42e436490b4862b1b2c2ad8314a87f1b2474d543d975e2ea430554398d7a2ea2a17c3810e02136aa0fcf6d02be41825b5d3df0ed22daa92bc08524ae0a1212cc6690d9209623fcc7f906b150360b18e2ea7c3526473d467f847e01fc33f831f175e155265bccb721fd45f68be8516a7bf1a7c9bec7930e85136e11e84daa69f07dc0f781d6a6971da43af86e0a64307240df8204a423058463e921110be00243e2842ea62700dc67951138aea444a6e2cc590d92371442b52e3a9f61dca95ac72d15cd49fe2348480a4d315dc30349038d92240c62c5267a00a105c722524d808e1624a1f524796ca02a2900c5c90f3648a4124859b04a919363cd86f90c0253ec297864d0c3a49fa8e2cd450dca15d4a7d5193820e006a8c7c0e501c208128bdd17b1dda1564775517b8abe15947a15163a3be1d0255cc61111b1245e48d8917066224a24bfc0930035037e55c897f01bd452ea8f84cea1df225c2674de98d5e4d826ebd3212971063e0c9818f003537163d785b29b7712bc98940c3818650326d1c3b9028e08126cbc127025e032a6c6c7970a1a14ea6c2c4a909c2138c6bfc52f009a2fd26bcc227029205ca6a3c39525e134de06582a699ab0a6c3e84cd388be49e2662c55b11f9014602a8051040932de7d28e9921de31243e287bd10be20142419007196e11048734cb79d32157463e4c8b806a45c2624c04908223122627c55b22c531260af802100d530d6937901d24c5309e2b39266981b06dc1024c07811a0812600c341269d2f3e35786e697772eec0b481611e992eee72181631c4d19263528bb50cea19dc3244bb5a9aa1a925ccc565046501360268b988b3301342cc4655809a19525c5c04d17152ebe0268c348ae701342b94ba9809a36323f6c04d0fd928560268a14973f01346274a91809a2a425bec04d29d12d96026944e8cfb013433e4ae7809a540256fc04d29d9254e026914a91cf0134a8540c3809a030a45ec04d1891192602686488cff013433f4815809a47123dac04d26951dee02688e68b3701342cd46d7809a)))) (q (q (ReplayFast.packedGroup 6 0x249c04e89d093a73b8c0ba947913a60b84937451ba17219741e6851b08ea089c159826b2b8249bc170930e8a370ad415982ad0a360424acf8a19123a2924ad08cce8a37197413583cd2afe19741359551079a0ad40ba922105f211b428f88ed0fa2146c4ef8f1b153e3b8c54993c115313c6e789851f1e3547f636686d31e89274e4e9833123f942e6aa88af50cba09ac15983cd0c5e147c23a817505e60be4aa9959f2171592e1798748ac4f05d41e6560f94a62a4c1988a30aba310cc28b55cba3be1d0aa80c04d040a0da4064801aa99b0ea416e8e4aa90328bc53f83311499421e0969086980f0224603545f82de0a9a97fd2ff28bd4f2e5b292b6905f004ca8043cd8cba4f2c1e68d450d5e52b21e6d60f079a4f2c23a82b304923a821fdc3fb07fa153c4174dc59b8a38842098e189b8b105420c8f28959b1ffc37343cd8cae0f324c5ca4914760e2453443cd8cba554c9e5865d2c1e0ad4317847108ea0f3457a91510a721b9413582f9131604248f682f503a50f3632e93cb056a09ac01a8d970152021c3728d450afa0f324c5d4811e0e38546e2898b05f22b329e5d60f08ea4e1a9d7ce8b082a43129cec96f273a29624c9c9931211457e8af8968a6ab446c9e580dca2bf294c1978a309327264c48d4ea1a6aa25821e6c6ad079927ae5d08bd10e222f2a341c6830da127662298ea09293574470a4945928a27644a4833313d53c3e0fe915e95eb2bd4787845108a64362787cf0f089e3c2a866c9a326725332771c9c9013a246a28dcdeb0a360e026e0cdc112c90c5e771831727953c4678893af089e4332788d0c321b2110c868498ba1be43142298f1089771abc4b34195832a572c26484bb1315583eb0796272c960acc59d901d04dd592eb25960f2aa659446a286af114959464d0964bac1e589cb258b3a959b52045668f06ac97171c8b9560f8b92172c4d055b5ab6a0c1291ed23d0b5d42e685c90b52162371473d5553aaa6430420c8e7caaa7104c20a8e86a75f42fc22490bca6f72d940534af5a18642fc22a8f06959b583cb0683d510ae1ebc2d785892c963bc255bd5070aaa554c55b499587c2004c2b946d185fa1b441824987a75e4dec73e48598ac621641ea495795ea08d24a3c0d10a610e1e4a38957132a0e1c4c349e193c22b32b27c7390c115936a678174ac97114c81d564988ee591ab21d643242d20e619e88390469591e23a80ab2c8b406c3045643969e590632b852a93ff13144ff563f969e58f60748d60ac475424b11563ba94642c2b1bcf352c6d58e620c8e9cac6f585c2105635ab0a10823d1c2250f460f42b19cdbb08d158c639e851eac5f165423455c783e207fc0bb43cd8ed21aacae34375879a0dd429751bf83de46fa4e7c4bb139d58b62ca94eaac57152493e5629a4fa05d2140c281054d5386315874b019e5382b13d5d31a89589645e8554ac4740741fd8c370b3a0caab10cce527420a9a407cbd5101e313ab0fc62b2c3b033c15355f984fe57e2b0dc4b51675586692081eb12a9585e29785990d7954de0079536ac2b1ae41935613ac125012b08c0e92625583e2ae856321b95836012802f1c59582e0748484ac1317a42f68764ac0f4e149ff81050206463c95b5605a7be1da47be4d7583ee0a9a152c3cd07960dd46ba93f5054a14bc191945e971f3c2416840e1839600cc5c7813301c203942985603807653ca877c0e919e51a5642d86c921dd1a3e34a853f0d1d1f8e3f1811ca3c34d348f0845c9f7b3ef47885601a4f21082affc3ef0901511614f9444abfb184c24d55d38d5e52da9d7c415080e39fa57bc79f13092bbe114879f07a12b36ae98acd07162bda569c09d11bd277e56989df275e2bba2dac4a50b692b4e56989de927324e448684c512792f962af858917c957ee91682a6abf3032c3a654afa95e280a574cae915da57de2628964abeb27440be8a40abe729344778a7aabe315a48a255ef8f5613e2af6ca95150e294a927cf09249d57565408a4d071a2732ae9c9e113d5540e0fa95d4a59f064427951558eea1d9c36f41c7838e06f410250a18ee2540a474c02f11d13c2608595d292b71e744ad46e18eea1d9c3704ed5a2aa428496784431e11264676a8991089a114c7d446058aea2ebc39086049ad7179c21c4c5398a6154c6b5443f8bce10faaf5c7930dc117ae6588ae68bcf179c2f555dd8e465772af4c6090f26575c36f55878ee21d8cac34d5197e2114c6a852cfa2aa3c1a863d2cf2182101c86352cf881a104c85d47558eaa4b3aacfd59f14911f263e48adcabcf1e4c3a255e583de11a2af1d2991675129e25391bcabc303145d4542d86ee50b416855dfa80a5502aeec7690ebe1b7a4f3c9e727f9576e23d84692bb33184ab293fca6cb12dc258814d1af5279eab2936493bf277c503838913cd12862a884a08d671a949d486b2abaf15d43968baf0c0d1ad619386b50d492ff62a98bfcabab07b40e95211882a4842481c417120537162098dc489cb103c27247c984221f222fac40d0be9573628295cca80719eca01532d8c564cb23bfc7870efd4d46018935083c3015c0f04d3389be152c21f80190a9a127a2cdc23f0b3534761d88d328f93184c68e45f58ab617d2375c3b10f91126e28286ea8223044424d522584364892527c9d314ad273e4e78a4e90b321642fe537b881e) (q (ReplayFast.packedGroup 6 0x1ece3d98304ab931e7437355998f8600240354cbf8abe32fc2d85289a5123e62ab0c5cd0dc9251e9ff89470265214601d8850a51b025c02e928c8187030c3bb44ff8a0a13faa16c1052ac14cb6046942ca41715a490546818bc21a023c6c5330f190a063ce8bce818f031c1404849873221223a9c0cf265909c63a98270ab2356644d047f184121fc2ab7c5e92b91534e0de94d2aabb1cc4aae54e98e5253a21a1c6b1068519262b78648855f021c15754fb8aea55baa61c2b529f519361db864ca8fb02dc97a499b933625ba99dc8b90d1d2c8e4d38b1f09962c8a02dc41d00b52a96a61933a92eb25d4552545983ea07f4b28542f8a2606b40d58ecca7d7408474a5331a5f60762943c24f054d42ce6a181fd26693e1e1258d3693372a642658a94920f0974b0f82b68a273e1c85981a91e090b261648609281207ec1aa8175277a241c1aa8175025a02ac9de8127025e46fc91085130af2266c9d08ce50bc659fcb1349078f2e497c1a4872728f9144e1aa8175277a46fc3048351281207ecb49835502ea04b40558127025e5a04943826b053659ea164c51329921824a0482c90a261e649de83b503f60d3c92081ed120e15e4170826504ae477c192968e920f144c304834f05520b2448393ff2662586424081fb2d0a1b42642d45921c9241e3048c850a271824164851303f6304c8e7890727d615b467286090be650bcac855ff813a2482ac8d691056d50be0fb895516994fae20e8aed8e960ada483d01b026204a424080cd2cfd144e16494090c1217cc9f5879708d6241c2bc82e113360bb467291df230e1d142898aec920f50bc9f5846b0be64a1c1378906a85f182480d93eb85924ef4aff528786825a328f8c4af040944de89b959085930b241a791f10c12406c19685f308d6241e53e8a6b149a18444834b4d969a24828f8c2c904c647c41648341060615dc30385e319ca4e840fd8609202a07dc4aa93eaa493518c05592ed05a147c624082c904d25a1c2104b4d94d6293453e94ab250d0b3615b825d2aa50b26a048609060a15e467293a105fe17cc164901b04ca08ec1f09217084211ac8f883f515da50bc166819324b12bb657694ab153d2bb65768b4d127a2c8c924928685930c14220830504765024304857923be339417f81fb2c3a0ed47368799248202ac13281eb2d1e0b24b13561d860a15e467293a109020adc12b961ca3e347c415b547dacde31dcae38c1328f95a4e60991cf2cfd5a462b6825f2c415a3e210848108ca0fbcb0b568d84d65a2e12582b6ad133c1ca518edeabff1084aff8b3aad0f0fbc59d5685a9662ceab41c24b20395a069109626acff1204b3ec41d08d158eeb1d8fe89223085c4885627ac4e1082b3dc25f2cf349ec12a5677864e0c94a46c761291959d6210846b080559ce7878324a1b7436c36490d6ace3097c80e566f844e11acb1ad63502ed142620f826a89ff142427f4d759aea4b728f8d1f124f20a9a562c01300762b12b36c18901254fae9f582d0a02b405424247e382c21f8ab35c6c90ab62b62a57c22702e149fe20d8c4ca02b106c93f4345a95e0d1480a855b202106460c8851aacd308840e956678cd22a6e54d8232accb0d540995663809223f4a898d738a7a35cc3dd4b5d83de14ea27fc4ff16b9034602980d0acc31c843968b7cacbf53fc44e47e38fc601aa3f6c1310fd959763c3863a959719f4565427586ca09d29dac6c91ca5389e012802f1c4d2ff65fe93fb0aea551c9da8468acb735b48cc93d2913b07dc0f781d28d4f1a9c44e5659a00a1b24804560188d658025b3c61311651e363bf87830f1a2d9a066c0c9019956265af9588a20b1d8c8825379903a15a411a937908f9595e7848b9e9e771d8479d527188fe518423d4907920e4a528bad27122e9595639c9428ab130fdcac4521ba43612d2b29d09f088e3c0a67cc1c503760812340c7270d0233e2575c59317512b2e92884e12af650ca551caeb15462b2c9778ae4aca3024c30641f380ea034c0f9564b8d925252b13c48112ff0fc4233845f12fd403e2c4900eaaff1b246b45577834e3cfaa57c3450ad2157c88f54338cfa4912686cd0d295d432e3b0943286fb37ac342837d06f61a048655553ac3e1202a19c7690ee2323a99cc3b32aed4ac63af853aa5133b3c2238f9c940b1b2477549ff93fe281291ec4471f7d460e8c18f7aa4371da43b88775191d43362238453227128f653a8a4b071228f285cc1c3248d2e2e0e481bf1715274e90d8ea508aa38624e4c7c300d519362ff864c8a37556427943cd8a360f344e487f904d627262e4851a934750cc2d785891cb1146e1e6851b025a589a28dc657247a1974135851b079a272495887692172268a4e4c65d04d6433415989d30a361e54aa883cd056a05d46e2947905f21d0c37c89172492027494489c8a19b1974aa989d38cba433432b865d0a360f344e9926f25621da44d18f1b85c609aa4e9c9d30566570478d49d38cae274c91ec65d219b09acabf83cc93a71974135851b079a274c32e826b0a361e541e684750a2e4ce485cc2f902e93c6e28d95510cba0f340ab82b50c5e09ac78d810908da195c8a8879502ea0be417990cc9e373c347838e151de2157401280470b1248f24e9c17505f2592a28dc6572aa219741e682b52172146c1598dc504d605d417989d293a3) (ReplayFast.packedGroup 6 0x54569bf8c148927165420e8492a9731ed46bd549b8a1e4d4aa1cc49d248a04340b9535d80464d72875c25707992bb616683538cae4e02166c35315da15d41a7865719ca0b321a9caed0aea50e45ae84752d0a529c67283530f2e1ce4875543995da15d432b8353056e0d541ab94390d361e5c39c8721245a14ec0f78c930bca323c4df54398cae0d5ca14435386a659545a7536d87ee12da95dc41525754c7680d9684a607406c24240cd83ee0332576c3550cae2bb295dc4071d552bb61a792bb16ba4c0c24092690bc6106c5765303a5764c0c1a9961d05914c0e95d8b5d24d218243cb85e5294e4c0c29590eba1d614ea981c35705914b8e1ab89a0a5770d5c9c35203a56e54a49a9519781564436b228484a1d707bc6494aaba1d6103420c8eae93972aac4e58e4ea1d744c42078ec28d0f1d843434a018932581a1c1c21d03b204a4098838289fb13f45a28a009c9339248b9507fa4aa3a9a78fce4f02c23d5a724d5d303bd37de1ab8d53957612648b94c378932268255dc477157312649c34aad893226fa542c47715750f0e5338a2b14920f0c4b04a659cce393c7588e370a423b0a4e7c40f225d272e2079016931f1abc0ef497b9d6605844c8459f8092480a263ce13001a39da260cd530b6112660a2847b825a4f6a1c1c0c119f10cf63b1876b0e85088e0fd9409287106c698181b0828b088c0a281ff06aa05da0a2c0e906aa05d40a293bb044647949108265067a1074724433d893205141aa82b1044605dc0a191e5244205d415a838305ca15bca0a812f05ee566c23d8473067a57c498e96050f3a378c2dd94050daa14742f3851a867b099415885a5056a0cf42d284c088f70d540ba812f04460e0c6d482b5028a12648df847b2b2216eca028627086e11a219ecded1d5a159419e4383893205141aa8265056216941118177028e47940ba82b5025e566c1c182fd1b52498c2cf8473098e263c98e960525b6378c7bf86d10a3a25ec95d498f936e567c485c6f90f2e1d0a2cfc22323ca0ac415a859f12163ab4ac89605139e4d02485d4b92c0a567a2cfc9dd0b3e29721c1c2b504460d540bb814502ea04bcacd849904ca0ac415585a5070a0e0c23984c785622774263859f9bda0cf640e8235101220ec11182ab23ca055c15a931d130e1afc19e8a1d14fa263c4e644c7856a130652d89cb14ca2ae4524438382ea0b741c2812f0b4a479491091bf08f636a41c18a8509810e0e2dd85c32a8211a43e8843707064b8c1d44499828a0d5423b85cd0446479425e414581d20d540ba812f044605dc8f29221056a0aac1588df7028a3924a758c3709320b8417982f90a9e11cc14386e51e3e5594556851f09fe131c48541459bee0d541588223055605dc0a391e52442051483f826b12a6167cae4938ca0ff05d48f2922105c20bcc17c86e5263a2ab637295f1153e299a0a2cdf706aa2ab40ba812f044609ac6d48145055605dc0a394210562479491091bf056a034c23d84690fa210d4686851720fe0bdc17290eb06f652aa83fc6e509792ab66fb83550562088c1558175025e05dc8f29221237e051415a825727a208f417082f305f211ec55691970aa62e94143910d086a343428b8a9120fd465e23d949b16be576c234837b086a343428b907f8e92277c83f4df786aa088c1558175025e05dc0a391e5244211dc2378df72a2a1fe425e4df7844611048cb83e082234db40888df6ac4f1e5ca3055538b321002759ceb32aa547de390872d2c2d27764ee91f6a7d7016400d50eba1d643ec9f59002ac33008c9f78930a92315ec0ee530f8af23392734ce551d3639ec18a8e688ddf1bbc2ac8561223d497611f807f261e49744a9437785be0e0a198c331149502360468f0906ee524224cc49922194c563b39314abe326dc8bf959e9bff37fc728559b8ada2ab2a8ad6352c3209aa273c4e72b654336866844d221d348e6b682a72c3e51ca680cd231a0153b6a768f291e86113c79f54eda9da44742289140a9db115422991188c0b1da43af8604a32f53b41354e49ac5a30566b6826a96c3156c60a4b158abe156c2ac903095c317540014aad8c0e3394a8a4aab883210347244aa981e6465a498c23515b657c2260c4c112612836acd8419081e43b2260caab155213045798a0d131e2ab2554c9f71552263c5704aab95e2282c555898f8c262362498cb1516aa13045b0490b8c124d0497390fc8483090448541158482263c1078930819b07f408a80cc931f0904485898ea673083c99c44eb89d610eab10cfc908a63b5a961cf6508a63b2274fcea525863a7a7dcc44f088a3ee2aa9cea51d3e113470c52478156072492351a1901a46825aec66b2c4e1a6c39c87210e5a15d432b834f04ba09a415b955316ba5882aa9d22d07765a3c2f29552ad1f14bc2aa859d0841589e335865706ae0b241d3839d069e17ccb13968788d62d32502ca051ddd589e32b8357059219ac394873506820d3c13482b70776589a485c217121542e6055803321715a1623a8608ad0318ac240566f816a02fc48f56518e7e0b22b13c1fb2d1d587623a852b169d024e91091bf01254fa69f496789653148c293852916510c662cd8254827304e418c56198b421082564d0e32752146a27fc4ff159143de0b6803302d604b49bd487990f223ca83fd07f21ee43ac87d894d2081))) (q (ReplayFast.packedGroup 6 0x66c0d690a9277a50b4848837b27fe105cb2989b708de320a077c047003e12640698075070a227c0af945d12d6257c4ac87bb0f7e0a443d487cd01de03c404f820b0db64a8261bc657261d30062028c6a969b2d3476184131d4d2d3620a8419223d2c46ab58b3a95a7117c2104acd8f2616ec2e195ca957f006c12882d0956f1d847b449578e5e1c8c573962490ef3fbc2228ff68fd715944ab47299a461d2a38bcfaf1f723eac2248fa88e1b093415b4705856e0a86150826a8dfb1d04a6384f68c6b0adc12b95fa8c47193ca0493d48207040c8c744f7a6961d021f8c7710ef24414aeb9590874b0adc1ae8e6c87071844588431b8a221bdc3cc83a50e89088e0fe9632831312d44df40c18182062457641b986b60ada060c6570c12088c0dc80c10f2e14ec11385750ada1b949c342238cae06240dc9643056e4e0406085750ada1b942bc860908fe18ac135824b044631dc9c341b98cae03040c48484818306e423596850aea15b437281890cae0b24b2180c10be60e745a641b98aea15b437281890cae15dc2bc854d037219ac16487290e6a108424083bb07e20fbc311826a83b31c5c36986cd205d06e632b81b90c1106eea0f8e62837315d42b686e50312195c27b82c88313195c2ba856d0932062423b8e490c1106262bc856d1bee09ac11f807f055603ac24c80c10cae15d42a4866b03121e5c29d852b1692578417e9537063e09520c4cdf70aea15b43728c36825311dc8b940c18cae030430440c58dca2682060c0c5018218d410e84990aee15e42ba856d203604a401f93691bee1b94135927b134104a606086350af215d42a681290312062c0dc8f3b1bee04c460086d0825303140608635043a0e9c0ec40c581d218d2060c63501d2195c30486350376337c0948131018215b42ba8499203614442a69251063614ac2bc854901890c6e3ba81ff22aa586a062c609018a337c3938733043a57841c1831b24da34c43728223055647d4135431b863637dc17e431b8642595a0ddc6570c1214ac31a821d0af215d42a681f9037657845a48303063644da31ac6570aee18d45ae910c8c8f1b948b946358cae18d473686088c8304c401f46358aea15b437286570aee15e42a6866b2036121424082c90e521cd4135842127020adc12683ef0c47092cb1b461d89662cea2f6c25701d20adca318d368b6f1ce4ac942cd84d24a52100c7950ade1c842ff8641256a58920efc64f16c505364738abe826b04d433881df0bda10149c393190f3a52b4938847f0a720b34100814d00de18745ed4201aabe33a4100414d8d5e1e7420292710a721de43b581f51afe12c40a6847f0b6e127c30ec2ab196116de29c8d8d09be18241eecead1d66103c20a9103089a3c8a166d4ad080a4e1c98c85ed03be1e7493885390d5e0b340fe81ff0a5e15cc1ee84b08ae71384ae243dd82a21e7482e861c859b52b42029387263204d42f681df0f3a49c429c89cd00de505c16683b507760edc07b841312ca2934a558a1d14fa081c68342cd80de505c24586af1b0a14745d485b683bf17b409a8405270e4c64a5682b501560b343ce83dd0a1a192c35781df00de12c4a8f814d0ae5077e35794f107b2188ca7785b72226193c0ef4623891637a40ff85952bba16622dbc6af29e212aca7784390b6e1c3407b45b78d5e14bc55b95dc87bb1e74357853b03da07c4037848b0ef6505c325867d0a5e16dc37b82011ad61c8447642cd826a0ad405585ed080a4e1c98c879d295a1abc1ee853b03da07c4037848b282e188c32582cc8c47505ca788d6b29de182c47642cd8f3a14ec0f8852f0cfa0ad427486ff11da16dc16691c487bb52b42029387263204d42f689cd0f3a1abc28e83dd091612c46f481510c690f7615a879d0d5e1384325852f07ba0ed44908a6b1502293451f80b715a517b609a8405270e4c64a568473015627343ce86af12ca248410380630bda11c431195db0d5e1bdc37986f525320fdc22f869d0c8d188e357950d0c461184323c1df16c64e9c75945ed939a11cc49084711502027453e8e4d25fa293424bc2a9143904d6202938726321e74a5686af20364d5ca4d84f512ca125c32384731242083c09a86fd0e024a641fb9539280a080209ad2db0f3a526c53c8a3f03060ebc80d8a81044211c453e847312421dbc3b585250d5e4a6438284670bda5714245813510ee1d4c50e80b50fd64dd243bc3570501191e3b7876b0f3a526c110901b0d5e1014323921926c219f4ae2944b2531191e3b786af0f3a526c20294f10442062c37e87012532155402686358b2a18761ab8acc892f29e4540879d0d5e4eb453584970a5e0eec1db8a1d25de28fa24bc4050d5e53c49e28a6b14f2183c31a8a7d0c361874323849726c22b4410046358c6a104c43b53ad95021e74357847108e629f449085fb0f02083c03193810a5e183c315863b143a235c05a93acabb74e0429755d38a761e8423f529584be0f321a1d5390685234e30888d2962302dc10783351622376e94a884f0fb6220c6ed80da90ef17ec3c0863b10ee115a6c8c5e31b214df624c89bf08ee2cea82ec41d1a25382e2dc937c9a0f382c82e4a3394662952386cd070e1a302254dc56915352c662b4856b218928ce24c82b5163228caad4ca2d26ce284aacdc3b901ee09bc6a84bb58ade2ed2ac8c7632b51) (q (ReplayFast.packedGroup 6 0x1ee47cb4c0182ce30047ad41679ece41f40b38edb185a03bc7d841679ece41f40b38fcd2106114c7d850839a9211347df507d8b12011c011823710061eac7db8f6908224fcc26283ea82cf3d9c2af81669fdf117ca0d46cf8d9e3fbc7cb8fcb02d21b4cab0900f82ea26c2367c41f1c761b3c7cb8fef9bee2d72367c405083e10747db804904ca3ec40b493631eb5059e0b38ce11f61059e0118235100a1ebc40187ab008e17cc7f7935d1a2e059c06990371f9648542c487fb0d9e403c262862f25ae0fac7db841b20bf443408450378aee4eaa7f7c57718f2101420c840f07be3f2c7db800f0c9e16549bf8bf529fa1abc3b986089ae3080c3bc846895d715b4a3685cf15d64fea681d1a50cfe407266ec1db139927ae90b848493c349e419349d5a74658bc2e7468781560b8417682f305f2172401981b7038604b44ea823d13c2495c132825719160f3415b898525461d7c3b180a90102021c5b2946b0be227ac25586870aaa5304ac4847e93d71084234847e93c30ab412b81c3039a27843b1862b0a7612024f0d4ff1b2e0a9a4ead17905da0bcc17c826504ae1b941e682c9232d0c960a7832484ef0d9413b46df839a1d222e5c1cd0ce11726a24807f047e17242e582692c060f322e4c5c900fe08fca2b8c8b07991726317826319ba172403f835505d21b7c6468d69174235c4011841929291b7e3b3876f0b921d0c3ba86df13aa0edc0f883b513d627840e6853b22e527ae03f8d0313d63fbc2c48b150d92106465c85af25be58627f7ce010e2237ea681cd030d9232b45e28faf1bf6008c3f54d039972381c6818bd1004617543f54d71aafe35c22e4c2f90b913f9e2b584151a2d3ee616693808b933ee47f385c928913f9e17b8fe71f7207fc0f8817703fe1de43b381f90eea3fbc8dd84b52a0e558c9bb947729f64c527f7c76703e22cec4df853b08ee4a9a7f3c2691f7301fc11f82f104d53ebea1d8dfa8307060c98d4a33856a28ca1c8c7810f1e0e427d5d01b2b7508062ba82012cc13e16115857328c13da671d8cdf1f6d3c8e49d92cb125d3c3e14d826a9e1347c42974c858f3208a255fcc8521610c767848b8f157e0c745b24bc182c22f021e8d21b03fe323a114c22907a11fb63f6958e9e07178c9344e79840e082c4af43ad87620eb4514418f831e48da731caa70d71301ea358c069c17199c3484de98d3e382c5b54d8590224d2a5c5c777171602aa417c82f07c135fe86584b09ae717848ee4d31801201748ca427d8032004413e8d369a5f3c3c850832a9a5b00e46b64c498906057c6244d19834e2732641c1ab023931268da806c93930adc1e4826a81c303844e4496b88b211fa070cc831e06038484d80ef88364b22070c0e1206e320c7819291215a16240778fe7189242bc2b2896b100a1ebc40587c310061eac1f18aab1cf234645b64c83990631264e48e79255e03bc7f3841b083e426c69690ac9393424462490ad1392038481b80ef1fce39e4018896b10161f0c695c41500f531264b5880b10ba23ac73c496b81de3f9c4b58f03005208c24b5c96b215a03bc7f3929104e642424e4c26920f925ae07788cb1fcd1b161e080ab265e18222ebc049085d0bfe252804911fa35cc03440e181c2097c85640e181c20a6c82f828f01de3f9c6978d2b0abe39e412e907d13923c0c4b591a91006201440b87af05fe235413c909f0a8217642eb8d310b5e16c43c386c525e527260708e7904ba41f41558c491f0a03bc4e482fc9893057ca348c489a63105c20890911a92426a696d3ef10061eac9f98cdf098a4e2a121c55f27de10441214d238abe090c5b84cdf8abe104466ac04926b9038673c825f215a03bc7f393ef10161f0c12e907d05fa038466a80d32042426c01c8d6d080a05a40364cd599aa0ada070c0e11e06003432b90ae99ab038478183a305661824641c00d215d038607780e104ba0bf2624c0ef1fce00b42af93ef232a202c00487c300d6101420b92c9212128de24c80aa81c30384500c1cb0ce10386070825d02e9038612e907d04be42b40778fe71cf203847c2848302be202c40487c31076312484d93d3060e1b4c19d40e19a5a03824e4c1cb0156072c6968a0085ff0a3c14d82fe92d701dc03a909f19aa417a17fcc6520bd03be07790af05fe003478142ff81d2095c3e580ab04c625ac17f83a1056e3e1483e8d971cf200840af9037008e0a3cb0f8265215a2f5423f8813080a27224b5c0ab01de42bc179812d039a420c85487490e2a25ac131907d12de29641978335146e2a6412b881892d70bcc07781cd0e9242a413192172309227e13190ea8f97098c12b86db88820f32077c0ef1e061f2c0778f0304c61b6c17f889f006a54ac84f8443254e42a244fc0ef01d23c0a36dc0ef1e061b6c3e5d17921211b6e0778f0306f642a401a87cb0c120ad4a9586da8f9703bc781837b215200d41d392970db7110c84f437b9ac21cfc98540ef812a15e4131907d0cae08ec077826504ae39e48569037003e011c1bd90910db6227c0af87cb056e0a3c5ea88130f8601ac20294e68f970e8c30446db84c615e404a865706f642449de82fe86f74734b2940ef81a608ec32b8c3720be01d4131907d1a5e34ac132825705620aac73c90ad206e007c02380ef05fe0dec04f87cb08821ef484884172a250dee8418499012a) (ReplayFast.packedGroup 6 0x162e3f184490226111488c858b251e450c75d869302d2435c1749391241a1c4440488b905ae11f485346938fc6112422291190226113479f85650d2603bc66a912a8d271014964458b8fc611247e18ebb02c21f8c2248113089a3cfc2b280e9005a08d4405865b0a4351a408e42c5a12e1482089c7e3088a11240899119088240a2120c0f30cd2353a089c7e3089a111408990111e5209047d682bf81d21a1a120c7e3088a1134794963d21ca162c6cb906b04c6430412082e3211a03cc1b29223103620b415f830922d909063f18445089a3ca4b1e90e50b16098c6cb906b223e090438882c5211a3a8c055819b2182045c010815f13764454349817512dd1a4e2888684858b03cc33482c48b17111422680e91e5110a607a93e3297d044e08984411c9d044e3f1844d1e6e00dc08981418b920412089c7e3022611047ab4113889a3cdc7ad857f022603bc80b4113889a3cdc9d88f5b0afe40bc2a68557167a40940a0866902263f8a0a0cf1f205e26c4196840f009200842e98f670d8e044c7f180f3240a23ec3f0865b0f561ff43d488e30b1e162c214869307ce1c240a041139e3e26c4964811324c61a1493f93f71bee4c4a7b3cf6724c6128caa184d49ecf3f8c34880f327c526c60ba86e503b226c259ec02101ea0f8c78f89cb094a2cf43dd94069eb711348a48f3788823baa3f1c5f30fc63cdc8668f5b0882407a7adcf5b0fc63cdc2f990cd0aca433c7b3955f1d62101420d90af0092448a7b3cf37005244ec372823510161f0c86786cd1e6e00a475884e502d2448c20d94cf201d3d6e3f18f370be643347ad928f08820ba489d901f1d6243cc388920d101222e416b847d21393d6e3f18f370be6433422085f30fc63cdc8668fbb203e1594758802702c23d9caaf913b115e2b0c405800b0012196c7ad811d05a6069c8794f679f76407c7588161080a1c4c12e90529eb7407c7dd909d01e64b620a2ce0b0932519c568941509c205140f78539090a36d430f957b08d105160a48b650289382e29b872f0a3d373632584848fc703a405587e3221e113c89a8dcd1f76158c0cd92111d6137366e68033020b073470581330207041408194669c17073451b47e3806e110496483e1203e101420d857b1d62448c89d804901d2382c7ad80ab0046066c3f14f5ba27644d438785f31f7602ac0e587491501382e07487e5254e3eea3f2c0e902c202ac0cd811d0fca2024906488f901222e4405802d0cce223c70546f189320ad49a341838de2060a695c0251a551b1660686c48e53033c3944d598b9242e23fcc5cd0ff11db6207876c902b172440a4b758f2e356208fd179023d088e3b882228ddf0e645ba44eb8d6e4db2064c0c929f109062f986ee822b04542998240811f023c275410f821e4cb2785cc0d19e5031e31280c6981b0ad463c40a5806602940e185c91819244610c8533116a12644884f098776493a562c03d15890dd61da8374828b05149074edb8ad2599a71dc5c927951fe61b087f89ba3460c27c4d8b8e761ce47d04d598dee521a645c3610dc902f62e280bc98f303046724513a85e144c78581a71f21310e2f292d125fd300620e8481138746fc234497dac9e5942410c49909091ed62ef862c87bf362c1ef46cfab9a2732200c38503b657520b3d22912fa17c203dd3a509be154c09f849f18861ed2020ce3b080201ec7ad816700823ec412f82691c763d9c7cb804702d24d8a0b3c0411f62105471d407b8d9e01047d881671f9a158c71d82571ece09947e5807b213d1b3e0208fb1004a38ea0dfc0351a11059e0208167037e047c76d416782ce03a476d81bf818201047d881bf0c0e178c91e44019f96322c6004167808206fc71d81671db61b3c8cb416780823ec40df8aed060a11442958fc68083010420f93a7008338ec7e584190f723f340df80411e063efa020c7b91f9a15dc0df8d59008201240218fb718f23f2c83e8f5b02ce4fbc401881711aa0a3c9e985a1047e1ee47e68c01065a15dc20d8dd10802340c3be8821138535667e5907d1eb6157c8578c0099170cb47e581750dca1b4c0b4896c98f333947b947b99f961ee4600cc011f2d1ee67e58c7919163b6a03dc4190f7248ec03d4c8b8ab2007c8418fb712031b4c0b4890098f33f2c6458f5b02ce00dc0df8c7901d254ac98980a901563efc7b9808127de200c40b922311aa0d8c147825d056e3e5c10f8d590a9a0c741804d59a322106c0b48f689803098c12e81671eb5270e7e581bf1f2e05d437286d302d2270a0dfc6571f9a30047d881bf08a63b6a0dfcc01059a3f2c71d889f1eb6059c1568fb10cae3f3415a862f18f2090c222844f215a3edc325865f01563efc7e380111ab206fc0e480731e12334a83ec25721363f2a600c65d1f96195c7e68e3b0c5e424476d8c011eb6090c22690eb1f6d300671d801f0cae3f3432e8fcb0ab2095c1318f6718023e5c83e87c500f54246156865d1f96424415a80372a563efc3bb86571f9a38ec3178c7902ce090c2248fb71f8e16849e9841b0802054c92350eb9a923efa865c04900464d7411a93f310061314a8c50af82d24d72856c453088a3b6ca958fbe8bdb0c24070411f806a19ac3388579023e098c87593a11cda17b2854c035236541f60b38f5b20fa3d9a84fc2631f2d426e0b3909188823d6a83ec8c304c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc244ed416580ca07c40fc83b9076a05941738263113e4e0424c866317422e6c13786650dc2025417c81d31a322dfa332c66301d22de2331c49901a601fc2c480f70aba0ed40128047082e01a43e288c30b621afc074959a85cf01fc0b2858901ee198c1b381a5009602e401882370b92200c6148beb184619a422282e72869198e07b81650cc632cc20994a301ed198e22980f682cb01943318dfb01ee347c22981648cc701946b481f103f20ee41da8263113e352c9c0849901d2307413786e105f2074c68c8c6c834b06940b2c5c90171019613282690cc603dc03f83b9076a321c5c280652b8e34ac20a87bb12f21eac415841d192a3dec3188309284501960b285cd0cc62e141668269190e019464680f70cca1b1ca12845303f632ca363c3b7076a1a7c0b48415130626241c489a48ccb198c132804a8cc70194331822f0cca06941b3826905f91b062f186328ccb199407b8453088e2f2c3368bb08d2703cc08c466599c203da0b2c4991f71019633180f704ca1a4c018856b04d2019411a880b10ba114c07b81a5185231645bc406581ee198c3328693059a528c2b58031046a200c40b82dd070a169403f81ff03e20ee41dd83b50d8215b46218fb901a60fa42958cbd16f22fac5f38bf1181201941848a3311aa05946838a288d8310545e5469384ca03dc3318bdd08a2114c6538cb30cba14aa332c66504ca02e407b869308a632ca349c07f04ca2e140238269190e30bca1380b90cc650dc0ff81f10776310c7dc8c8101a636b43dd945c8ccb099416686650ada14ac1f495c28ccb03dc2b58265017246a440587c30cb6198c134807f1aa2114c5e58c7302be0674a2e4663812a172413280b88c2f1c8c397859a8b1722f43734541808e15fc36485408aff10642174541a476313a290ccd719d91386043845f014e36d4abc843a89b3117c8ed44bb89be318224ec3d510ae1ebc42d88b90d22150c917424182c2008412041ab893a06ac0d48f1c893b55dc87d442984162a721f5c1a7004e03cc334836515410fa62f18ce687633184ab29232871f205c4148669071d0e4e53a88f714490dd628289cc84f34fd41ba4217897626820c1c6130531056e1ab86e482a7161c20685b081f715548ef8baf0e8d00f60828455000203ec947815b02a644ac8b28eab002600f40b08d7b202e449c2b28b3482a7352400040fb820a00046a4800108aa060c0a9815b0ac244ac93e857f1a66405c89391a90cce115489588031012221c45c88f121da073c16e800d01f646bc23e41538002054c6a48eaa82a7054c22a800102c2352489591270882137c80b8685158603cc00641839a9244c20a9c0f5000205845618153080a31ac6a4901682a703d40b08ac317c600042118153001a352480b82db21d9056e6a48fb482a703fc3338561003e11540b084292a4223ec5e08241240a34e43f086c70d8217e438483b1102e221c3fe957d2566060c4238c650c2e22ca082c1051e6d050669983e10022004c62941338aca2b82082c001020a3b5c6a48f2f0aca04cc0248e20826735247978133084649f4a678e210a96101401182351006205c3d583e7237a0fac22c8541231610f477e807111ee09e2099c4a3094a3cf4922854d24f904162b280011a923cbc7108049081e05849ae40f18092103c1f440018fc6111422680031e52044c2b285d300023b5ca67928f080a106c7a28e211e5e008c02490af1e1a2b6c40488b905ae3c0433482e911e23c72000c0011e8a557c202841b1c42206c79740019836307c457888f1006202c79e88610cb622640ad8e2102c223ec000800b01e203cc78092630d0a128c26c843108b20414268935b042e51f2082c405081e505c797400381d2000c00e81130fc611140a080331f5a159411a880b0cb63a8c0b085208007044c3f1844502823a8c0118105223e03dc2c585650ba608d44018807102e1eac43088c9093a0e4c7d6810302660bdc172849921ca4234a94808502a641ac00191148727127408987e3088a0504082911f0b1615947518023046a201c464880b0cb6200c43087ab102e058453680f5222a03a40a9ce0b01ee174c053946700e2020c042941515a20e4c83584a309c214e413c937b051e054c25594e5220e412420791bc893b044c2b287e3088a05047518023046a202c32d858b039a3eb40cd849c820b1f8c2228141022604147d687e51d450e4e2e9851f0a2e1c1c26c85fd086218bc84941058fc611140a080f7020a162a056c08503a202b2162c02d115e4e24acc880a8283162c9d881130aca05047008ec3058a4b24202841b19aa44c2162d3b102ae05843dc81cd2c0d050607487e30226162c1c980ef115e201c46488091172200c3d58565028200dc9d8822f0ba61a4c38888f12a1e1a3c2a186650cc61b1c1628161098a13347558cf3237a0f944138a64858b22bc40488b90d1e1b1c405865b045e000408e819b014e0214162882d178e2f0c84b8a64858b36cc6d782c520e120b6207935c8d2722bc405865b0d25206e0b08cd48d2702ac6b0819b1d2e12760b0811c872703bc2c581411c6e044c2c581411f6a00dc3f18049072603b401180e919e63dc403e93d724190e4e2c5919f022615940a093b1045e19c40cd81d11f4648343888809117221149d983931f820d8c24e8c4d27360c0a0a0c0370281) (ReplayFast.packedGroup 6 0x200c14987ab2322152c2248f9d1a92476c2d58f9a83a709ec7a78e2f0046080c7cc81d31d9e08dc14992c883a7080c7cc827b1e9e38bc0d28fa52526200c3d5844d03a63e72149c8050f5e202c3e188030f5609ec7a78e2f004606947d2856504063e6420d81f11f350a46717827b1e9e080c7cc8d4904863e6a146c0372a5509ee10184411f3109d63648040840738bc0d28fa50406114c767420399c23d3c0d28fa5088a06fc7ce41ff81a606947d280e91c5e3b3c229801f089a11547cc8f9d1f4235240a08f9b1f3e07fc7d184a5106d07fe0d28fa501d23b3c2298ce91f3107e601182fe834b069471741f381820fa20d2c1f31d9e45e47cc81a51f46105c0f98ecf023e528c7a741f383e607e42208f4e83f3007c0d28fa30abe07cc6388803101620143d587c30f5e15dc0f88f9b08360f620f9cf9903e611447d041f38cae06947d18f992c9e01043048707120507c69c59443098a2b620e9cd4902823e6cac18f9e834b40dc7cc86510ada0fa47ce928901d2465c30485cd0886362c16441a18182181a0c0c6b1115237e4a0882530d421a64a5d4171982647ea0b2cce922a10486aff89cc81ef0ecc5b340b9800640b204fc51d11d901fe1848dd080cb1884b40404b80fe08fc0d28065009609aa034c70f0d1d012e07b8c6b0095019613181d300ca03dc1ed804a80cb05c4032816500ca05c4025803b006e007431781a5009601fc32b8c231bf62f2c6398e07162a011c4578803100a1ebc3fd84111b6e35246e980770f5203cc07a8d25273e3792032c1710c5e012c01d8037003a004c00883b7077217cc04f84710242159411a8803030207e42ea81a105a201940f880b900d22f5a0f8c0f70096526421e40b981e6159411a88030be6069407b804b000207c4a0b80b883e301fc02782431b5a2de20d0c04b006e004400780f700fe1544330855307fe02ec21e80b8830300449fc412181ee012c03f83b707762f745c28c2f284e011c09081812aae32020c0c0750f5904860d28cad00fe011c3de857e813f0694025803b006e007407b807f076e0eec6da8459013e2f745c28c2f195a509c023844d19364ff46a48c81192a01d46f9409f81ee05c46da862f009600ec01b801d00220edc1dd856503e208d40ff880b0e0e196c28f819b0242027caab81f882432f5c0c08120813f012c00e8565046a202c3e7803b006e113403a809f03e606840a08bb083e7159411a88050f5e202c32d88030f5611640d2804b040635c40f9814104ea46746ef427580fe1fec12180631fbe3692101c565034a012c03f83e31a9200f462d87fb00c604720fcc1a500962f9c67d8b91089a07e20ffc5650be6069402583b7077608d440388c90bfa17447d785d30baa0a345c881f999ea090c6a48cee83e317cc3b3876f0e82012c01b81f1007607e40ea80f700260edc1dc83b507b2153416883a9060507ce03f8047034a31b455a8c5482e30d540b8804b01ee0f642a4800f034a07fc3ba9155137e12dc542938082e3012c01d81a501ee07fc0f8817122aa26820e9c0f72abe012a0d2c04b01ee4e9a0d0c04b0dd22eda0c0c0f301ea2fac9cf8c0e82bf1594389413d888209aa07bc04b0882012c20f807f047e09ac1ab80f70eea012c20d81ff096e4df459d8475270103de1aa95c68173367c6db844d180501a62268c5a80cb2fac0068d24809701940348bc5017201a402580f7027a114c5e5413d88a259045de40b9827a01a405c85c916f104f6034804b04c62e6c1798b7f00fe0bd416d8bd103022e52034c04b00ca03dc03f8025008e057c131889f2702034c0d2813d082e074c03487bb0f8a20ac42f8ad705b606820d2c04b02be227c9c0806501ee0d9c0d280e918390696069826300fe011c012841703a601a43dd87c51056217c56b81a180fe0bd417981a10bda35520d0cc270d9631120afc0f70096019403f815f06ce069405c85c9183a30a45f58417062a0ba45f8415f80ca2eac03f804701ee0094025823f02be105c0d080d300d21f1442f826b05d20bac47e8c2f184e32e20d0c0f700ca2eac025815f034201fc11f83bb1391068603f84170b1218bc2d78453118620349f781658cae32ca0afc15f012a0d4c68f415f856a04f604a8d1f08a214ac6f7404b80ca01fc11f815f04d601940b2815f25a207cc03f80f70ef2080c1da804b195a195c64980d31fcd012e0b285f302be4b44025806503e601fc02380f7004a2eac3bc820307560ed420b827516de323464080750cae324c069849900d2338c0e9924d0f761efc1488293105636b43e6965d15ae04f404f88d71cf206840f4427580fe105c02391b701a62bb2025c06502ca057c0f9807f008e03dc0d2804b0172172460e8c29082e331432b944083e70b9c5cd806502ca4b445e2815f0be603dc03f83b707560ee45718ba1170a2da45c882371006202440b884503e6172416b8b79172a01d41b28275144e09ec149865706261764521839125e507ce0af8b85174205949688b9100ca2eac05c8b7f03e60d4a173c15f065a0194a2b415f82ca019407b8263113e4e04069849902bd074e02380250aba162420b84c082bf4b4403f83b707720ed40e982e71ad233ec6a5826f0dc20be41718c6d1a42057c184836512ed0b9e03f8047152d074e03f83b707720ed45d08b9b172209bc37082e3172a)) (q (ReplayFast.packedGroup 6 0x182c340939b0ca618fc310948b0d7654f20efc11d17fe00bc2ad81df10b64efa0efc6571172182438386c90d1d04762938523023a302c60f856d0c9e077c67293a10bc20aec5f483b70d7e54fc5f9887302c6225c269411d8d2a35f46e7864f0ada077c9d085e1057611441db86bf1b923504295811d1abd1a5622380771b1e193c29485252772077c38385d1057610c435f933b10e518fe29485250a4629bc2388a888bdb0584641449d8ace12721e0d1ad27850de6209869522c104762938523034e058c269863f02390dc66758d7d150a466a18dc79d2731039607480e4852714942918faa81cb195c0728287812a17cc338860903cf1d6c29281e303ce1d44291901b25ca2d6c8b7894081cb195c072941b279a54bca958013006a18240fd80ab06360adcb0f824b04ba56d2072d333055a0a1c1e08c0d01562a4436286090bda0dc41bc80e4850f0a1c1569332850f5914149427984f238241438a830d7230aa548cc0d232d1ae632b86b895072a4465d8a831bb209e47048aa18af20fa254bc65718f12a465418dd917a62a446cd8a971b7e102c8d0886a952f2f4c14382791c12360422f80151a2630b47014a91850e09e49578e0895070a1c13c8e09088e4abc6cd428784f2382414381f31bb10a1e13c8e091522366c1438e03083a15b43278bd31b7e102c432887119ca54fc682428797a60a1c65d8a831a0a54fc9f8887495070a1c65d8a911b3615ac5418c2b080a09e47048c0d05263c2c5ae819b0066355c02091b91a623122548ca83185609e48bc8e08950b21b4a9f4a83850e32ec20284471b36106c20f8bd31b7e380ca8893c294db14a4291847508da29c2143c2791c1215e41f48dd9023e30ac22382868bdb14942918a8884f309e465d85ed185629b422281bf1bb129b613c8cbb0bda30ac01a91711b3517b613c8cbb08a60a1e2208d9a84f309e46cd8bd3082a09e46cd92c5050d102e29485270092102c1f3428797a6008c56d427997a6008c2b282791856468c9488e030a521eac5fb80ef1b7d09e613c8ce91c0509e65e9852927de200c3d58bf7089a36fc6a48dd8828f0a1c13c85ed0a9e154c0a3958094cb18240fd869f074e1b42521ce0f1c8e114c728411382263d1a519c70f08f91ae607491968cab1ae432a494b92964f9c22e4a2982ce5012513ccc300d5285650a84132575285650a840f081a3a8a50ad639220d276e19686e493830d7457b49bb8d3e55824d8c811245126568a484208293013468941118292089c22f8463022208124c1c2ab143925de517832f12c9255e14486f70ee91fd63c087f492a70cb4b41826e8b474bac2d180fa928f0adc9168c9292630a8c15b491b846e24c2481c2f305d209aa314c2b70c524a1a464c2b7068242ca45ec9cd0416082448d4145a7de008c650404b809605122c5c04b0b1503ee02580fa80f7012c03d41038096040a459c04b171d22960258f848fdb012c3f6489f8096563a447c04b180d0c76025831c8403012c100488d80962baa417c04b105d215e0258b8a8ae7012c2b948478096255a2dbc04b0b6d21160258d7e854b012c152483780962652416c04b2aa5209e02594b89037012c87b408d80960232403c04b23ed1f9602589468fc7012ca1947e180962b2a3e7c04b19f11f3602596568f7f012c99047bb809654023dcc04b2c2d1eb6025962c8f53012cb0947898096582221fc04b087d18160258604838f012c0e3477b809657a22f3c04b0bcd1de602595e08eeb012c6b545eb809617aa3b9c04b28b51dbe025956e8ecf012c64747658096563239bc04b2b291c2602587368dc3012caae46d7809653aa363c04b292d1a7602594e48d33012c95a467d80964802028c04b00a11996025943c8cc7012c8c7464980961922296c04b0a590da60258368809b012c02645998096166232ac04b0ca918860258bae8bfb012c5d445ed809628522ecc04b173d17260258a908b57012c5be453180962d92297c04b0cf9136e0258ae68983012c56f44b78096254a1fdc04b11190eee02588bc8773012c3bd43b780961b5a1dac04b0ee50e46025876486e7012c2984289809614ba102c04b0409043e4528a83135d039628895e70591030e02581b72b46070c026405580960ed41c8808505120b54787826b13c60a142a783730302095402a80e50316030a072c9e30a9e5004072810f05f50dce4f1854f010a0a14915944506e60e6c07288e701d243d2072c04b04aa254c0728e3e85ab03a46cb4289876a0214871892d13820a24787823b05ea136c0c582d4876b012c1da96090db22044573829f13c50ed6ab1892d010a27041448d29055602aa1d5d0b11fd2338473d4391810a1264055821b0f110dde179930886cf083c966434d828e0d3493a8367044a0d7c16e94de86cf09241a684992d150d4e10a8611016e376c4a543159bd60dbc63d89de86271a6c3518554860717345e742ff88be0fea173d2fb19b5046607981a702310a4e60680aa8523012c2b686d90daa16ec5d7869d2a0909ee9e9919924f1080e1bb83a883ff32ac18141d383a6103c2038e8c83a7438420a8e8e834b080c7cc81a519d23e8a0d2c27b1e9e080c7cc81ff034a3e9471781d31d9e4a4c226880305263e743d58d4905223e6c317896b17ed074e0e98fa104f63d3c7178023034a3e941018f99046e) (q (ReplayFast.packedGroup 6 0x149c291826718b112ee6d0921f18ad12b629485270a46101c2688893112e1eac42d8642890f111463a437d888a31720d0c02704f22ffc0d08bd916f60aee293852318b20584133c41516a5068601381a117be009c13c8b7b18b2217c406920a8343009c13c81a1057630420d0c02705e6099c0d08c0a84cf009c5fc85250a46137c25d81a30e163c945f4837d17da14bc1b2853715a9068601380e5088a3092047c86d2415009e1338453011e009c46e8267034209e425694cf090e1154634448784f2099c46e8027034231ac04784ad0a5a121c3408615115e200c3d58d491b5614a42938bbf0092103c1f3468188aa099a296c4551b9112b663584870a4e148c27a94cf0282185462e93a7115e373c5d9880b1132096e3648419099d023e01388dd034209e40478dc32a46224440694cf18d631744578c9c811f009c46e8267034209e46a4808f0a4e4e9c1eb8de10d022ee2047cc6b10d6219c40687b12a46115430a88af299e318a013c8dd1afa023c0d08279004e360c6da845f1aee548c44488630d0a2254666852704b6363c9c58ba6811f099c22a8d8901ca12b45ba808e895b009c46e8d7d034214a4292852716062cdc58e811108be26b4aba84cd1685023e294850f117e2c944fc85fb013a553c590402784ce009c22a8d88804f23746be85250a46137c59f88dd1afa12ec675807504ce175426f8f25027e1a1413c85610a6e14e4297852d24a23144013808f08be35dc2bb8d8f095a097c6858aa9199912b662682db04c6485c69a8d79273209ba047c08f0eea12b4102468591ba35f41338279192211546c4898f1b06137c52f86851a15297e13c8c9104ce23746be898f1b0611546c49293101222e426f852508fa17ec5a084df0c7d263ea918b73112125069498c9091bb113413348bf8a1e11cc09048958a52149c89e486f889a114c6be4681a716369a133c0e504ce2f322bbc5270a461034340426781ca099c6ca85771b7209e429485270a46103c02483e710ce225c26784d10d9205846fe93bb18e915de07282671b2a35246ea8bcd01ca099c6ca81a10aee10649d38dfc8aef01dc07282790a521494293852307b2155c2b88dfd0d92133c449889710c222fca99843084cf0684072802b088e37542bb82671b711f8620a95248aef039413c840722c221543d5857684cf14a422f8bcd082a2be20d0c1a1080a039413c82671b2a106c20f8db91bfa4f0c2ad86c90d2b1eac45d815284cf068420282790a52149c34a86c504ce107c6d98bc700920f9c43387b1089a373c20f95231bc2050422a8df084cf1b1420285290a4e35dc6c78ba7003e01241f3886b0f8a20341338ba709ca34d2133c56104ce46a464846c5883610746c746958d2a106c13c81a10d92101429485250a4e148c2678893110e1134a918d7d1b06117c22a8d8909be29ba34ac27903421b2420285270a461a546bb84cf1126221c22695231b42369c0a084551b551a563648561080a4f0c2c391768c2b32746548141194506860d0802b080a039413c916110aa1eac2298db90aef102c5e641a181ca10740d084531bf9068613c802b06f104762298de681cb09e4072811d0aee068432b840503be2d745f985270a46030463c860717d21b342f184cf1816224c430953e83bf14a4291847708de2c7a0d0c11d03be178c53681a083bf195c13c857703be04742028447005618242288dc90e7e357c8b0885510be205c4068615193a15e43038ce50ba233dc7a0829306ca273468a81a72a8915de2bb811d080a039413c841b083e1b141f486948d8b107c20d8577080a14a429285270a461b146028db300ee1b242678893112a218446e953f086233c42a28d0f0e0e2d82362c5290a4e1b149e183e700922f1a362c86710ca225c438953f0d8a2a5c67e46c58a4e148c36484ce8d2b149c2918dcf1b421a06364914b2785077e08e84050a52149c06081df083a2e9c6bb804907ce2194438864f19ca473c1dbcceb06e354fc6be41df823a09e42948d8f0d92077c23b846b16ba1b9453941df823a148c0ef8b5d0dca2a4a0efc11d0a52148c15a846f0c122ca44c78b32823b077c95780e5023a0dc42238443182d0dc65ff844b1b11047613c80e5255e077c06081f3023a0edc1b88bff0d021a3e2078ba68d0314a429385230d0233aca9f887310de225c43184cf27860f9435f8d8f0b064f52340cc0d0bca0424149860a86e30edc0608567088e101c340953f06e22fa2340c5290a4e21bc430886310aa190e4de83e6876f35dc2238c04823b178406083eb03be047495780e504f2190c3f083b71b06548c44588712a7e0dc467543b78bc203041f580e5255e04740ef86430fc2111c1db8c108c8731442238bd88bc3194c399860887d7190c9d043b784f2039415dd5230f62216c62c8b7a83bf4abc0f980e504f2149c6058d7d005611446e480c106f2373c32793b9111a4e84393873317660edc9cc841514bd047695781f301ca09e408e81df004e0aec6be83798a4e148c1bc42bb84f203940f992af03be111c15d880910e654fc1f58cea8577077c08e80770a52149445c82bb10ea10c42a28c668577111c40682bb07d7185461b8c9086e3195c67242bb903e111c2258d892c8233ac2258d890a4a1ec4abe8d83004e356c1b881a707d632444e68d0b244615e414983630c12) (ReplayFast.packedGroup 6 0x1154236846f03aa2d5449f821f29ba2bc2133c489028a009c2bd84832abe33a48b2841b0022138c2a3842304ce175c2b0857788d6143c21d45618912009c34487570ea2149c291856116b20e1438c88790aed175e4229575125915de29385231652115c23685fb16a9158629385232a0612cc59c42678e0e406c1334547804e149429385230a8e1cf4972901b2a0612cc5a84547804e14a429285270aee1a944968677108a2abc2a385608aef14a429285272aea15dc2b085148aef151c1ab922889c7009c8b280132abe106c2bd8ce90a52148c56894150282138c2878511159201bc0fe95032b0e11a45384483828a01c401381db09060bd46544483804e120c6e4844d1bea195c39d860889072efc6a48dab057621ac40693ef19d237c20a2c1450aae107c20d8441228e15dc20f841b090618542eb8db302c2157c9ae8d31162d175e15d886b0f8a175a30ac4410836325c15d804902c24f3c43545d184b636e2241c441083e106c5e38b87175a4f0c435880d090505160388557083e106c0138145088215dc0d385d1178e2e1c5d68ba327861cf4435851f101a5a149498bcc8ba3069c0139165002615eca90825b1b4e35740a08ad1282a138c39e8ac90a3e1abc17595c8828b107c20d8071088215dc0d48ca9177e36ac6f88161028915de5c08c5718de30c42af90ca8ac311ac5934557aabe009a244c0710aae15dc01384890a1614a429285230ac236545308a6314b6143423880988aef155c01380710912142c6c485610acf11546ca45618a52148c5318a5b08e611c482f4557804e01c4244850b0d8a2e9c296c0270a4e148c17882f91a6a3244369816927de552426b450b88365242244c027091213769478d768913009c244850b0ade14bc435880d0a5a365426e864f1afa178c9c786330e421cb41dd86c32a8e45d423086988a5f0aec5d3452d891209944a0450b891214a46c78587278621ac3d587c5101a22ec2858d950ab22e9c00f93ef1922095c13194070b62333469a83331ba1142e2448d8f2786009c2ba84dd07d235f226ec02710ca21c4294852500ee10c422585d12226362224ac48508fe406c230876713e51226947802687834f0c15d8bc680e3009c0388bd907824a3c5ff43c180e22f6401382f917be528c20a8b7a876f19cc07f84948403178c1008ddc86f3104c79c427988261574a93951a80e301c45bd41a1881203d61e0848881cb040429b8288815b009c39c866a80e301c45ff85270a4610540b084d1112e216c9a888eb17be099460f4071804e557c20d8b7b04b63012013c279004e01c4056844119d22f7c60f8b7b27de202c44c80f4815b03940389291006e09e41ed844108360de40d080ac86f331bc2bb8c568343096c0b08db3192e0684aa493ee84b7149c2918161081e137415d41a18a4e148c36484d281cb03a407240f58a4e148c12d40e580e24a4407a87ab299e101420d80e52a962f1a072c07101ea1eaca67841b080a1a1c94880e504f20aec6dc81a11b650aee29485272a2d068629385232786325c364920d1016226426740f59176200c0389291006e039413c94cf07c2106c2ab80ad01ea48346fe80e71b7103d6038803707c2155ca67841b0d0e045c948827901ea325c073c6c902a502b65e38577175901c6073807101ca0edc05682bb06f2113ca9781a086f301c41db80ad01ce0aec01980e51bea1114a958dc8857701c41db837904f20aec07283ed98d2113c63a43b781ce01c401380e504f214942918bff1b2a362438783b711420fb21dbc02717fe09e40728d9500e2362438780e70a4a148c1db83eda8d2142a1dbc8a311c609e43d580e51b2a01c46c484491afa1c3c1bc85290a4a148c1db8d7708be2c7c58e8b7516490ede294852700920fb42a188f886f32e9c0388bbf01ca113c5e641a18886375207acc6f0d0e32ba073c071004e039c0748bfe81cf03a4056c02701ca30942278c1680e3148c073807118a202b424c8ba702c226bc24c852908e6269a056c37901560682047c087010a0eda038c0ad06f203940738d95034209e4294852528ee1264343807b256e2e9c6488d7d00e2174c0478430815b09e407280e71b2a15846c19523110e236c05691a71ab502b60d080e701ea314401982791b06548c4458871015a33aca9f8d7d095b03a490f40f584f2039c6c1952311221fa407a88fb174d0de613c80e501ce36540d081d11ab61c44133901b1501099e29285231512144454a40e7834209e41338499095a039c01981cd28ee4a5c5d98dc3004a1f82073c499095a09e413080e717660aec62e4261804a00bc5c040e781ce09e4293852306f212ec8b0885b112e133c3668261057637dc623426184c22e0225dc405082a101c5e38bad08be1654273836884cf09e40d08267095a12ec5d9921f170200bc1bc8bc704c210142038bad08be124c2738db50a720132130c279005e0de45e385270a46309ca92885510b62ee43d5889709be133c8f786cd08be2e745d6889504c22e3225dc279004a316420a82bb10aa54943d5840b097614b462e88e518c514b690f955a895b09e407284ad004a105415d84452a4a54d2256c0e5088a2f32133c27901ca055c1338bcd088a12b226ccbc704ca2e1a256c2790ace055c2568267175a068429485231766487c22f84d90a9e5614a578b1e84cf)))) (q (q (ReplayFast.packedGroup 6 0xac013857b2522464420283c0815b22244318005004e4a3c347852e80e30014a8d83b7004e01c4172928f1a1501c6015802727623142002c5290a4a149c2038071091e1234002817880e314a429388890f62218c42d83e507ce14f44de402b815a04740d48071028a00ac29485250a4e101c07a848f091a05e6004853f1fb60f9a07ac145023a06a42038071005614a429388890f62218c42d8d8707c902b608e81a9004e02b40bc80f50a7206b40c28c6304b62ee208ec027015a05e407a8539035a14dc0a2807108be139c080804d0d8e11d4b27811d004e03d4056845f02f2040429b853909ce013436384752c9e06140a280710342009c07a80ad08be05e408085370a72139c02686c708ea593c202814500e254842298bcc8353009c056817901ea14e40d6818500e205140158c570352369c13c8db2835b137c09f8826835305140d680ad01ea01c4013856f03aa11d46c881a883ab149458180f502f202b401385270a1a137c2eb8b00835b02b40bc80f50a72051420984ba8353114c6dc41a188a631d20bcc071028a06140bc845118d105e60bc80ad01ea009c23a8d91035105e605681450a5205e40d68df1082606846d5845f15f106b60a2845100e105e60568027035219440bc40f58a4a148c59f836b00e2148c04e80f5056a24ea07ac07106d60274291893b0a52148c538852308de298c038814508a606b401380f50866117c31981d481eb01c40a28453088e03d40138dd50e72147a1b5c0f50a46280a0d6c1ad00e203d415a8482835b03d42918a032a9a06b40a28071004e11441e881a91aca10cc5e441ad830a01c40d381ad18d103d607a81a9030a03d40ed80270aea1cec30585e307a103d601380f52a9a54f4b2787390aea0ad4329861f0ca21d94576930681eb553407a814500e2148c22384531baa117c6dc8407160907562038db881eb14942918b3f2a9a11b40ea85112a9a11b420284f50a46117c9a08185028a009c344875b0eae1d442918c751b7203d45a3836b169513ae236860889c71ec41db4489a2d60eda1e8c14500e2111c2288dc883ab05140388027088e114c2288dd52c9e37220c2c185015b0514038844708a611446ea80ad1b9106160ea818503510806258948d0965061601385e3040215d40c28679248a4ddc27487670c364e820c2c0270bc60614100c5750e5a194c3014185804e07541e88461040254f42f18575030a1c843b34185830a009a1e8c5e30aea45d43054201804e11c46c841d5804e12240ea847107a21b0410043d180e2114c0a24201804e122417c845f028a32d48198db883ab149c2918b390912117c2308027100207540a2807126ca55d43b087690b6e114c23080270a4a148c100856f07a210cc59f44898a5229aa100c071028a00ac6f38d271bfa0edc8e0837883ab0b9401341a9828a01c422984511be905160d48145080a155a0d4c14500e206a46c481d51b1e138c1008d8886d31974013856f080a173c36c86d50bce5012100c65d004e10142b381798ade178c100938f0db205e439083ba83ab051420c8ba68353009c0d48d950e7218240d486571b2906a60a2807103522e9c20284191b1e075427381011b6a14e429b840f07760da46bb426784ca363a0eac44d1af906a6038814510de117c3478d76828b009c0a282670ac211b40ea964f1b2a01c40a2848904ce06a42a3856108da07542928523167e2d1c28891f883ab05140ea82670ac201c424481a9004e3624619915909d619d42258d7d2a8e159a2b0c54704ce158453684808ac312240a285230a8e14a46288499135205845d3454780e212240a28267035214a4292846b08ea406cb428d95092a2cbc2fd8b30835331440d4846b08ee2734294809d123d06a601385290a4615844fe81a9034e151c6c4456188de120e29189d083ab099c03885270a4607542418a0b165211bc04e893e890714a4293847708d627ec04e893683ab099c0a285290a4a149c0ea848308d6143c59344838a4a149c2918b51165214442368b590c1255545aa41d584ce05142448d890906076c23a846b2036088430494d303a9099e24480710a521494293852304ce2c345878afb08e624cc04e89f3092b143c0c6822103a9099e244814518a201c401385290a4a149c29182670ac236240d489ef13ee27d42398471089611546be8d95086615d49c7872d0dee12522b0c26700e214a42b0810908e62be22b0c2670a46009c0a2848918a201c44fb81a70a8f58c46ad42678a46099c58285250a1e2c0a133c14500e214a42918d8904ce15842a38afe8ac305146c4848900e214a4292822103aa063457e854788be138e2258d7c84cf05146c4848900e2009c294852504ce406c11081d503ee063457e847117fa159a133c1451aee12246198071004e14a4292852316262bfc61d818d04ce15d42b7857d1b2a363c64895312525099e2759566828b122401385290a4a149c291857b028a099c27a85470ac2138c5898aff161e30ec0c6956716be07541fb95e489c713d461981db004e106c2714561828a30cc29485250a4e08840ea818d0aae106c235935326d62c9a2a3c14509ea009c2a3822103aa47b4235955e8a8f0514013857b07b2352427a8c3303b6009c271c57b090612cc03783a72751120e27a81db070a01c43ad85250a4e148c5a88b29031a) (q (ReplayFast.packedGroup 6 0x249c015c49912d1009e2b784db0aa9002e534892b00c625ba002c027011e002c029802f0056149c29180a1082a0584268889710b60f542b180051bfa047c657400580a6002c01780a1082a149c291816109a2225c42d83d50ac6009c002802b04ca32d420e86b88143009c04784d8804f023c002800b00a6009c29385230ad602945e380a1173a058c32e804b0d7e2dc4aa484d281430284052c00b00a610540b081448143023c1348bc6811f002c047816100a6058c5ce8263278e2e1a047c00b00a600bc293852308262d4c1bc4005800a2eb4002800b00a6149c291841502c205142688c97112e216c47582651b65014e002802b004e014c9d88d7680a7014c5d3808f00a6002c0158027004202846c78595014a324405686b90f5236546758adb1006029c430836906e102b6013865d0095029602982670143002c0b0808f00a6045c01580270a5210640568c91006a0bd405080a51afa117c2708499132d02b620c93ef014f002c0b085270a46202c44c84d0811f014c202800b174e058436281170056009c29385230142023c0528d7d08be47bc268954d113611dc40693ef192200d417a9579014d028600581610a4e148c43a8873101a225c05040a5814a02b46ca40a58016058429485250a4e148c2e98431000e15fc3e087bd112e2014050c4d70da634d413193ef1921014e01580a1004d002e002802b004e002c0298c5118ae02862bd807188364642029c00b0056014c0e18071146e4ffa038c02b038601c401380f50056070c24c92b680a7002c038802b00a6028405281b7009a0492052c00b00a6126401580330142457471d40a18056009c040808307f60b9497b93b1011e360c2448d0a80a700ac04a80270a4a078c0528087010602149ff81cd0142014c276928f011e35f46758875103e18fc1498925151e2a2c97e88d4814b01c401380a501eb142c013802b00662b1c6c182e505e2342c69a8071005600cc07f8673076e224441882c30612040c9f58ccc814b01c4061802a80e3001426e802680a7009c33c9245000a00ac29884ab09b9002e015800b00a600cc03880a501ea00ac0198027014a19e492282f123ca00cc0529477158e14ec0618761261903d601580270cf249140028081010e020c29883fb095651dc6d584431b4102961138221158d01c62918a7a80a700ac074800b0056014c038964718ea029427a844502390296015805300e2591c1f6407180a62e040028c5707a600ac2948523165a01c463a8b5d1fde05d462380ab02d24b9427589a880e355340028c5708be0df2029cb81082a148c5828b81082a14a457c800518ae00ac22f847118ba465c243400b8016318c1308b8100a6105463780f502d209a4623405380162e041308c63082603d40298169188d014e01388eb10aa221c1db82d91881012e2b7804a801700ac074800a80971654625400b804e01c42b780a502f205a420a804b005600cc00285250a4e148c9a8885510b621844438897099e1afc0058da70b2a107402985cf092641740c884711625002e002802b0a521494293848f091a002c2a28431030a34ec6a0805309250616178802680e302940bc816900e2009c1788d4c82f301c40c28005178e2eb420e80050056009c5e38bad0b2a014c2498bf5176611145e6865102f1014e00a8052814b01c40d48405082a2ee45e3802b01d200ac01380a5010e02145d98b932a7e0b9443984e3172d02960028bad0b2a00ac052959d035a4ada052c595004e15bc01580330a4a148c029849326fe41740c8860d0916119c4ea84711371014e02b8053014906b602b8017006606dc0e187ba8353012c0a2c5270a462d4c9a840f58a4e148c0a284d08097149c29180f519462e1c0128415028a13440b4804a828b14942938893112e221c42d848d0a7e0f52038c413004e01c45dc80f5170e4d4442a8887076e0b945cb40f585f2009a038c4130aba009c2938523004a0f5442d889709a205a461682f90097009c1788c88800b0f8c002807101ea051450a83c10f5621540258bb911d63782025c04b028a098407a807107c628541e087ab10aa3ce407a8c6f04b62f1a025c0270cf200ac019924526ee012ca3b8ac7036e06a430686632a5906a601581b701ea01c41f18a150842148c04384f10ebe4d4c531404b87c6009c33c9245263e1da424c937701ea01c4210802b025a0bc490e804b244213c20a2c07101ea363c2068ba704b614b462840f5804e051407a81a18ca215bc1f5940902f318141c894fc81eb03d40bc418581d200aa0a2c0f5028a05e65e6802b01d201c46ca840b0f5621544328871005605e46ea953f19fe33cc6cb8033196a31d42b58c7c82f30f8c015952b0066174463a414581ea00ac04a8651028a4ee40ef81e7015505166c88026823b00ac62e807b18d103d607a8071000a00ac0a28d83174e012415d886b10ca1f14438808f02f2362408e9477093254a20bcc07100560aec4328871011e00146c185f309ea096c2248c511afa336401386790ade0f8c0158033248a4ddc274839127520bdc975930c828b00142228179089e05120bcc0f50ac600947ed840a828b00ac5dc8bbf00f62eca08ec42f18a103d603884070d1d02b6015802701d2195c6c8828680e3009c2bd9149005500160028071015a03d4628825b174d03d6038888910c6) (ReplayFast.packedGroup 6 0xaf47c4848305a203c415e8f89045e0cac76693b101d201046b0832886573e4c2ac80f1057a3e247168325089a3e340a083d71f1d0b4615e8ce91f110af615e82d11e990af6132832b1d9a3e4c19a855d06563b3415e8f951c5a23ac42f880d154246a47a6432b857a3e5432b82bd1f2a0cac078837b01d21ae4b2786e505910cae07882bd1f2a0dec32780e90d72593c2e682c885a3338471642bdac1a38b415e8f93082e0cac42f880d08a63b3424382d1010e11147c644879f2608dc7a642d188a642a476642bd9c5a09946708f4c81e3121c76680f109163e22078c4411f22121c76680f108a23e22078c4871d9a3d342478f95089a3e346a48f8b01e218bc32e8f93048638b2078c48f1f2a3d342438ecd091a11347c68d491f164a4c40187ab01e23e4c716902117ee034c4b540f1891e3e547a684871d9a12342268f8d1a923e2c949880310561eac2b2825f29e63d740098e2d1a36163c7bd82bd298a03c215ec307102e17549c987fd06c60af433082d11ee9123e957848d9e9a38b42468f89083e3e4c2af8324891b121c766848b88a23e42192c405083e106c19244898a263372243c4871f123e4424486570c12047c338826101e912262278f94890f100c7c68f9122f211247ca448388823d32201c08707e300dc8d94335888e3e32195c56307a90ca63448304864b3e2c8658f9286471a54ac142838daa179c013419393be064c5d2855505064b7214fca7312c60cd45254279842a083c4af4187a34a100c2ce89e0829f03ec32e814e81f70e9c07d414f81461a7c4ed40fb81461a7c19686e501461a7c3c9832d0b76170c1328acd0dc607eca3d86b125da2992051c3a720360cb40a7832d1cda120c0fe80a3030e0adc3ca829f05121bcc32b81fd0b7e09e4351832704a603ea14fc645138d061e0fe8b89055a0fc40c341fda5d6098479d41879a8642cc0f681fd22ae20546e5414f864a120a051c483065a0e9c0518261053e061c3bc8323029d061e1d3821d030e3cec5c495b103b604c4998429f89060cb480e829e8147120c196901b01460c962888b10863b1c8c3978288829f095c956944f0f9d028e1d3821d030e16fc975869b2826053c195832905ca076c9a780a30639053e0a795bc84a309441924483865a39b4137446592ea25c44b943f98cba0fe21acc361093211fc85283590b9a5584940928f03c21082221c395242d0b162ad82c488631b2401688af25c220242a188b918cd027e2188473013d10c624c93188257294c6838a20813f0aac07480eb056a267c13485910c5a17a415880af19621ed46da83d9013e1daca45901b093223b4759915117b605a41ee94f50de226744c48997134a5694095409f856a51944cf826907b203a42c8862d0bd20ac405787b511da550404f843129b1027e2c882b50f6a02bca3282b1013e1dac9ef89df274e340204fc5910c5a17a405794650f6a1dac6f593df274e027a218c73d0a3a0b7c7254413aaea19e494c440d855a197415a83570eee19f41fcc6db04d50fd6210857b13290fce01b9291291d029615a80a5015509de2ea8276814b0fe4052847507ea10341f984310826536c59d4431aae22cea209c2b528c61ddc1aa8154881b0ad43bb80a508ea11b41fa84032ae645ca1fcc0a502ea11d41fa9172814b11b420d82b5006602941e680a9056a02ac93c81c30a6212ac156827a814b11d420d83f905e20ad45ae80a5065a0acc8c295f287f30ad440d940087eb19743cd840d07ea103420e846d0ffe0fe2206c2b50eed102e205841508263b02205d11d08323a921fac3f507f30d5c6a243f58ed21abc41643ed8cba056a1e8c40513410f061449559087d0ede7638f59089a3d5217fc2ff0926117c007801702a236d427385390f750df643b8fea811f24a4047892686e305843f3436b80462f821b4c30107361762190c02d115e202c32d8803110e332cabe850123390c7e1138da2863318845b1877a86071d4c919874a859b1194a3942cba1aa4324744876d1f290b0e009916485770e9c13cc6a304f10a7e80d8b3a852752cc4d042878c960a2213cc69f04f20b6417295032036492c8b9427984f20a1cadb829328c649da149c28704f20b946e592eb07720b2a143c67b04f2186c3ca872322920b6414482e3050e0c7c1e642878f2a0ab41668777050b0c641354279850a1cbc13c4285850a0b940ed42858cf60a1497686ef1b2e0adc14d827f0aaa406c16c826b0b7a1212142d2eb0cf60b946e58287010a33cc142801305360b4416c832a850f5644975867b05b239b4464924884f309848ea82790d3e406c39182d9051239b415b8293050e086c8b942938cf60b8c16c827904c2518c149924905a209fc4238f0e8527398c18f8321018e1efc14e80cf08764282143c2d91cda0adc171827905ca406c44e933d0f9a4cd45bb92312cfe3c3a13cc67b0ec6186c91682b705b22612133cb3b07f20fd46da42618e721cec34f901b283245ca12dd1650026505207bc29f27e9001600280f683d3001499c41e7800a46220f1c0051a39077e00287de83ab001437541ad800a4dca0d4c00525e9061600281e882f300143e34145800a22da092d319060652da08ed5030e7a30ca081c69b0d462d7a07ac3a7060902b63c986fc814f0d5c5b540a583961b7a050c2a92999023e265890880a7))) (q (ReplayFast.packedGroup 6 0x17a62b2949e8bc350349f042679bee099a27ecb4509f90d0e2ca93d4820b04147a14253873622a4163930504a6453438083428ba709a4b3840cd807e03322e8c3cb056d173e53e85bf8bf62a021bbc22d0f4a0ddc0ba822d0f4a0ddc2df45c38746485a2dfc2b1242e58fc1d0896502423c9a2dbc44907251636104809d0a01075e10f818d0b1a02a40eb459986de0bac5ba431fa44246fc18f429798fe212c952416d91c24c5c14b416b893205b40b58e3a8b2304b4912457d93a615f2054c25d0151162e3648a9a81530d3c096835722e603a40e681c3006614ec6d88763056e0214054457d9c3e276475e40b1816207947b582a68af358ac2b645738af658a22b6d221096d159e2a98ab30bcd1586ab082c88a8f0d84ab04267856a099a2a0c6ad0b15149e3af8546854b0a6c152410d821a1502042c01101090e7e1cf85268abb098415d40fb8cba03ea2adc2b501f50dae018836a811b07dc0464557aa6e1f920a6c14d0511153e34c88068a8f1dac2b945458ade211a27bc79309ed02360f5808c8a8312aca6a94f68a7f123c494453d9e860414a7645318eaa4a7a297c783246913f627e8a068a5b027c23f4529874638aa293d32f056a0aecad6452582c203c2042c019010a34da291d04b22123a9468d8ac1144d142e22f8db509ce040429c8537009a1b1a280c5fb0fe913ee30987d30fb647ac46b8183047e09ac2d2863c89db25bc53484cd153113ae3ce85c3072213ea1e0c4610781124633384a5092113a60b5816d0409138e009800f06aa0d040aa44e1aae6375a26ec28924521ea437144d98cae11fc100848089af042c63544d38556285a053cacd014d0a763c5878714a9044e7598419022506de9308085036e070c8c9801b24ae0a741b944d1880a533a254c4a918b1133e90b87a310410b160b084190589130620c85408977106462744b58d964722254c85f0f8a34aa148c739052250a21e8c1db1c6a27320dcc49903710cd619a83d1021e065439f87390cae121490b86e504dd123e04e89cc87a3065412f848e866b1c9c19a86010bfe195219ac1950e7e1ce419a82c9111a0f44b46857904ae4c3c11d93a1056e052c69b43d1832a1cfc39c8335059227aa19ac7330e4e1ce4aa088e6832b1ccc39c83352732550439f8499032a1c9c642810f11ce3a8424c94ac866b2ae40cac2b50145043e0ca810f14b9065632b80a282e324448c089e8821f1ccc3938405021e05c42b6833482e3043c2028171255e14e406090c707d617f46dd8177270d05c632b8405090a12641e8810f8952101439f84f50c9e05c424284b5093232142fe86af032a23bc08744b5813e37320b8c4b5255e406c0b880ab02423c1c20a8e14896b1cfc90b901b095215b40b880ab02123c144db864d16c6339496e81f706f512a639c86e482e31ce4393873f056a07ec0b892af0f2617f435788e7093211cc2608987190a17cc4c18abd13321f245834493a95a3a82247ca970cae028c23f84852c3e590c15b448d814a1082245c65702164aba243c5652185039623580e4890710149bf898688cb2bd43368ed48007000c7e443d78062389a017c02f005a35ba1ddd1d92b6610eca5a89b504090e962a7865886cf1f741b343358776514a195d14f144501ae016943100d50ca6027840f131a10ba190cdf704d50c6675b8e391d8a0c8475e427b8c0e12042f1874a84cf1824133841d138a042c304826701d2107406086070bc60faca0484990146080459d849905623b541378d030e5a392206fced5128a119406f95fd129d099e08584210b9a126410091728217110408582299bee2bb2085d4090c12529c781841f0402042c11490150e0a07bc9204229883e271428480c10402126415593e924fe2cea085c41f0c12271428481fb2812106ca5380c1277a0e743b9873b0e6a52f433f95b527361af408584b283230eec2cc842081470c646fb8319181a14ac05182010a2e37ac06086070bc60fac2f081fb28121824b2784992ac208a4a9b81910476099a0c8d4b10321099e24c86d11a062cea114c319014614acb2786090452030430385e32812099c1328b4884cf55842f0820101820fac332846f084209ec0ff82670952498a133c23b0a2e030424c8267032109ee13582ab04f508a69de84411691028e18c846f181a126427a82010be60ca4060852b2c9e17843049409045249cc552956101460aac24c8983154623bc5918b47146a2cfa194cdf70633080424086092c9e0ca406085e10c0e0c6435783eb0bc655845ae832b202a033c1d2432b8c0e178c1f585e116ba405441781f722f9080623b832b0182195c63c9685263a59241f583e9281207ec30387970c420cd439d873f169e497c29d82b703d607bc8ff8635128e4cd437286bd07ae106c10043d78dca101413781212d110cd6b4284770cae4c7463c85f3066a0f5c3cb853b03d648dc90b9686840320dc10043d788ee0cac194964f0dc90cd623b8aec865719442b6832b08ee33945b18335169e14ec0f7837b856e097c3a6433588ee19442e68328865719443cb860884f749e4254827a865325f43044325974a4b7405e42d1a8ce463469b4151896a12c40a8905c857b02d406e91e926cd00269c4880b00121d72078c0f1057a3e241688f9306563e5432b852b1c5a11047a683290abe0104192955e8657) (q (ReplayFast.packedGroup 6 0x2cec09480fb81f61aca094c2650382107c06f82691fd63fdc2278ff280ab11dc235816505ca01540e6967702a9015680d8c7b125a10e46884053840609940e0841f01be027c01f865d009615bc12f802704d2014c0948ab102a2406c235822102ca04c4a7f892d0b561fb400a8777087a3442029c1c1013e00fc32e80270b4a04ac06982ab08ee11bc4af896300a6273453e805522cd04ae07b81c10256080c132841f01be009c0a893ff05fd04ae13281c1083e037c20280f7013e009c01f865d0096250c095828285ff0dbc3cb846b0876480c6884283840600fc17282650382107c07b809f004e1974025825f04d201cc7f58fd11fda3fa40128605070e3fc4ab2937682573fec7fe90071c8a00942b1812b07a9080e13482651776009c4b241c1838200fc32e80df0ade514c2c98c3d01ee012c0138649137e0dbc94c41c1807e009c4d040f781ee054601f8149804e45ca07bc2f7013e009c01f865d009615bc12f826901ee40740e08149083e11dc055815104de11920e0c56f007e197407b804b02cb406c35941518e7a1aca0a4c03f0cba1b8432440f781be00fc2b782df013e197412f826902922ac407b86e10e7a1cc4392869b017a59dc3b78567245a17c207bc56f007e097c04f802704d216ac13780f68293197401f856f08ee514c37090e2813f0aa40a881490f4a027a0a4c1490cba054401f804b0ade1aca0aad4630eee05546ac415184d2009c01f83a3242e45ca0a4c03f004e2cea095d1f309c903362fd85031159027e32e803f0ade1a945da846b0bd501561958613093656fa01fc65d14fa00fc02a83670b9a151202ac78904d216ec36c86d52bbe137201fc5bb0406033404f838500aa00fc15582b10b4a2734103812b08e60522066c0270b9a16ec01f80cd0562037c36a86d9280a179c04f81c129225004172918713be340204fc02704d21b6409285cd2abe1b6436a85bb280a179c0b282690562097c13280df004e15bc074847301c6027c32081511a5e124a0b2c0df04d203a40b242038b9a1b5436c8269013e137202ac02704d21b6402a41c18562173413485e1013e277ca9c8390819b1b542b7809f076901562998124807f009c2e6803f00aa0ac42d282ab14fa257c34f89b30432140c869861312b1015601f85330b9a121201fc02706f625a42dd86d504d215bc01f80cd01d258fcb1e82b729c6188402a81c0819b00fc0668148838307ac10141498b9a1b5436c927108fe14b439e82b12b1503362dd80df0db233a406688ed08c20a0a066c73d04d214742ff8627072100fe2e680df0daa1b64013949b26ae088416f82f70382074401f93a70eea05241ee8998807f09942e693a7007e09a436a825f064e16ec01380cd0f520bfc23387ad28b20812066d3a70daa1b64134856f0826535c066820528d60f04313846886f70dec13492170b76173401394050f120e942a2c2b70ea611fa1d2c5cd08e6038c04f8151295a25821bdc02712d103de078807300b705844b2402784ca09a40ba805b04d2009c32e80f728e251d207bc05b004e03dc1d286f5072103de013865d00b612642a2925f0909009e13491bf2442016c24c865d04be2ed41bd80f7004d0dee13485bc81ef1dac2dd82e505ee0dfc55880f70e9a5012013c2690cba2ed42dd91bf0932009c3d4837b04d205d42dec2f7099d016e20f805a8a37008ca528b6c80b718b402d85cd04d2479c17b92f10979016e28d869b0c5a04bc0938269237e126405e825f1562031c8ae805b0035146e31682f704d215bc31685cd05ca4884096851b09ea1a949d4867709de13f228dc62d0b9a18f4134825f24de037c20281570c7e09a431685cd025a15bc09786a5275219d428f82271b52147413492210b7a197424c856f0b4a146c21a8a7d139a22f41d580e5122e0cc430780b7091e306446c8a588c7f3a5482090fd02be400a31ec269244204b42b786a5174a277a316c26902e9188634b922d0769187e3d092428c37085410c892685cf00dc173407f9cae3a7403f8e6a8c2b2b6c40587c302be501c823460d8c22478c954402f805e3d422d5cb2b0d690ee697583b88a53184c3c3863c80e7037c1328e431d1233a473e844f088a3a1474080730a031014a5144878a16261a039cce91cfa121c744807308a63852039c65d0ade3364043960b00e614dc1c885aa890f193c360445b8ad6121a1b3c3670c1a1e7c1ae812486cf14a4540892114fa1e0428085290c1a16fc1b3846b265229ac53c845b11ae4d321b3c96514ba0aa450e80b506ce4dd2280ca7d0c1a25944e68e2b072a14a45408207147e0484280460dab5e273430683511501183653e82a9143a4cac490460b9b3a48b20a8c79d0d5e0544452828884c30984304460797aa20ac45d84bb8d9212ea2efc6f50de63612148c29126050fb63c98acd1ef10a4634f83ec812304b4ab94027804e1b6434540898112024423441a1a4421b5a06fc65d0342099c2e680df2852098613080aa81bf068432e80df0e761734a1440df8342197413485bd052240dc2e6841d0402099ca14831304c2178c2ef8c010402099c2b785a528520c4c2f185df04f61204b3e8b3b03de313492080de8c0b103c61f8630801315940b0800915b5180e4bb8a4c866328b41988a728c03232c13993711f5917fe37d86ff1361079e0be86ed03cd) (ReplayFast.packedGroup 6 0x43949479101153e01a2133c44f21f508ae11590e484c305840d241fd8cae08a413380ab04c207f4af582c884573c74115845121f508ae78e822904560bf432b87390aea4e3c123c44721e508ae17081070456073451b93848457401478e80ff277a4394a518447080a43cc285945081ff3c7480290ff2526200c3d5800101fe419c115823988a64392115cd4923163a5c8768459009228341f384a508aa43e40a090fa81ff4a4c40587c3100600a422990e51a923a5c876804909ca36b485a845521f6050487c82d701fe42020dbc033036d087687f8657003a08741309100843b08a432b801d0d12158435c4147844a051a10cd261015209aa10bc0a902d705aca004213813a4c02108d25905c20942101c23d05c258520fad25905b60942084c1f502120ab450c41f5856a2472084c65708e212e415a8a4914b6299c3c58a4908f607d40849301199e1f4c1c2959f10fa0dbc96041f5841208544f241dda112515420b8dc683830ab49e94039807249e2085c657021506060c08fe3004e03840c08fe3206e3f641148fd71c8212a412f8fce830306040e08edd0d72007432b82291fae1824085826101561c1c7ec80e102a21b2c9428f4a8383195c11481c102163f642288fe12c9e14ac17e41c18302007432b905e8303106472041298ad217a2074c3610252173407441298ae61b92074c0e90dca52440ba40e98ae207740ba40e3880a142c50a40af804a0f5200ec0e3003a354c1ab8f7d093202bc10b40e381c617346a940e381d2097407140e98642098c071cd53138a007615880af003a03a497380e3093222d452982ab038103a600e80e301d204a424c80af116a06040fa8505247e184c1558a2483eb007424c80af116a038c074812903024cfc91f86130556275a0c0c9cd0a0e0e342984129893202bc45a89ed247e184c26940e9856a29f2071c2b514fa17ec378801d139a038c24c8a59099614149a4925b11de0d5c1c289df273a060412b88a881c702bc15a9340803b37dc00e849901c6156c985401d803a1264071855b056a173a00ec01d09ea03a40948213056a29f4738898281d30aac05782b10252294c158849901c6156c0578211038203a4adf825322bd070605782b514fa0db451040e9950e2a5200ec12901d2038c00e81690af904a607482b10932038c2ad821d015e126415a8a7d12be25a4155821912b2184c1b6923f070a4444ad240eb8bf64e72071c2b101d2007405795f309ea027a062c5bb0dc901be9f29030803b354c00e8ce91bee1b92015c12922e5007600e80af09321a7c8b9401da51e031420d826719d202bc24c801d0a3e01bc17a80e30de200ac9a2902b225a450466f8ebc81c702bc15a86cf14fa16fc7e2406f815e007428f80e905624a3c062841b04ce33a40378401196e1784378406f8af6031420d80af06ae1acc123401d8af600749d480af018a106c24c8b3b125a211200ec0eb01c603a49478689018a106c237840519d2126415a86bf22ca11040078013003a0704a0a8ad100de49fc0c68c332a0613d4293838505d614241558285096e1df42c18a7d150217ec38e88f3119a18e431d92e10c222eec4b141c1818a15ec20d85d7015e1264a5b40c59bee33a405784992abe03120cad65b0962466425986b703ea12da0b2c32b11ee0a7a069c78f053a295a057c0af093204d2057cdf7015e4c2c0ca9626815f2aec0578df708ee0ac406980df92b61ac4013935881a7126475040af8f3a07046fb82ab01d208ac23982b501a6059457a9151129204ac08084e708b615040578d1711ce1a7406f41659bee33a40b286e48383080c0e084771bee0ac424c826512b63a820e0c477056211cc0e0420388ee31ac15882ab1bee03a42398499047225e48a8842314322924533820312c108e623b8df708e6588c6268aac8407084454e884f11064d9c52d41c18456126415a8b070382260a0f9c0011e8d07064cc8af915ba084484a88d3109e2c2c4418d8d2581059623b955e82ab072c054921682a304b40a7414985620d9a098c5d5071d04a603794b6813302642d482c081f7113481140f7a9ee12ac25040df9de240ec2299038813f2bd40f98ed480ff03a413040738abe08e42a1869080ab0c1418083952735014e32f87a680970d7457785cd0cba27aa01fc5ef0e99009e1348027007e097c04f8055203a09bc029826900e6338402a84a300a6070420f80df080a00fc32e804b04be09a4039845b207242ec01184a70469015607b8027013e00fc57480550cba29f403f893881ef0704013803f167611ac04f8ae900aa19742d280f714fa24348e589a681ef015402981c1083e037c202809f007e1974025825f004603ec67080f681f7008c0af87130ad62ac4147852281ef1854825407f80a6070420f8405007e1974025825f0b4a03dc0b181692396528c03f82e51c6103de02981c1083e037c202803f0cba012c12f82690b4a01cc22d928b00c208d4a518803207257bc85d4055807e070423b814880a70154029820304ca070420f80df004e09a4a008a4302d204aa02ac20304ca070420f80df01ee009c01f865d009615bc12f826900aa2cec09482650382107c06f826901f604ae7f58ff708a63b7a07dc56f007e1974025802701f504a62b78269004e00fc32e825f009603dc0e080df083e080c1328055039a))))) (q (q (q (ReplayFast.packedGroup 6 0x74b4543e5803a3c8a1eec01d13910f0600e95d28773007438243b5803a1c321d2c01d0c690e7e00e8c92872300744834115803a04521c7c01d2cdd0e1e00e855685930074164437b803a3b8a1b6c01d0eed0d9e00e891686bb00744c94329803a24e2193c01d23010c8e00e95288643007491842b7803a0ada17fc01d12410bbe00e892a8597007449342bb803a242215ac01d12310ac600e89148557007448e429d803a24d2146c01d12790a1600e892e85070074492425b803a248a11cc01d122507f600e847e83a7007424040ef84720c6a055cb3b137e0074077846b127202ac0e4cae914fa0d4c58d89a6815702ac59d89bf0402007449c89ab242e0ddc3d2963f0256170424794a31e0d02ae4df8b3b003a24e410085330af6452420d83e1251e096c00882cb12ca03c4793816108aa113404e8e851d0215dc4ff40a3a93a1154ae74099a95a297201ac0991d1a00b42458e98805b00b470b803508aa3a5201ac03501323a34055862f03a600740e494cf2abe11fc0d28e9b051a028c50641c981323a340e491650022106c74781fd08d610140168e171c8a00a42f981d300d2472435f86d31cf60a1421e843b0b3224b20fece4501323a34055862f005a385c0e98069003a12142408405083611647478587252611344018e910f5605041f284a51d25072604c8e8d08363a3c722802d1c2e074c1418068815700b401a8e4501323a340e980691c2e11347488d4902823a3c5068e930bea3a6c9478d23034900d601a8099815602641318e44815702ac2f0811f82ea2592055c0991c8a0b8404c8e4504ae026472282f903a601a41e994791cd1028e0168e1708be0a1204cc1d307a651e4a51402d823e07240518e99005a074c034801d0156121480d809914f9047e0e981c9005a01a400e80710eee297408f8a0d0b06169c1ff8a9908e20acc54993c114ad047e31781d3023e07240348e450abe297411988050f5e16b40fe936f287d07f60e994788393074c034811f1c8a157c20281c90c5e029474785870b5e230c40688ca8393101400e80ab28c6028c74c811f039207340d2828d1d3607f42e7428d9c8a074c218806883fb14440e681a50336028c0e98069023e39142af801d27620aec5688e8d291223a20e4ce9503923a34051844f1d3107260518e99003a0a342248e908147074c32b86b90c12028c0fe411f823e06fc7488445006b1104746402d806a098c01681a5003a00d4054921d1d2208a474c84451d1a03a4a00402d83a60a740e98069006a1afc722802d292a072214ec405259251e20e4c25d1ca900d60e980350dc9047e08f8e98806b103400e81c91c8a00d403f8e992a563a441f984451d1907260e981c9141a1014117840d003a12141408c14839339ec0e981c9251e528c74641d3853a107c20e826503a6391214ec29d19d23a3214ec2ab1c2e0f4c32e82651c8a00740e9844705390aae1328e450cba1ae474c83d3003a074c222829d88fe117c74841d39d1a074ca514285889a3a42141c0290aca08d440287af01ce3a6a0e4c069045e0cb40e493c71d1907269d8830482a30c744ab88ec81df2cec23a89be80e355440a880710cae1e540e881c90cba10348ea901b091a4ec4077919f156e578a0a8c35502a10726038840d20360734270901b13410546038840d203607340a881751341054603883f9056a518c32b839f0f2a0ab40e8840d039a0724236885702a2454c92e94850bb2185c0ff4151a03645ca038c65729861d243ca959109b60ad432e840d0156406c0a8825d050615ec03885a285070ad4055865d283212344d04151856a195ca6180ab077256dc20686f723a21d240a88f110156406c947857b26de372c8ef92650979099e32e8a14848f00047604239804e0a020a8c32d029e0544929421d803a12120d5c02704d503fe428830481070c1c9e940818102122c80340818102557c04094cf19d203fa040ce45083e01a42ac80811dc2007c20d8ffd12023fa410e88c10356020c80041ab84ba01a47228fd32cd60ca4804928f0349020e0408ee10356020a10ec083083e106c7fe80811dc201a472288692b0640040d5c141089a3ffa041c0811dc211548014081883e01a42ac801d08363ff4040900308920a347ff4081a76259640348e450102069401084788103467c9d89659201200740348e45039a54a4a008083010213a47f4908b0646128c922900081ff40240348e45034a0c14260825d1fa501a610e8069216a08a487f82390356087404a8069216a08a413180fe835701a485a822921fe00040d581a51d2e08746a490ed0282046c87c41ab834a087404a81aa843b007478e821d051a3c7400e8069216a087411581a521ca098c8028e9728f20584177825d208508ae054921c843b01a485a8229000243fa034c22b21ca01a42298f1d0002021c854900519c23a5a034c22b21ca01a419690ff0cae087478e8247088e43cc2f1863315420c12123c069034a06ae0d58cdc845708ac635822b00d20cb4aaf8304845708ac08590fe84573a5c20d90ed0092101403481a528fe1104802406980d208ac87f801d0d0e3c7411c844100d108ae034865709ae439400e86871e3a2a84123406980d203fc9de822a80d3007403486570d724a9c0fe860880d30cb474b9005004643fc2b28235101222e42e590fb04ce) (q (ReplayFast.packedGroup 6 0x45632e86570209008608a8161004200045134115820a19c420180a9000503460b893dd0229022e04580d082ef117c6699199083a49ec0d181868227195c00d82e30bca0adc100829b1fba09aa087d3d90c61039e0878e7d01ce122c74440e7821e39f407384411c85039e0898e85021e39f40738e15006e34242248e808227043c73e80e71c2a00dc0898e8722ca3a2c364963d006a1c4454d85432592101465f40e782263a1c0878e7d02ee4594073417782ee1154742417782263a1c0d0810f1cfa4a4c40287af0aca06c437481771d0506c60878e7d0af6557c39e841b2c5239fc0a986bf0d6602aa0d0c10f1cfa00ec07880950aca00d40d38489089a3a040a0842b1d05044e0878ce91cf9039e089810f1cfa352473f9293100a1ebc2b280e71d1505de0a08112821f05dc74481a1021e19aa0d0c1771d1219ac1e9809f02ee3a240de801a82ef0f4c0d081b104ca05da0d8c2570343390c73e94a3089e10142228e85090e3a020bbce7d04d605dc0df84451d0105de70a84531cf9044e2268e8080a30144ad1410d86aa0222084c20d03e5022609794cf18ee089c23d91bf02ee488418f8da90112378c30f925f24860f045a7875f0ec65204a37810909de13f474290bf082a29f458589f11c9a0aaa084c5c9021a0322044c227025e36a423d841f299e31dc18d81a1011211c415983fd0226099c0844113864e2972044c227025e36a418d81a109ea0c7c9108177299e31dc08b847b0a6e07f4044811306a236341668a152b822c2456e89f105562c0c214820b013a05fc0d842cd859a1cdc22f8dbb0e1217f437c8683057e0b26a409150822707f40448227025e36a423d841f2442533c63b851d086a0b246b686d71b7a09ac11782bf02262972164c435063e03243a5831904d60ddc15b4089844e04bc6d4831b034211ec20f8c77187a4dfca1c80890a3a032421a876b259d022623d841f18ee4dfc113812f1b520d44044862b056d022604482c8834346fc63b82270f3a0684372954126b21aac32e81fd08d210dc408431b844e04bc6d4847b083e533c63b831b0f3a068434f851d06a607f41e783cc86a7189c064431b98ee4e320d0c1a10b2a1674373417b8b761ab4373416d816a05f40bd816c823b11ac23a835880e301c4925812d02390a464af83530575005e34f815b06ae1974053840505220c6c1ce869f0f263dfc37193992a82239c355842d03fa099432e95b5002e0fba216c40505e6107c1f781fc883f003c00a9537044e36a21f7c4052a2a0c0c15b43ed8d3e056a18dc4050cba0872056c69f0159036653e92a1109e1f6c09080d8818b1a7c3c987410b7213da053c69f018a08a405340c58d3e1e4c1f685df0cae006c13d8745063608ec1ac8227138a550406292db102206842f189c287d70ee42334149856605221ebc08129510f3e156867c8793499c157434b9c523982100c0270401084e104821281a718bc06942538696094a1ddc27b1bd10e6e114859886d7590c00d418183023f92087c229021d0da61b48304866b008c94643298bc60eea193c48314290c561c2831483270e140c941f9881e07e2149c29316750a1e32f8286841b106475941d1841a08241654171864e24440e8817086430524526423b84520cd2100c6570402097c11d82b70c4608041148f7f2a8213ac2f2874d03de46fca71833527710b8e11d801a85931d4c20f427b8402006a11dc2292c8507ee931924503fd006e32b86090036195c114821d152e0304ab082c90e6a0e8c32b821d281235cc1f581fb03a60adc13d80cf266a0fbc3dc410ba3fa3ef203fd0db0da61b348a1401b8cae087432b8027045218244e286570c121cec03f8d910aea33940138229021608ec8b9929d025e049c1358093076a006a11dc17522e5042e32b857519ca042c30493a100fe364401382290476095c17184212ce6074c1f7854e83cb23fc0f28e72863318aca1042af81023fea11cc0e9084108969e3800083af08941ad91e483a3085411c41c7ab22168a07bc0f7037b406c33840f786aa1a7c07b8b3a805f0f5c1b5802e81ef03dc091c123082e19c2091d32f0ce103de13480710ce2406c07b93b103a60c841f7842081ef03dc11480b12b2219c4054934f203601c4091846907de0872091c67100e202c49198391079e075c15740f780e219c480d81d2816319c41d380f708de116412e8269079219c40e88095037a10841f185cf0162074c1c880cf07de43bc27181c6816329f41c2832d08d64d4c3be8763073602c41428123053902c68f08b25159e2b9437688df250620fc05841c983920ca20dec46f08b209741e4867103a200dc1f890ef010a0e443b1935303a503de237845904d21fdc1e482630ce206f40e880a9045208740fe901b08f60e4406792e92c22071c239845f09e203dc17585cf1a7a1c5c205842d063111ce338846f08b207f412e839b29c111be1aa867103a236c42069172811f00044e78ec0803b0074047422b803a08aa0dbc01d036d119e00e86288433007410c4465803a186a068c01d01a10a4600e829088b700742e84459803a4e5a228c01d09b110c600e853e82e300740b842d1803a0b4213dc01d04f5107e00e8ab0882f00742ae400b803a002a209c01d1179100600e893087ff00744e843f3803a2322090c01d0241019600e806487cf) (ReplayFast.packedGroup 6 0x8415687cb003e197432b88ab109a14d494d91c70da60cb40a7826b0b66569c11f88c302d220344658e510e2a16da035c791002e297423a846500420ab4159865d013601ac03b832d07f208fc03e844d089614d445391eb01160cac8e9829e81170cb41fc862f002e297401087cb003e195c35f85c70b6649e446088c30f86203411b84e5203101f619683f9047e008415682b302ca06c41978885049256a203bc79108ca0f1c4778981109e112c441807707da45ca03bca2526ce29d2035c09b0f2201844e6862f002e297423a846500420ab43e5801f0cae4d543ec88ab109a14bc29a91c7089611540a7839317ca3942030c01714ba11d42328021055a01ac03b8061005a1f6404e831680c3066c5388a2107fe25a430c821300c21f4c8f5887d23a64b1c9b392bf0276176c03e816d03d101de0cd801714ba11d42328021055a4d543ec884d18fe00b4156802126aa1f4c8f5862f002e297433884750f96007c32e865714e228841ff82bd23a645ec7118427118e1fea016c8ab005901ae16582bb24b64af4265838505de029c146402d8f224c4200bc01705fd00ae266828c802f00ac01082ad056600b450d80b700d60cb41aa8959099a018c511907b002e2892035c01f00d61064073406b880a00841fc9509055a00b4015865d00d601dc4ac84c3065e287c50982812b5501de202802107f2542432e964d142901ae156802d003e1b4c511402d8056085401082ad0566007c1c7802d00d64d543eb87d30fb220d48f5884d00ee0cb41fc823f10a60a543a7875904da0f1404586d314e5022e1c280210566005c2068a75147a31fc4e690871fea094c4b182b9027228b203bd07b0e3e29d400b8a7280d7106400f402d803e106430c8021071e00ac10a82ad0566195c9aa82bd10a61f4c3ec823f23d621341fc92c7065a09b483d92f90e3e0efc1c2802d00d65684212840d062a2a3a035c01706de1772016c405030d00ae1598285055a285c0108a4b080a195c6da802b06f611ec13c895f00c60af4226844b25724f22015c405004236d41598285055a285c525801f0cae00ac23d822104f2257c98080630fa60af443e842327924afc0c6850f0812364c74f402b856600ac52c8405004236d414282ad142e292c00f865d0cae19c420989cd260221fc3e987d514a247ac43e87ef23a64b1c95f81b5047e09b41f1841114720fe418a900b005a1c0c0cb950a805710140108db505660a141568a171496406c209848f26021f4c8f5887d23a64d9c11f93c907360fe2010c02b004211b452e865d0cae01ac08a817508be04b4338810880d70d54015c46d02e10086236955f299e4f6c236865d08e2259ca9d89a0803f007c0bb808f014a008200fc65d0cae007c0828f290cba05dc20294a30f963baa00fc01f02ee11b4047865d0cae00ac8c5800100d500ae015845502ee11d4047832d056657ca015c01f02ee023c32e865720f200ac035d15b03e6098c23a841b225e01ac7e48075a51e04b48b98d99296d01ae02486570cba40b40bb840502c201aa015c01f02ee1014047865d0cae11d403a94ed1a92098c2c8912f205a097432f864b20b201dc619802a80ef4a3c09491a910061eac31891bd227e128c3f14075803e0bfc03a809b0cba195c0bb846d020213d42118405011e3b0406b80d504ba098c156828720b201dc1e98d490282115c897913f10f6043c07e85b503be181203bcec10336447421088b10116078490887cf2c41007e0d08177080a023c32e86570002456c89c81f31e86098c20d8077091e007c816912f0b3e03b402488fd2cc607e409484a3282a44fa0d0c2ad02ee11b48c589cd084611d4202865d0cae18bc0d083bd03463d0c29e8e21020a3bf427381011e52175401294a310b23bac383838d283a01a20d1c9cd03a202741ff82b1053a1e44282932326cd06860bb846d2316273423a81a105660dea0d0c65d0cae3d0c71081051dfa3ca42ea80250cba195c7a1817708da023c317826305663bac1428a4b14a64b4c3f5418786aa4b8a0bbc08f06aa05c609a8a5c811f023c52e83f90cba195c0b88ec10816103c89780592a1207041e78471299e05d41494171811e0fe432e800100ce04540b8808f07b105c632e8001011e05c41ed865d0002023c1fc8067022905c62a5808f07f2019c32e8011087a0ab4238865f022a003c2bd85972b2d023e0bb84750cba195c0c381050342023c0b841a182ee197432b8187020a023c2368405034211d40d187cb0cba00048c582b307f208fc15681bd251e191a0dec44d036211545dd834b2526200c40b8c65272623dc1b18a71149606f40a788ee837b292c1c98a3d278106c64b188f712b1068e32e865721ba3b04897804902d21f2c816935f228a4a3c0358fc88343106c0bb408f88da0fe40d08671011e024493c41a182ee197432b810508da08fc9ee848f02ea4a3c645843116ae113415682b111ee0a720bbc177030f029404741778cae19740f994ed079a19742108177038105c624783ff0576132c25f828d0b8e096a08ac4210173285452e408f8cba195c05c8a5d011e100c50a40b98f96197432b84050842100c00080b9225e4374760804926be0fd48a24021812a197421086570f96100c123865d0842101432b802108061ef440280b9004608c2010c65d0cae0454201825d0041))) (q (ReplayFast.packedGroup 6 0x4e2c8de905882070004816406b810200d4034851b00d5033e00c80ab0a1a13d4a658173073a035c1ab8341019e18ac06240cf8156532c0b9801902060d541a0835701ae0e74286853909ea1c240a88139019e031209cc0510272359c1458205111e12bc23480c482a3006428684f50a9605441ec417381560d0405582290f2e1d0c379890b014e0064081850d09ea2b141ed815188d60312081c0ab069e406c00c850d0156040c0b98229121608a433894ab02a234020b9c965016208a44bd8151827e0142081c355015705d42e180ab2036054408181ff058e52ac2f0896482a3170c08180a7027b520402dc0f100b6039a081c019203658f409081019e4e2592055c5c3003202ac6748100815705d409e869f0b8602ac137813d0032040c39185c302a2009c12880e482a30b1c80d80190e7200fc39e86712956340209ec5c30032143480d8d79027a55ac34f826e827b00fc39c813c8207006401f869f0e72170c29c901b01aa040c18e822302e626fc35d9481027b19c48a8410188821a6c351803f0e7209ac047c08f01ad03963cb81912ce903160c68a2f14d629fc51f86a714f1030600c803f014a2adc072409f8836557a00cc7972486006406080a7137e030406a8019013e1d2435187970e8e477c34d92eb06de0fdc94c40c18182006404f87490f2e4bacac8901b08d619c40a840c18032027c3a486a30f2e1d1c8ef869b299233a4aaf841b03c2071a04fc019014e497c13d93868043406c4e68a4d12ca297417f806301b1006600c82290402271406083e90f2e14ec0e0827b152e2d3c0d083d9203619c4228872912a6027a00cc02104ba0084196879720360e6c1d182eb24d61d04379835506ae00642358671018a106c94c81b0818b53a43a0401980420d541ab81970f2e0bac935871b0e821bcc37a839d07361e5c29d81ed03de0a9c1458019093e0622010c7972486008406281010042406c1d1839d0ce202b4137813d24d61c6c476923302ed04f616f96768203008480d8671013e0316674813c80431e5c80d81e3020211ac92180c5074619c413781e924d62dd43ba802083d3039c1d1846b05ee03c40c681610522258a080c1e302021e5c3a086f303d60e8c12f81e103d107ae63583db299e004cada4101aabe07ac0f1869f020207e43cb87250b3608fc1c282550552497c18983c30c4a0a6c86380670be107e63cb87250b36078c0f5825505521a7c3cb924304dd07ae12683a301ad07a63cb916304ae16020f1c24b169e035a0f0c24f01ad077eafb8a7683a7184c993412b87a604ac1be844f095a3fca0e8c4330115072607886cd008107169e9816c811f48b430b829b011d060e0c188e12649070600d873f24bd06fe64c81b30572520a00ac36100ed003e00780151b5106f614780d68373404c84787b7222d005e00b83ea836b005c19040d9802e03620d8c0170391068e00b85ce8343005c22d4197802e11620c6c01714f9061e00b81b882f7005c2004177802e0fca0b8c01707cd05b600b83dc82cb005c1dc4143802e0ed209dc017074904e600b839e8237005c1c84111802e30f2087c0170f19040600b86e081fb005c3bf40f9802e0b0206bc017056d035600b81fc816f005c10e4051802e31841c894b5073d00fe39e803f2992005c0528051007e143409f8c61054e0ada01fc017016e00fc0e9845f004e014439e80d5056e5384a23917e81ab0d3c00b873d248207b43978985253a074c22f869f0a2e137c30e40b7802e074c10e802708822b4a01fc0170e7a07ac0e98a0900a2118c01f8017266e0ada028c0170e5e1c8c2cd8313016e105c80d81d3086e095c028825d141d014607c81c500a102de39787230b360c4c06a80b7002e14e4286873d0e72029418e8aa704be1cbc391859b062607f421d8329002207848b28420816f1cbc391859b0626035434f80b681ab005cae881d2816f11ac05b40a5802e11840528f24816f005cacb81fd270e04449c640a58a1a074a051c0470afd026e05a820f03c502462fd848f05dd023e8ef95688117005c0e9407da9260ea203bc08902e9008601080a321b101d60168e5080e3406408d902680d740fc66f8fd280c30bbc15a8389050900b661c8e0e804313d4051949d0896434200fc4db2ad9005e1598a4d002e297423a8021055a1f2c325865f0cba007c030806b065a0fe411f8075005a086c096924b22a649740a1836900e2438a016c465139a01dc158829d23a6208c0164077939a119401687d9091e0c5a03ac547069a05ec2b9967880d7471c477884f0fb601ac8e3884f110623bc158829d00fa0dd2035c4f5062e02542c8848e80c3007c00b8a5d08ea008453882cb00c201d442787db04262734ad780910979018600b8a5d08ea0ab451082cb004229c4159832d07f208fc8e988250fb6084c4e695af22a6583a00fc01714ba11d42328021055a0acc03089cd00d629c41658a2112d2007c4268075029e56fc8af8a9504a64a0c520407588ca0f1c54e83bf0f0a2a4c1c280a71529007e317801714ba11d43e5801f0cae1f64440930122364d9c95f844d088e090c809816100ea3d62035c061139a008415680771046220403582b1053a474c11f83f9065a01f69b3842319820a0c972898105dd01ae03b87d900420ab4035831680ef1e4403089cd0c5e005c52e847508ca) (q (ReplayFast.packedGroup 6 0x268400c84ed28f22d34388840a800f0074117826b049a3c3c154811f000e0b941a28233101222e402f94a300ce01e4097812d2956063caea4079845e09aca5183450466202445c824b0c06039c86290c100e71b240394067806a01a48748abf00e5017e00382e5003a08bc135824b0552101402f815b00c706c4acb405f8c062594073806305fd001e00e822f04d6092c1278f0f05520a3c08f83050cf60614033817512ca528c3008803102e017c0dd800711aa551c85e4007845e22c4a5186011016196c4018817005e0eb402f81bb01ce03c4861920918be05640ae8637000e01e40d488fc80cf05d4202822f04d6285403380b308162594112819c80bf06d49a1401d803a0d3c06b401d80be047c06b9217003a2704060401d83ae017c0e582e5023e035c1b5801d02ae012e0cc84ce803b485c02585a5143a0ae40888849013609b490b804b0b4a063400e8613242647ac46791691335026e6f5818d139a007427f8613236228c45498969151205fc04d4111a42e012c2d28a1d057208bc36885510a9a04440d9816d031a273400e899b03a628c454995f50135077e86188f12189075e0e5822f04d64f4c02f82e5023e035c90b86e5142a108426795b88397072c2e9811f01ae012c90b91c31675072e02f82e5023e035c8e192170c8d06ce3cc95ca80bf047c1178305004e017c0d593d301ae532421080b680bf047c1178305004e035c19f805f035b0d1c8b94185845e00d40d2806928f22fbcb1d411f85ba0b7c08f413581de580208fc185016204d408f94a3033b1b7407381631c6104d60ba813481b7036c3c384fa830b0b4c0c28501033906160ce827b03090676059818519c2528c2be8eb30a163ab422984071c3506160ba81850dba25920c2c22f005e277411a880b0cb605d40738e191c62058c0ce82ba824b1e7c09241798da644720aac01922e500ae50e818d139a13b4995802b055504de13f8d7481eb0e9c07a841705f5037688e81551e510176789920920c9001605a861307661e041c5800501ba1f4c3ea91eb107a06b40bc88c5053204dc0d94005871602d430983b30f0201740c28825108223d400282990367241413841858fe606140ac81b2820305d408041c5833619c20ccc16d01ad061e17f8a4d129629aa0b6c96502da07141af416d828e075c25e414792ca08b41ad81d70692485c0ba8377028e05b42bc9600828f051c1ad9217070a08b40078175143a1e94235838f248613d423d8671139a06340a485a50332024c3c385290846235c30691d70539051e0c392170292051c1ca94c8838f058407341c58b9a0d343fc81c5047106fe37681bf0d12489a087c1690a49015e2e6826504be174c85180572a2903f607e95a1021e2bca0e0d14527da44ca086c10d016d06d64bb81b483634f6c202810c833311ec00c8d47148a06341468a990b1a27320b9c1730609065e54c8a57052e2a320c8c1df14fd06260c682ef14b22a641c18a7482ef05c41374173a9a20bea0aad20920d5053602987648297082410382ba828b4e0c305413f8296080c06382108247110479a410986aa259207bc14b03ea031cb0a40ed82ea2eec4b240e581ae0e54152409381265672067c16912c902ce00d80b30cd502a633880a907422bdc0aa80c1825a45ca026c67103160e5c3af838105aa19c40c583970ebe0e049ee82a913c6154c3e88761242e270410f80c1039a06dc955804d2bc5030633882a903160e5c3af838113c62704060892d0609030600c879907321be400d81230e8502ae2018ad2814b02a415f81cb05f9023e0828dc480e348a40138f7e805b1bb40be83af005a0c3c1868185276d00b637683af028a00b4421830b193100b610481e680433c6c40c401980e2008401682e9019e406ca6494ab20360064010802d05d2143403880b30f2e0bb42e580c1015634041eb94cf19d2106c01d812904665994401812101da221c78a8f2109223c62038c02d05e2008600c80210e7a485c016803f01661a8c34d82f9011e06aa010c02d003214e480d8021299e1104674803b08d601c444f82a1070d01c600c802d004249f42a68549088233a413594cf2ac214e43cb834900e247942b6872b0d7a0a8c1444021805a006428685390f2e008409f80c10e560294086854706924884007846b07f610e42b380e4814b008406080190e561e5c05285390a1a04fc0168373019e406c9ff9537087606642358205029a4e1a060c0b3005a006428687972036030455b810d27fe10fa010c5c3016600b400c901b00424ffc08685470692172c16440218b8602cc01680190a720c8c79580f7014e27142e68385004103de6e09150819f02cc1ce890a80e302cc0168797251e110448580710e8502ce016801904f6043411d40aba4a24ddc379874280e30c7c341402d8156033c00c80f704d20bac01f82630452406c0168d0103e6264468888b112f63acc08493ef10161f0c42e842f00da31f405980451a62123c104819f17f606a2016c0ab0032033c07b826905d600fc13182290a1a406c29991652abe027c8a38013080a11ac568802d00e208a40a88121020a45ec9f68ed282a33834719844d1c7101c60388035139a069c9e28e1c80e3058400480710eda04847984071a27e337c894402d81020edc0388d19005a3b943b68ee880e339440388eec8273) (ReplayFast.packedGroup 6 0x8c4401881700d20d5c1a780070aca015c0318001007a00340a08049272a00440ff94cf080a23f404b942b076241d2008c57b22ca00fcaaf8011125a10f4230846b0299018e67482290209015e0118ce9002600b411888091172202c32d88030f56205c034825d000e015c0068455000200f49ca905720ee462c024840f0b1e502a02bc0071e7e3c045198f4505e217b476b402d8046097467482290abe4fbc401880b100a1eac3e187af00ae0bc401694cf080a07c420d81c12c96413a016c05705e24fbc40287af10161f0c401882b0f56205c2af80230026097400394cf080a01ac006844d083607c4016939500c64144046c7110119018e25d8bd5224a018c839408d8cd2162a035c7ab0abe008c20d81f100d5015e9f7880b0f86200c415855f002609741a78229000e07fc02b808d013e026a02bc007002607fc9f788050f5e202c3e1865b100620ac3d588170abe008c12e80a7001a1134aaf809f080a07c402b9395017e03060b08118817f3d847d98f6f00c62f52053c007002607fc9f788050f5e202c3e188030f56157c011825d013e358c0f8857f1da5023677b80a31db101ae79984bb1de9018e14795d8805b43c4b25903e802702c41148ce905d604a4174825d000e08bc8a3891b1006202445c801300c6131c0168e5b1d8600f433480bb0bf211f2016c007098e33a4031802d08aa113492a8e5f1d7e3ad40a08d491d7225347574063800e3b1476092551ced00b60038e2524aa384a009c2eb19d208a4174822f228e246c40287af10161f0c32d8007005a023417482eb04ba08a4009402d85d633a411482e9045e451c48d880b0f8604a412e8007005a041401e800d07c601240318041155610ba031c80b0cb6200c0318f171ec5018e33480011056346c05d828f0baa17e43e882411ee100b61758ce904520ba41179147123620143d788091172202c3e188030f5604a412e802d089a018c02080a320aa07c46a4905080c7001c92a800c805b0bac174825d00d60ba4175806304ba00b2031c00700c6038204dc09b00be3d9482780f319be0cd4810409b900a1ebc401882b04520cb40038f83206a426456b8bd519be19bc8108ad9041e02fc0ea83348127200c415805e811b42ac78b8fc88027004c82d80a30081004e162801280d701040518ef8805b4f940164063800e0b14765405f837a2f52026d06118ca430a01bd21502a63962016c4bb1d91004e25d8f64800f00b4003822f002600dc02f804d01ae018c12e834100d6088487787f706da452469b80cb0a9a1dac784406b80f2018e1178007005a004c02f804d01ae00dc674826b27ba0594787824f0496050c03182e5038607340ad83e10a9a3c24958917280c7100c8bc8ce9060a03d433d857b0aaa059c496404d869e01340548985043e0c143b08cdb05ce19ec0fb8b891165017e3388013805a004c16b835706aa0d041a7805f03b613d48b99669092a062c046811b0189017e0038ce9005a004c114825d069e035c14782d9045e0b5c8a3891b100620ac03180192baa00d403481a500be0b14822406380f2004a02fc03517aa01a2009c02d000e33a4117826b00be0b942bd8013082e1ecc57b80d702e23c3c91494f5058605ca009c22f000e33a4135805f05ca15ec016817500c63c3c125801302aa2caa009c00702ea273405380130a26033c71a4013a2ca004ca01851c80c7017c1728175005a035ca64917302ea049202fc22f000e33a4135802d060a00ec02f908702b6018c78782a1049a464cb369173270e31ec93e854b08d610e2031c15b210e035ca64917280bf00b41178305000e33a413589cd01fe03a4910805f00960aa4787824d0126108c93e854d0da225546f581970a3a13f403f404b82ae012c06b405fa38605c202bcce9045e01ac02ac261006900b6003848b000e33a416982df05ba04a41198809107605d402d817519d21b94117826b031a0e140bb83bd07960e541d083a30552273450e814b0c26015c183805500be05b4199828d148a2a6405a87810059017e1178ce904d606544df4057866e0ce40b181c8803b184c0c14007800e09a408f8007004e08bc1828107003a097c02b805f025e04b4033806314ba026c16795f90179026e0038027045e047c00e82a900ae017c182812d020e04bc033806314ba09ec4ee8233101222e4a4080cc80c710140314067a442097c01380a72a8201c4a2f809b0bb20b44919811327361e7477388ec80bf015c003825f003a0aa4013811f0572017c1378b190466202445c80c100ce09ec2e280cd059e02f49168136819b047c11786d10cc20eaca5181de818309bc0738405289a4ebc4c3841513420d0c86180190e2213b202fc057000e097c00e82a9004e047c11780a72a82173404d805f1d42262c1d5409b859e04dc408405f800e1734013811f014e015c00e82a9045e169436892db00be569426495ec80bf063401a944d00160d74066915e80af001c12f801d023e009c1178305020e0b1c02b8d3f025e04b43b48771186a0b447c3923324420c7c08988ed09e62adc28c4057800e174c00e8191058e015c2e680df060636d2003c11f003a0aa400382d906aa0d041ab805f065a0ae40c6806708420f8c04d846b030d026e003807986aa0d5c8b94067831a034c1558a2b1492299c4b082791066481a02fc229080a)))) (q (q (ReplayFast.packedGroup 6 0x437a00ec00b005a3ab4011822f1162007411a880b0f8600c4a518901221100f611788b1046a200c414800104d6001c84790e70372445c1b2890f20da0c1c78793d2805b002c004800119d24a3c5ab86e5005a00f420d8a66807b00b4005800100124a3c6748b570046246c40287af10161f0c003822f05fa0e14094801d006200de2d992e10b0a05a403694dd107100be861908f209600bc890403189ca44ba00ec023000208c440287af10161f0c40187ab001643742af90dd03e24322005cce100020074004800b006619c42e58d09025a25940b48f10801708bc00080370356009c00e8009031a17ec00584210b420bdc01880d72cf6012c90b81ac806300dc013801d001206342fd800b084208bc00081ab05ee008c56d8803102e001c147829b00ba00c4632844d009a41a40b48ad319a6022c63b8964806f00fca518007000208bc17e818d0bf600240059561006e287406b816d07420e8c0ab89cd05de03e40a580b5013a036a01bc009031a17ec0058007000208bc17e8a01003a4b540118adb10161f0c401882b102e0a3c022825f007a107401b4045851e00041178f0f01ba0114632804d20de1b4c76d404580023cb40858eda807f1014004818d0bf6002e086800a807b346c2729038806f411c85d9085008e0c2412240319dfe09dc77d402f8d9a05a4188401d80120004003822f006200bc016822f000233a4135802315b6202c3e18803102e002400382f70dca00fc00e828f04963c3c154803d020a501c632934320c50076372818d047e202c3e18a1d01ae00dc00e83a123d610c446785288087035c0d083a102da055c1c3403f85ee004a01bc8091076202c3e18f0d021613940b48f2f01060cea017c22f00020024003802f00634a3c17e402f800233a4004802d00460bdc37294cf08362804018802f0216073c0904031831a17ec56d8809117215948e492e1051a03e42a183a70d1a123c799402f8216115403f402d89a20022009c0a50ce100467878a1c801b009c2054009800205d4001c10f12c900060018229001209cc405885d006215ac00083d504d2102a004c2290002000c7528023069e08bc134825d1162447482580930469000e004801300060ba400880351732200c178822f04d2097410c844504560032004c2690026004400082290afa0024759401380060ba4008803500020bc475380071cd619a438882690b163a8a008c00305e20d54003801304d200440118adb1016217400182f108a631646168f44802309a4008400b816e0064005401180060bc41aa8007002609741148001000e4b5400182e905e20044034911f0e224de2008c229000e000496a800305d20bc42b2801121d23cb49f6910b0a4206bc83740118452000400392d500462b6c40287af101222e400182e90cd200443888b60802312ec81e40038002000c134844f2946089420280d501c6117c0ee400981c6528a001c0010006002471880071cd61594338819b1705000e008822f000200bc56d880b10ba159463e8007001200440588269045206940168f81089e3f0c001807b1f8204cc1d88f70805b30b4008c269002200241178001005e2b6c405865b000e0584016908d038a1a4a016c3550022058415d822f000200bc56d880b0f8615942bf82c5008601140238d3106aa052c0088009012a000412e904d19920bac81e819f03510046000822f04d23eb40178adb100620ac1a7825d00be3d7a004c22f000200bc56d880b10ba08a40048269005a00d400894a308a60de404740118aca001c7188e6b00223862016c269045e00040178adb101621742b2802d18fa114c01b402d801209a41178001005e0d5401681610576097456d880b0f86196c003803f009201a4060908c809305842b284190afe057c69881a7207900fe79480a31de500b60048269045e00040178adb100620ac114825d005900de6168ed6805b159400381a51eee3b447d681af005a4fb47b6828f1f4e11347d4845f13cd0026175800104d2097400494a308a63712004c22f005e2b6c40488b9000e0024751907f1cd50026117802f15b620143d78007006e00241b8908c801308bc0178adb101222e400440379f5a010425d8f5e805b2f549618f5e80131064011800900e60102009c0a5280100360038eb51cde04c47324001800200341788007014a05aa006c001000e004c9d881fe80030004674800d04523b0400980351c42001c73a81af1cce11341d88eb0801b08a4000825d001a403472e802d05e23b14268964a805b001c0008229001a39dc71180130abe00d471c801181e6331a006c2290026000446588050f5e200c2af825d000e00b400682f100221134a6784050836268c2fb80370d92397c75a8eaf028246ac05d4011806a001c2638455011a3afa006c02d0452004c000803506ae0d3c003800d098e00440a881a701e63342008c007002207fa016c0130002232c40187ab101600d412e8357069e001c7088e13005a00fc178808d1c4900fe0038e13045e07fc8a38e0d01e6557c04f8e1b002210140278e1d281e13e2016c0071c26232c40488b91c3e28cc71282f107a1003600983d10003004c12e8ce90452001c011802d00d208c4401880b0f56196c00090ab1e8641640608fc905e249f4a67854d083644bc2028631027244fc25181fa8003008c6748013005a) (q (ReplayFast.packedGroup 6 0x12409d869b0679000e0038033037a002c6748265004e097c00180e7007a00a4011802c801700cc0108003031a009411e8965001649f4210846b07c6061a012c27b0032068c018400380063702011cc5910aa20ac68d841d007d00860019172802f00bc01280370952008a001c0330042039c00b956105f2000a010c01704ae00cc2e69561004206d200bc03304f6173400483bb037a004400b803b006a558451494051502074428a802a807700cc2e6826b2ac203bcb0086a112ca49f40224035806617340de805100c6004402581b480674e1c98c80ef013100ae019803b0e2a00c200ec22718ee1eb2003c22904d2001a000c031000200f2006c035003a0034254802a80cf110485b406580ce2872031c1451439018609f8a1c80bf0a3c0a3405d851e05b2000c0010255016e03e8a1c80b3000404040578002076202ac27d143901461508a1c809f00044e5404d82de2872025d33514390126a2f8a1c808f031c50e404580022eea021c0011bd9010613f8a1c807f00047f6403d80023faa01dc0011fe500e61278a1c806f0004809403380023fa2018c0011fed00be0008fd4805b00047e8402b80023f4a014c0011ff100960008e5080470004818401d80024022009c0012005003600082ae8013001c00489c5001a095c06b823d05e60b6c07b817504de001c0ba805a801b001c0048019138a45cc000817505ee076453f40098012001c06b825705b608f407b82f505e655840ba813c8017071c078400980020024003956105ee03b2004c00100120bdc00380ec80130004003826b03b200249ee817712da2a647fb8ff917761c3c0e78ff28013000400381d914ae27340c68a991c9a0a32003c34f000e0bc417482630016085c1aa835704ba035c13182f105d20b5c006917300020a3c00c83b10026002407c8e511faa181c81840138002040a006c35506ae45cc08d826305d20d541ab80d705e20b5c00c831512ca5754a7f8ff5000201841078a3d031a0cb402881890206234c0048a56801700041e4800100d20abc01a96592012009424e40098002281436480fb2061001e1aa8357270e000408482631e3e001c06b828f04ba10140058009001a0004032808b010a02ac1f88dff1c8d0036000840501ae0a3c0b08f591e9215642c48bd5102620ac42e88bb0b62131405786a91ea2106c7a940098002098c084825d0012394400c81a2801300042028f1f01ae0a3c0b080091eb23d242ac8bd510262174338836d015e08841738f50800f001c03c400b8002098c78f82d305d6002471e8e411ca6162412c400980023c7c0b0800b1e92203c02040078212000400c835701ae098c00384950012597c02883b702c201d2004c00104c63c7c16982eb0012394472986c901f100260008f1f001603e4004400780320d5c00395d500a9001e00082631e3e0b4c17580070862002c9da40078002001c707400b80023c7c0b08274801300040c0806f1eb1001e0008ec71dde3b749f28eea800302cc00980010012039c003822f003a06ac013800d00b2168433893dd00460bec0db800b015228a40bb40238ce2053c4b2818d14020e84a50817101d50036006801d004e008c210400d845e000400e81ab0046004c00480e7000e00a469682a9049619c40c693dd029e3a849ce85fb001900a600e80270172008e00e93b1002500760098001000e08bc17e8a010601004e00e8013003a33a440e822f04be009c4ee8235100620ac014802b083a008a015c50100530074674822f004e001c00082fd070a0c0400480b7003202244b2857d039e00a41548149005500a64e68a4d01b20bfa011c0010012039c0038e571cd6254474e401d816608bc000826b0012039c003801d0052008c0178039011649e41548135005900be22f8eb2804700040118077016d00b663b81768053007420d802900760074117800104d6002407380071a5a35b41ef82a902ee31dcacb4029800200740ba841b00470074117800104d6002407380071a5a35b4154817701de4c6200ec115000208bc135800901ce001c011803b251e0bf4372801d299e00a40e7802d003211ac28e80a1008500b60e7808b0a3e145c1d1814302f605dc064959c805310140038001045e0bf400e86e504d600240738029005a00645a78177025a533427e402d811600b41d183a10d9d00b60a1817b02ee567409680c91a1900a6000800901ce387c75f8ebb1d5200a425a4023800208bc00480e7000e0bec0ba818d12ca007408094a10696482414780d707460e84048401d800208bc1358f0f01c9004e100801a801302cc00980270011002e019808701864a5a004c02d0026002c006802f294600b40118009002608c440588990016003417b801d007a05e497b816909461352017c001005a002c67090c28027002400380130062008c016822f13ba08d4405885d003a00bc20e80d508be3164676402f800208bc016800b0062008c4ee8235101220ec003825f005d00c6000800b005a008c11789dd046a202c42e8031100a1ebc3e1800705fa0e142058b57006e31640b4914500da20e42d992e10b0a537201bc02d000208bc003800b16ae102c01189dd046a202c42e8031100a1ebc3e182fd070a00dc88e401d803a009c00e800b005a3ab40118001045e277411a880b0f862174018825f02d2289a018d0c318b2) (ReplayFast.packedGroup 4 0xe1400480ad09ea002a007c34d06aa05d4093812f27ba009c1328ce900ca0bf2004d3dd0d9e0e14005400780060d540038227001e002463b81b114ba048c001800708f6002411e801904ae06f41aa8227001e4f440238c21002205d448182bf063e01544ef948100cd00260088003000e11ec1138019037a0d54009827b0012479491c826b0072580402c8a4f032615ec02b401380060d540038227001e31dca8a804f14b900460018007023a0052003c00306aa06f4026801b016e002491081750026004412b823d05f20b8400f800722fe1d24919800306aa05d415f8061047a58a427a800306aa05d408b93dd003645440c680d30042273200fc01301fa000c1aa81750022095c0de8061022e4f744e686cf003e0086b078367091e079200fc6cf2be500460018355016e4f74910801b001206f4008801f12aa0084a5580588043000c1aa826b003605c400981752902000200fc003016e0d54135817b00264f7400d800900a6008400f805900ae293a010c00306aa02dc9ee826b0d9e27340b881bd0022004c0ba8127025e045c06892210036108400083e3031a034cb0783670a6a0794453809510fa25fc22e83308027000c1aa80b702ea4f74910801b0012151c4dd80710ff20b94367837f13be147c009400b87ca29ec6528a4c800f))) (q (ReplayFast.packedGroup 3 0x6340a4800b851a16345224009816a3812003c0170061000e0008497016e01740ab91730002125c05b805d02ae0492000c003001211ec1138019000e33a41aa81bd04ca009c12f8201009a05d49109239025e011c0058001017a003416e83a900b65472005d22119d200740218a5c8013006c0038ce900060d54132802704be05d400480010016003c55b8c9f2901003e00d800306aa001c132825f02ea33a40008009001d002e00d800306aa001c132825f02ea33a4013800b000200240de800d001f0b749379480801b000c1aa93dd2442001c00689df064a01045d280bc8017565c004c00306aa001c0de801b001e) (q (ReplayFast.packedGroup 2 0xc90b83a1139a06341718377092e110c0a4800500be002402282f700ae33a412f85fb000d0026005818c800b000424b8003169e0ddc03b8001031a184c90b83a1139a13d41c28443029600340028a1111ae233c46887f3107a23140df82b500122572002c14b031a25841558a3b0dda05f4002400d8002) (ReplayFast.packedGroup 1 0x1069e00040018b4f09ea485c24b83a1070a110c00c89cd000a0bbc52380b502fa02743f840058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37878 : (runProg 6 (evenMask 217) (s37878,get4 s37878 0) p37878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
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
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h44 h68 h84 h86 h88 h90 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u38 := (R (R (R (R (R Z5383 u22 22) u42 42) u86 86) u102 102) u106 106)
  have good : Claims4 f s37878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7242,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R (R Z5173 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u97 97),Z6064,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2790,Z6706,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z221 65),Z3684,Z7585,(R u65 Z221 65)⟩,⟨Z1065,(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),Z1065,Z1065⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6174,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6821 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z429,Z3884,Z7731,Z429⟩,⟨(R u90 Z1338 90),(R (R Z5768 u42 42) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2358,Z6344,Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z6968,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4991,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,(R Z5959 u68 68),Z1497,Z1497⟩,⟨Z2593,Z6546,Z2593,Z2593⟩,⟨(R u63 Z3266 63),Z7104,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,Z7270,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R (R Z5323 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6092,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u127 Z2841 127),(R Z6728 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3742,Z7619,Z275⟩,⟨(R u88 Z1161 88),Z5442,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2135 u97 97),Z6210,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u90 Z3006 90),(R Z6844 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106),Z7768,(R (R Z484 u26 26) u42 42)⟩,⟨Z1383,(R (R Z5820 u42 42) u106 106),Z1383,Z1383⟩,⟨Z2401,Z6438,Z2401,Z2401⟩,⟨Z3208,Z6991,Z3208,Z3208⟩⟩,⟨⟨Z679,Z5018,Z679,Z679⟩,⟨(R u90 Z1538 90),(R Z5986 u68 68),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2636 113),Z6571,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3298 127),Z7124,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7349,Z88⟩,⟨Z934,(R (R Z5359 u22 22) u86 86),Z934,Z934⟩,⟨(R Z1923 u97 97),Z6119,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2886,(R Z6751 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),Z3799,Z7649,(R u79 Z328 79)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z5636 u42 42) u106 106),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u44 Z2250 44),Z6244,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3074 44),(R Z6881 u68 68),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4894,Z7849,(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5844 u42 42) u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u49 Z2514 49),Z6463,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,Z7032,Z3224,Z3224⟩⟩,⟨⟨Z707,Z5052,Z707,Z707⟩,⟨(R Z1628 u24 24),(R Z6016 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2687,Z6600,Z2687,Z2687⟩,⟨Z3355,Z7160,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z152,Z3642,Z7424,Z152⟩,⟨(R u84 Z1005 84),(R (R Z5377 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 Z2006 104),Z6146,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,(R Z6781 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z382 88),Z3847,Z7688,(R u88 Z382 88)⟩,⟨(R u90 Z1322 90),Z5713,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2327,Z6290,Z2327,Z2327⟩,⟨Z3119,Z6906,Z3119,Z3119⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4942 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u84 Z1440 84),Z5869,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2546 49),Z6504,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),Z7059,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5136,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6036,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z6663,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3412,Z7223,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7247,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z5178,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R (R Z2803 u86 86) u102 102),Z6711,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3699,Z7591,(R u65 Z232 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5408 u22 22) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2095,Z6187,Z2095,Z2095⟩,⟨Z2965,(R Z6827 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4735 u22 22) u86 86),Z7739,(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5772 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u38 Z2368 38),Z6410,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3182,Z6974,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),Z5002,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R Z5964 u68 68),Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6555,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3270 63),Z7108,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,Z7287,(R u1 Z41 1)⟩,⟨(R u79 Z792 79),(R (R Z5341 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1875 38),Z6098,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2850 127),(R Z6733 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3759,Z7629,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5469,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2229,Z6219,Z2229,Z2229⟩,⟨(R u63 Z3037 63),(R Z6852 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4797 u22 22) u86 86),Z7785,(R u90 Z491 90)⟩,⟨Z1390,Z5824,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6444,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3212,Z6998,Z3212,Z3212⟩⟩,⟨⟨Z689,Z5032,Z689,Z689⟩,⟨(R Z1550 u86 86),(R Z5992 u68 68),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2664,Z6580,Z2664,Z2664⟩,⟨Z3317,Z7129,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z7359,(R u1 Z92 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5363 u22 22) u86 86),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u38 Z1932 38),Z6124,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u88 Z2892 88),(R Z6755 u68 68),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,Z7658,(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),Z5652,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2260 44),Z6253,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u44 Z3085 44),Z6885,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z545 79),Z4910,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1428 84),(R (R Z5848 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2525 113),Z6480,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3228,Z7037,Z3228,Z3228⟩⟩,⟨⟨Z712,(R (R Z5077 u22 22) u86 86),Z712,Z712⟩,⟨(R u88 Z1643 88),(R Z6020 u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u84 Z2691 84),Z6615,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3370,Z7170,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3649,Z7445,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5381 u22 22) u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,Z6155,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6807 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3861,Z7696,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1326 90),(R (R Z5732 u42 42) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2338,Z6310,Z2338,Z2338⟩,⟨(R Z3123 u108 108),Z6911,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4948 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1464,(R Z5875 u68 68),Z1464,Z1464⟩,⟨(R u49 Z2550 49),Z6522,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3253 127),Z7069,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5144,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u33 33),Z6043,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2739 113),Z6668,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3420,Z7227,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7254,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z5192,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1828,Z6079,Z1828,Z1828⟩,⟨(R u63 Z2814 63),(R Z6715 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,Z7596,(R u65 Z239 65)⟩,⟨Z1141,(R (R Z5412 u22 22) u86 86),Z1141,Z1141⟩,⟨(R (R Z2107 u33 33) u42 42),Z6195,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6831 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4757,Z7746,(R u65 Z450 65)⟩,⟨Z1355,Z5777,Z1355,Z1355⟩,⟨Z2384,Z6416,Z2384,Z2384⟩,⟨Z3195,Z6981,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),Z5009,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5970 u68 68),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2621 113),Z6560,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3274 63),Z7114,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,Z7292,(R u1 Z45 1)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R Z5348 u22 22) u86 86),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R Z1897 u33 33),Z6103,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2860,(R Z6738 u68 68),Z2860,Z2860⟩⟩,⟨⟨Z300,Z3765,Z7633,Z300⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5596,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2236 u108 108),Z6224,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6860 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4855,Z7795,(R u90 Z502 90)⟩,⟨Z1401,Z5831,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6450,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,Z7007,Z3216,Z3216⟩⟩,⟨⟨Z693,(R (R Z5040 u42 42) u106 106),Z693,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5998 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u20 20),Z6590,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3324,Z7136,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7369,(R u65 Z126 65)⟩,⟨(R u84 Z951 84),(R (R Z5368 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z1942 38),Z6131,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2898 88),(R Z6762 u68 68),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z349,Z3827,Z7665,Z349⟩,⟨(R Z1287 u81 81),(R (R Z5691 u42 42) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6258,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3089,Z6891,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z556 79),Z4916,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1432 90),Z5853,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2531 113),Z6486,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),Z7043,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,(R (R Z5084 u22 22) u86 86),Z717,Z717⟩,⟨Z1655,(R Z6026 u68 68),Z1655,Z1655⟩,⟨Z2700,Z6620,Z2700,Z2700⟩,⟨Z3380,Z7176,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3665,Z7458,Z194⟩,⟨Z1038,(R (R Z5393 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 Z2064 104),Z6160,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2930 49),(R Z6812 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3875,Z7704,(R u1 Z411 1)⟩,⟨(R u90 Z1330 90),Z5739,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2345,Z6315,Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z6920,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4953,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1478,Z5890,Z1478,Z1478⟩,⟨(R u113 Z2570 113),Z6530,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3257 127),Z7079,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5150 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1798,Z6054,Z1798,Z1798⟩,⟨Z2750,Z6691,Z2750,Z2750⟩,⟨Z3455,Z7232,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,Z7263,(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R Z5317 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z1838 44),Z6088,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u63 Z2826 63),(R Z6721 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3730,Z7603,(R u38 Z256 38)⟩,⟨(R Z1154 u24 24),(R (R Z5417 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6200,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u90 Z2995 90),(R Z6837 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4787 u22 22) u86 86),Z7763,(R Z480 u26 26)⟩,⟨Z1367,Z5786,Z1367,Z1367⟩,⟨(R Z2397 u106 106),Z6426,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3200,Z6986,Z3200,Z3200⟩⟩,⟨⟨Z669,(R (R Z5014 u42 42) u106 106),Z669,Z669⟩,⟨Z1530,(R Z5980 u68 68),Z1530,Z1530⟩,⟨(R u113 Z2632 113),Z6566,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3294 127),Z7118,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,Z7333,(R u65 Z69 65)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5352 u22 22) u86 86),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6110,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6746 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3774,Z7642,(R u15 Z314 15)⟩,⟨Z1235,Z5605,Z1235,Z1235⟩,⟨Z2241,Z6230,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z6873 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4883 u42 42) u106 106),Z7815,(R u15 Z518 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5839 u42 42) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u104 Z2495 104),Z6458,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3220,Z7014,Z3220,Z3220⟩⟩,⟨⟨Z703,Z5047,Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6007 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2681,Z6595,Z2681,Z2681⟩,⟨Z3328,Z7148,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7395,(R u65 Z130 65)⟩,⟨(R u84 Z998 84),(R (R Z5372 u22 22) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u104 Z2902 104),(R Z6770 u68 68),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3832,Z7683,(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1318 90),Z5704,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨Z3108,Z6899,Z3108,Z3108⟩⟩,⟨⟨Z567,(R (R Z4937 u22 22) u86 86),Z567,Z567⟩,⟨(R u90 Z1436 90),Z5859,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2542 49),Z6494,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),Z7051,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z5116,Z721,Z721⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),Z6031,(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,⟨(R u49 Z2718 49),Z6627,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3395,Z7217,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3675,Z7486,(R u1 Z206 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 Z2075 104),Z6166,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2946 113),(R Z6817 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3880,Z7720,(R u1 Z421 1)⟩,⟨(R u90 Z1334 90),(R (R Z5761 u42 42) u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2351,Z6326,Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z6931,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4981,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1491,(R Z5954 u68 68),Z1491,Z1491⟩,⟨(R u113 Z2574 113),Z6536,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3261 127),Z7098,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5165 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,Z6059,Z1809,Z1809⟩,⟨(R u38 Z2761 38),Z6700,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3462,Z7237,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7244,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R (R Z5174 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1817 u97 97),Z6066,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2800 u102 102),Z6707,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,Z7587,(R u65 Z225 65)⟩,⟨Z1069,(R (R Z5404 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u104 Z2081 104),Z6182,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2956 113),(R Z6823 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,Z7733,(R u65 Z434 65)⟩,⟨(R u90 Z1339 90),(R (R Z5769 u42 42) u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u38 Z2362 38),Z6346,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3166 127),Z6970,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4992,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5960 u68 68),Z1499,Z1499⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨(R u63 Z3267 63),Z7105,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z7271,(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R (R Z5325 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6729 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3747,Z7620,Z284⟩,⟨(R u88 Z1162 88),(R (R Z5457 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z6211,Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R Z6845 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4793 u22 22) u86 86),Z7773,(R (R Z485 u26 26) u42 42)⟩,⟨Z1387,(R (R Z5821 u42 42) u106 106),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6440,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,Z6992,Z3209,Z3209⟩⟩,⟨⟨Z682,Z5019,Z682,Z682⟩,⟨(R u90 Z1539 90),(R Z5987 u68 68),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2645,Z6572,Z2645,Z2645⟩,⟨(R u127 Z3299 127),Z7125,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,Z7350,(R u1 Z89 1)⟩,⟨Z935,(R (R Z5360 u22 22) u86 86),Z935,Z935⟩,⟨(R u38 Z1929 38),Z6120,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u104 Z2888 104),(R Z6752 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3800,Z7650,(R u79 Z331 79)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5637 u42 42) u106 106),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u44 Z2251 44),Z6246,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u44 Z3079 44),(R Z6882 u68 68),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4905 u22 22) u86 86),Z7850,(R u79 Z539 79)⟩,⟨(R u90 Z1424 90),(R (R Z5845 u42 42) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2515 49),Z6464,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3225,Z7034,Z3225,Z3225⟩⟩,⟨⟨Z708,Z5054,Z708,Z708⟩,⟨Z1629,(R Z6017 u68 68),Z1629,Z1629⟩,⟨(R u84 Z2688 84),Z6607,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3357,Z7167,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3644,Z7431,Z159⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5378 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2007 104),Z6147,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2914 49),(R Z6783 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3848,Z7689,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1323 90),Z5715,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2328,Z6292,Z2328,Z2328⟩,⟨(R Z3120 u108 108),Z6907,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4944 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1447,Z5870,Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6510,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3250 127),Z7065,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5137,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6664,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3413,Z7224,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7248,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z5179,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,Z6071,Z1822,Z1822⟩,⟨(R (R Z2804 u86 86) u102 102),Z6712,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,Z7593,(R u65 Z233 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5409 u22 22) u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2099,Z6188,Z2099,Z2099⟩,⟨(R Z2986 u42 42),(R Z6828 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4740,Z7740,(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5773 u42 42) u106 106),Z1344,Z1344⟩,⟨(R Z2371 u42 42),Z6411,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3186,Z6978,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z647 79),Z5006,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R Z5966 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2606 49),Z6556,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3271 63),Z7109,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,Z7288,(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R (R Z5342 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1881 38),Z6099,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u127 Z2852 127),(R Z6735 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3761,Z7630,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5495,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2230,Z6220,Z2230,Z2230⟩,⟨(R u127 Z3045 127),(R Z6853 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z496,(R (R Z4798 u22 22) u86 86),Z7791,Z496⟩,⟨Z1392,Z5825,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6445,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3213,Z6999,Z3213,Z3213⟩⟩,⟨⟨Z690,(R (R Z5036 u42 42) u106 106),Z690,Z690⟩,⟨Z1553,(R Z5994 u68 68),Z1553,Z1553⟩,⟨Z2668,Z6587,Z2668,Z2668⟩,⟨Z3318,Z7133,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,Z7360,(R u1 Z100 1)⟩,⟨(R u84 Z948 84),(R (R Z5365 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u38 Z1933 38),Z6126,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6756 u68 68),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3816,Z7659,(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),(R (R Z5656 u42 42) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2261 44),Z6254,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3086,Z6888,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4911,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1429 84),(R (R Z5849 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2526 113),Z6482,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3229,Z7040,Z3229,Z3229⟩⟩,⟨⟨Z714,(R (R Z5078 u22 22) u86 86),Z714,Z714⟩,⟨(R u88 Z1646 88),(R Z6022 u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u84 Z2692 84),Z6616,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3373,Z7171,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3651,Z7450,(R Z165 u20 20)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u104 Z2061 104),Z6156,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2926 49),(R Z6808 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3866,Z7701,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1327 90),(R (R Z5733 u42 42) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2339,Z6311,Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z6914,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z594,(R (R Z4949 u22 22) u86 86),Z594,Z594⟩,⟨Z1467,Z5879,Z1467,Z1467⟩,⟨(R u49 Z2551 49),Z6524,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3254 127),Z7070,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u33 33),Z6050,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2743 113),Z6670,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3446,Z7228,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7255,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R (R Z5314 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z1832 44),Z6080,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u63 Z2815 63),(R Z6718 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3725,Z7597,Z244⟩,⟨Z1142,(R (R Z5413 u22 22) u86 86),Z1142,Z1142⟩,⟨(R (R Z2108 u33 33) u42 42),Z6196,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6833 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4764,Z7747,(R u65 Z452 65)⟩,⟨Z1356,Z5779,Z1356,Z1356⟩,⟨Z2390,Z6418,Z2390,Z2390⟩,⟨Z3196,Z6982,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),Z5010,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5971 u68 68),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),Z6562,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3291 127),Z7115,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7322,(R u65 Z66 65)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R Z5349 u22 22) u86 86),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z1911,Z6104,Z1911,Z1911⟩,⟨Z2870,(R Z6740 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z305 15),Z3767,Z7639,(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5598,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2237 u108 108),Z6226,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),(R Z6861 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4862,Z7796,(R Z507 u106 106)⟩,⟨Z1404,Z5833,Z1404,Z1404⟩,⟨Z2454,Z6454,Z2454,Z2454⟩,⟨Z3217,Z7008,Z3217,Z3217⟩⟩,⟨⟨Z694,(R (R Z5041 u42 42) u106 106),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5999 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2672 u20 20),Z6591,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3325,Z7137,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7374,(R u65 Z127 65)⟩,⟨(R u84 Z952 84),(R (R Z5369 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z1943 38),Z6132,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u104 Z2899 104),(R Z6763 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z353,Z3829,Z7666,Z353⟩,⟨(R u90 Z1315 90),(R (R Z5692 u42 42) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6260,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u44 Z3091 44),Z6892,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4917,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),Z5854,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2534 113),Z6488,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3237 63),Z7044,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,(R (R Z5086 u22 22) u86 86),Z718,Z718⟩,⟨Z1712,(R Z6027 u68 68),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6622,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3392,Z7177,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3666,Z7460,(R u1 Z199 1)⟩,⟨Z1043,(R (R Z5395 u22 22) u86 86),Z1043,Z1043⟩,⟨(R u104 Z2065 104),Z6162,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2932 49),(R Z6814 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,Z7709,(R u1 Z414 1)⟩,⟨(R u90 Z1331 90),Z5748,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2347,Z6316,Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6922,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4955,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1481,Z5895,Z1481,Z1481⟩,⟨(R u113 Z2571 113),Z6532,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3258 127),Z7081,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5151,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1799,Z6055,Z1799,Z1799⟩,⟨Z2753,Z6692,Z2753,Z2753⟩,⟨Z3456,Z7234,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3522,Z7264,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z785 79),(R (R Z5319 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1845 104),Z6089,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2834 127),(R Z6722 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z260 38),Z3732,Z7604,(R u38 Z260 38)⟩,⟨(R u88 Z1156 88),Z5432,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6202,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u90 Z2998 90),(R Z6838 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4788 u22 22) u86 86),Z7764,(R Z481 u42 42)⟩,⟨Z1371,(R (R Z5817 u42 42) u106 106),Z1371,Z1371⟩,⟨(R Z2398 u102 102),Z6434,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3201,Z6988,Z3201,Z3201⟩⟩,⟨⟨Z671,Z5015,Z671,Z671⟩,⟨(R u90 Z1532 90),(R Z5982 u68 68),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2633 113),Z6567,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3295 127),Z7119,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7341,(R u65 Z70 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z5353 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6112,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6747 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3793,Z7643,(R u15 Z315 15)⟩,⟨Z1247,Z5607,Z1247,Z1247⟩,⟨(R u44 Z2247 44),Z6231,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3063 127),(R Z6878 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4885 u42 42) u106 106),Z7816,(R u15 Z519 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5841 u42 42) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2503 u108 108),Z6459,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3221,Z7015,Z3221,Z3221⟩⟩,⟨⟨Z704,Z5049,Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6008 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2682 84),Z6596,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3351,Z7149,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3637,Z7397,(R Z139 u68 68)⟩,⟨(R u84 Z1000 84),(R (R Z5374 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2001 u40 40),Z6138,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),(R Z6776 u68 68),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3842,Z7684,(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1319 90),Z5707,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2300,Z6280,Z2300,Z2300⟩,⟨Z3112,Z6900,Z3112,Z3112⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4939 u22 22) u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u84 Z1437 84),Z5863,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2543 49),Z6495,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3244 63),Z7052,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z722,(R (R Z5120 u42 42) u106 106),Z722,Z722⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),Z6032,(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z6628,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3397,Z7218,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3679,Z7568,(R u1 Z211 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6168,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6818 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3881,Z7727,(R u1 Z423 1)⟩,⟨(R u90 Z1335 90),Z5762,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2352,Z6338,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z6936,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4984 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1494,(R Z5955 u68 68),Z1494,Z1494⟩,⟨(R u113 Z2575 113),Z6538,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3263 127),Z7099,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5166,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u97 97),Z6061,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u38 Z2767 38),Z6702,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3463,Z7238,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7245,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R (R Z5176 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1818,Z6067,Z1818,Z1818⟩,⟨(R Z2801 u86 86),Z6708,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,Z7588,(R u65 Z226 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5406 u22 22) u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6184,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6825 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,Z7737,(R u65 Z437 65)⟩,⟨(R u90 Z1340 90),(R (R Z5770 u42 42) u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u38 Z2363 38),Z6347,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3175,Z6971,Z3175,Z3175⟩⟩,⟨⟨Z643,Z4997,Z643,Z643⟩,⟨Z1500,(R Z5962 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2595 49),Z6548,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3268 63),Z7106,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z7280,(R u1 Z39 1)⟩,⟨(R u79 Z790 79),(R (R Z5326 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1873 38),Z6095,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2847 127),(R Z6730 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,Z7622,(R Z294 u86 86)⟩,⟨Z1167,Z5462,Z1167,Z1167⟩,⟨(R u44 Z2191 44),Z6212,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3012 u106 106),(R Z6846 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z486,(R (R Z4794 u22 22) u86 86),Z7775,Z486⟩,⟨Z1388,(R (R Z5822 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6442,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,Z6993,Z3210,Z3210⟩⟩,⟨⟨Z683,Z5020,Z683,Z683⟩,⟨Z1542,(R Z5990 u68 68),Z1542,Z1542⟩,⟨Z2647,Z6578,Z2647,Z2647⟩,⟨(R u127 Z3300 127),Z7126,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,Z7352,(R u1 Z90 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5361 u22 22) u86 86),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u38 Z1930 38),Z6122,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u88 Z2889 88),(R Z6753 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3809,Z7651,(R u79 Z335 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5648,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u44 Z2252 44),Z6248,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3080,(R Z6883 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z543 79),Z4908,Z7852,(R u79 Z543 79)⟩,⟨Z1426,(R (R Z5846 u42 42) u106 106),Z1426,Z1426⟩,⟨(R u49 Z2518 49),Z6470,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3226,Z7035,Z3226,Z3226⟩⟩,⟨⟨Z710,(R (R Z5075 u22 22) u86 86),Z710,Z710⟩,⟨(R Z1630 u24 24),(R Z6018 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2689 84),Z6608,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3359,Z7168,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3645,Z7434,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5379 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2009 104),Z6148,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2917 49),(R Z6785 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3849,Z7694,(R u88 Z393 88)⟩,⟨(R u90 Z1324 90),(R (R Z5725 u42 42) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2329,Z6298,Z2329,Z2329⟩,⟨(R Z3121 u108 108),Z6908,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z582,(R (R (R (R Z4945 u22 22) u42 42) u86 86) u106 106),Z582,Z582⟩,⟨Z1452,Z5871,Z1452,Z1452⟩,⟨(R u49 Z2548 49),Z6519,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3251 127),Z7066,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5138,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1786 u33 33),Z6040,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2733 113),Z6666,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3417,Z7225,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3496,Z7249,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z762 15),Z5188,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z1826 44),Z6072,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6713 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,Z7594,(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),(R (R Z5410 u22 22) u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6190,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R Z2987 u26 26),(R Z6829 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4744 u42 42) u106 106),Z7744,(R u65 Z447 65)⟩,⟨Z1345,Z5774,Z1345,Z1345⟩,⟨Z2377,Z6412,Z2377,Z2377⟩,⟨Z3192,Z6979,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z648 79),Z5007,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z5967 u68 68),Z1516,Z1516⟩,⟨(R u49 Z2609 49),Z6558,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3272 63),Z7110,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,Z7290,(R u1 Z43 1)⟩,⟨(R u79 Z794 79),(R (R Z5344 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,Z6100,Z1885,Z1885⟩,⟨Z2855,(R Z6736 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3762,Z7631,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5504,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2231,Z6222,Z2231,Z2231⟩,⟨(R u127 Z3049 127),(R Z6854 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4831 u42 42) u106 106),Z7792,(R u90 Z497 90)⟩,⟨Z1394,Z5828,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6446,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,Z7000,Z3214,Z3214⟩⟩,⟨⟨Z691,(R (R Z5037 u42 42) u106 106),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5995 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2669 u20 20),Z6588,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3319,Z7134,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,Z7361,(R u1 Z101 1)⟩,⟨(R u84 Z949 84),(R (R (R (R Z5366 u22 22) u42 42) u86 86) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u38 Z1934 38),Z6128,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2896,(R Z6760 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z344 79),Z3823,Z7663,(R u79 Z344 79)⟩,⟨(R u90 Z1267 90),Z5661,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2262 44),Z6255,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u44 Z3087 44),Z6889,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4914 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,(R (R Z5850 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u113 Z2527 113),Z6483,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3232 63),Z7041,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106),Z715,Z715⟩,⟨(R u88 Z1647 88),(R Z6023 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u84 Z2693 84),Z6618,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3375,Z7172,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3661,Z7451,(R Z166 u20 20)⟩,⟨Z1023,(R (R Z5391 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u104 Z2062 104),Z6158,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2927 49),(R Z6809 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z406,Z3868,Z7702,Z406⟩,⟨(R u90 Z1328 90),(R (R Z5736 u42 42) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2343,Z6312,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z6915,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z603,(R (R Z4950 u22 22) u86 86),Z603,Z603⟩,⟨Z1470,Z5882,Z1470,Z1470⟩,⟨(R u113 Z2568 113),Z6526,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3255 127),Z7072,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5147,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1791 u33 33),Z6051,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2744 113),Z6672,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3451,Z7229,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7256,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R Z5315 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z1833 44),Z6086,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u63 Z2820 63),(R Z6719 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z247,Z3726,Z7601,Z247⟩,⟨(R Z1150 u24 24),(R (R Z5414 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2109 u33 33),Z6198,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6835 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z455,(R (R Z4784 u22 22) u86 86),Z7756,Z455⟩,⟨Z1364,Z5783,Z1364,Z1364⟩,⟨(R (R Z2395 u102 102) u106 106),Z6419,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3197,Z6983,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),Z5011,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1527 90),(R Z5978 u68 68),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2623 113),Z6563,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3292 127),Z7116,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7330,(R u65 Z67 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z5350 u22 22) u86 86),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z1912,Z6106,Z1912,Z1912⟩,⟨(R Z2880 u40 40),(R Z6744 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,Z7640,(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5601 u42 42) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2238 u108 108),Z6227,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6862 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R (R Z4876 u42 42) u106 106),Z7812,Z512⟩,⟨Z1413,Z5837,Z1413,Z1413⟩,⟨(R Z2478 u40 40),Z6455,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3218,Z7012,Z3218,Z3218⟩⟩,⟨⟨Z695,Z5043,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6000 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2673 u20 20),Z6592,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3326,Z7142,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z7376,(R u65 Z128 65)⟩,⟨(R Z969 u81 81),(R (R Z5370 u22 22) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1944 38),Z6134,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2900 88),(R Z6768 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z354,Z3830,Z7676,Z354⟩,⟨(R u90 Z1316 90),Z5698,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 (R Z2266 u42 42) 44),Z6264,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3099,Z6893,Z3099,Z3099⟩⟩,⟨⟨Z562,Z4919,Z562,Z562⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5857,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6490,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3238 63),Z7045,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R (R Z5087 u22 22) u86 86),Z719,Z719⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6028 u68 68),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u49 Z2707 49),Z6623,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3393,Z7186,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3670,Z7476,(R u1 Z200 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5396 u22 22) u86 86),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u104 Z2073 104),Z6163,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2940 113),(R Z6815 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,Z7710,(R u1 Z415 1)⟩,⟨(R u90 Z1332 90),Z5750,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2348,Z6318,Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z6923,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4964,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1482,Z5915,Z1482,Z1482⟩,⟨(R u113 Z2572 113),Z6534,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),Z7095,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5152,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1800,Z6056,Z1800,Z1800⟩,⟨Z2755,Z6695,Z2755,Z2755⟩,⟨Z3458,Z7235,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z7268,Z35⟩,⟨(R u79 Z786 79),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1850 104),Z6090,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2837 127),(R Z6723 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3735,Z7609,(R u38 Z262 38)⟩,⟨(R u88 Z1158 88),(R (R Z5436 u42 42) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6203,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3002,(R Z6839 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4789 u22 22) u86 86),Z7766,(R (R Z482 u26 26) u42 42)⟩,⟨Z1381,(R (R Z5818 u42 42) u106 106),Z1381,Z1381⟩,⟨(R (R Z2399 u102 102) u106 106),Z6436,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3202,Z6989,Z3202,Z3202⟩⟩,⟨⟨Z676,Z5016,Z676,Z676⟩,⟨(R u90 Z1533 90),(R Z5983 u68 68),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),Z6568,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3296 127),Z7120,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z7343,(R u65 Z71 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z5355 u22 22) u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6117,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6748 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,Z7644,(R u15 Z318 15)⟩,⟨Z1248,(R (R Z5610 u42 42) u106 106),Z1248,Z1248⟩,⟨(R u44 Z2248 44),Z6234,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3068,(R Z6879 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4887 u42 42) u106 106),Z7817,(R u15 Z524 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5842 u42 42) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),Z6460,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3222,Z7024,Z3222,Z3222⟩⟩,⟨⟨Z705,Z5050,Z705,Z705⟩,⟨Z1606,(R Z6014 u68 68),Z1606,Z1606⟩,⟨(R u84 Z2683 84),Z6598,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3639,Z7413,Z146⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2002 u40 40),Z6139,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6777 u68 68),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3843,Z7685,(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1320 90),(R (R Z5710 u42 42) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2319,Z6282,Z2319,Z2319⟩,⟨Z3115,Z6904,Z3115,Z3115⟩⟩,⟨⟨Z576,(R (R Z4940 u22 22) u86 86),Z576,Z576⟩,⟨(R u84 Z1438 84),Z5865,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2544 49),Z6499,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3247 63),Z7056,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,Z5125,Z723,Z723⟩,⟨(R (R Z1761 u97 97) u102 102),Z6034,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2724,Z6660,Z2724,Z2724⟩,⟨Z3399,Z7219,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3680,Z7577,(R u1 Z213 1)⟩,⟨Z1063,(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),Z1063,Z1063⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6170,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6819 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3882,Z7728,(R u1 Z424 1)⟩,⟨(R u90 Z1336 90),Z5763,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u38 Z2356 38),Z6339,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3163 127),Z6943,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4987,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,(R Z5956 u68 68),Z1495,Z1495⟩,⟨(R u113 Z2576 113),Z6539,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3264,Z7101,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),Z5168,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u97 97),Z6062,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2775 u22 22),Z6703,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3464,Z7239,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7246,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R (R Z5177 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 Z1820 44),Z6068,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6710,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,Z7589,(R u65 Z227 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5407 u22 22) u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨Z2961,(R Z6826 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z4733,Z7738,(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5771 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2364,Z6409,Z2364,Z2364⟩,⟨Z3177,Z6972,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z5001,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R Z5963 u68 68),Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6554,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3269 63),Z7107,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,Z7281,(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R (R Z5340 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1874 38),Z6096,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2849 127),(R Z6731 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3758,Z7627,(R Z295 u102 102)⟩,⟨Z1181,Z5463,Z1181,Z1181⟩,⟨(R u44 Z2193 44),Z6218,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3025 63),(R Z6847 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4795 u22 22) u86 86),Z7784,(R u90 Z488 90)⟩,⟨Z1389,Z5823,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6443,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,Z6997,Z3211,Z3211⟩⟩,⟨⟨Z688,(R (R Z5029 u42 42) u106 106),Z688,Z688⟩,⟨(R u90 Z1545 90),(R Z5991 u68 68),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2655,Z6579,Z2655,Z2655⟩,⟨Z3316,Z7128,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7353,(R u1 Z91 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5362 u22 22) u86 86),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u38 Z1931 38),Z6123,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u104 Z2891 104),(R Z6754 u68 68),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3811,Z7657,(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),Z5650,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2259 44),Z6250,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3083 44),Z6884,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4909,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,(R (R Z5847 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6472,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3227,Z7036,Z3227,Z3227⟩⟩,⟨⟨Z711,(R (R Z5076 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1631 u24 24),(R Z6019 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2690,Z6614,Z2690,Z2690⟩,⟨Z3366,Z7169,Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z163,Z3647,Z7441,Z163⟩,⟨(R u84 Z1011 84),(R (R Z5380 u22 22) u86 86),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2010 104),Z6154,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2920 49),(R Z6790 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3854,Z7695,(R u104 Z394 104)⟩,⟨(R u90 Z1325 90),Z5726,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2330,Z6302,Z2330,Z2330⟩,⟨(R Z3122 u108 108),Z6909,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4946 u22 22) u86 86),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1453,Z5872,Z1453,Z1453⟩,⟨(R u49 Z2549 49),Z6520,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3252 127),Z7067,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5141 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1787 u33 33),Z6042,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2738 113),Z6667,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3418,Z7226,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7253,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z5190,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z1827 44),Z6078,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2806,(R Z6714 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3704,Z7595,(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5411 u22 22) u86 86),Z1129,Z1129⟩,⟨(R (R Z2105 u33 33) u42 42),Z6194,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6830 u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4747,Z7745,(R u65 Z449 65)⟩,⟨Z1351,Z5775,Z1351,Z1351⟩,⟨Z2378,Z6414,Z2378,Z2378⟩,⟨Z3194,Z6980,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z5008,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5968 u68 68),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3273 63),Z7112,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,Z7291,(R u1 Z44 1)⟩,⟨Z864,(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106),Z864,Z864⟩,⟨Z1887,Z6102,Z1887,Z1887⟩,⟨Z2859,(R Z6737 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3763,Z7632,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R (R Z5591 u42 42) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2235,Z6223,Z2235,Z2235⟩,⟨(R u127 Z3050 127),(R Z6855 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4852 u42 42) u106 106),Z7794,(R u90 Z499 90)⟩,⟨Z1400,Z5829,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6447,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,Z7006,Z3215,Z3215⟩⟩,⟨⟨Z692,(R (R Z5038 u42 42) u106 106),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5996 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u20 20),Z6589,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3320,Z7135,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z7368,(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R (R Z5367 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u38 Z1941 38),Z6130,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u104 Z2897 104),(R Z6761 u68 68),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,Z7664,(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),(R (R Z5680 u42 42) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6256,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u44 Z3088 44),Z6890,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4915,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5852 u42 42) u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2530 113),Z6484,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),Z7042,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z716,(R (R Z5082 u22 22) u86 86),Z716,Z716⟩,⟨(R u88 Z1650 88),(R Z6024 u68 68),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2694,Z6619,Z2694,Z2694⟩,⟨Z3378,Z7175,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3663,Z7452,(R Z167 u20 20)⟩,⟨Z1037,(R (R Z5392 u22 22) u86 86),Z1037,Z1037⟩,⟨(R u104 Z2063 104),Z6159,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2929 49),(R Z6810 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,Z7703,(R u1 Z408 1)⟩,⟨(R u90 Z1329 90),(R (R Z5737 u42 42) u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2344,Z6314,Z2344,Z2344⟩,⟨(R u63 Z3139 63),Z6916,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4951 u22 22) u86 86),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1471,Z5887,Z1471,Z1471⟩,⟨(R u113 Z2569 113),Z6528,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3256 127),Z7073,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5149,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,Z6052,Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6690,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3452,Z7230,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7262,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R (R Z5316 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,Z6087,Z1834,Z1834⟩,⟨(R u63 Z2824 63),(R Z6720 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3729,Z7602,(R u38 Z251 38)⟩,⟨(R Z1153 u24 24),(R (R Z5415 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2125,Z6199,Z2125,Z2125⟩,⟨Z2992,(R Z6836 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z459,(R (R Z4786 u22 22) u86 86),Z7757,Z459⟩,⟨Z1366,Z5784,Z1366,Z1366⟩,⟨(R (R Z2396 u102 102) u106 106),Z6420,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3198,Z6984,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),Z5013,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1529,(R Z5979 u68 68),Z1529,Z1529⟩,⟨(R u113 Z2624 113),Z6564,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3293 127),Z7117,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7331,(R u65 Z68 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5351 u22 22) u86 86),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨Z1913,Z6108,Z1913,Z1913⟩,⟨(R Z2881 u24 24),(R Z6745 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,Z7641,(R u15 Z309 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5604,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2240 u108 108),Z6228,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6872 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4877,Z7813,(R u15 Z517 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5838 u42 42) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u104 Z2494 104),Z6456,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3219,Z7013,Z3219,Z3219⟩⟩,⟨⟨Z702,Z5045,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6006 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,Z6594,Z2678,Z2678⟩,⟨Z3327,Z7144,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,Z7392,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5371 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6135,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6769 u68 68),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z364,Z3831,Z7682,Z364⟩,⟨(R u90 Z1317 90),Z5701,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2267 44),Z6270,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3106,Z6898,Z3106,Z3106⟩⟩,⟨⟨Z565,Z4920,Z565,Z565⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5858,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2541,Z6491,Z2541,Z2541⟩,⟨(R u63 Z3239 63),Z7050,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,Z5101,Z720,Z720⟩,⟨Z1754,Z6030,Z1754,Z1754⟩,⟨(R u49 Z2713 49),Z6624,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3394,Z7215,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3672,Z7483,(R u1 Z201 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u104 Z2074 104),Z6164,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2943 113),(R Z6816 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,Z7719,(R u1 Z420 1)⟩,⟨(R u90 Z1333 90),Z5752,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u38 Z2350 38),Z6319,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3153 127),Z6930,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4979,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1490,Z5918,Z1490,Z1490⟩,⟨(R u113 Z2573 113),Z6535,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),Z7097,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5153,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,Z6058,Z1808,Z1808⟩,⟨(R u38 Z2756 38),Z6696,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3460,Z7236,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3525,Z7269,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R (R Z5321 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1856 104),Z6091,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2840 127),(R Z6727 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3739,Z7611,(R Z268 u22 22)⟩,⟨(R u88 Z1159 88),Z5441,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6204,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u90 Z3004 90),(R Z6840 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4791 u22 22) u86 86),Z7767,(R (R Z483 u26 26) u42 42)⟩,⟨Z1382,(R (R Z5819 u42 42) u106 106),Z1382,Z1382⟩,⟨(R (R Z2400 u102 102) u106 106),Z6437,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3203,Z6990,Z3203,Z3203⟩⟩,⟨⟨Z677,Z5017,Z677,Z677⟩,⟨Z1536,(R Z5984 u68 68),Z1536,Z1536⟩,⟨(R u113 Z2635 113),Z6570,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3297 127),Z7122,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3591,Z7344,(R Z87 u68 68)⟩,⟨Z917,(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106),Z917,Z917⟩,⟨(R (R Z1922 u97 97) u102 102),Z6118,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6749 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3797,Z7648,(R u15 Z320 15)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5615,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u44 Z2249 44),Z6242,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3071,(R Z6880 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),Z4890,Z7840,(R u15 Z525 15)⟩,⟨(R u90 Z1421 90),(R (R Z5843 u42 42) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2511 49),Z6462,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3223,Z7031,Z3223,Z3223⟩⟩,⟨⟨Z706,Z5051,Z706,Z706⟩,⟨(R Z1627 u24 24),(R Z6015 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2684,Z6599,Z2684,Z2684⟩,⟨Z3353,Z7151,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z150,Z3641,Z7422,Z150⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5376 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2004 104),Z6140,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6778 u68 68),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3845,Z7687,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1321 90),Z5711,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2326,Z6288,Z2326,Z2326⟩,⟨(R Z3118 u108 108),Z6905,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z579,(R (R Z4941 u22 22) u86 86),Z579,Z579⟩,⟨Z1439,Z5868,Z1439,Z1439⟩,⟨(R u49 Z2545 49),Z6503,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3248 127),Z7058,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5131 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6035,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2727 113),Z6662,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3403,Z7221,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z218,Z3682,Z7584,Z218⟩,⟨Z1064,(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106),Z1064,Z1064⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6172,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6820 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3883,Z7730,(R u1 Z426 1)⟩,⟨(R u90 Z1337 90),Z5764,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u38 Z2357 38),Z6343,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3164 127),Z6961,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4988,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R Z5958 u68 68),Z1496,Z1496⟩,⟨(R u113 Z2577 113),Z6540,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3265 63),Z7103,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5172 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u97 97),Z6063,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2781,Z6704,Z2781,Z2781⟩,⟨Z3465,Z7240,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37878 ok37878)
