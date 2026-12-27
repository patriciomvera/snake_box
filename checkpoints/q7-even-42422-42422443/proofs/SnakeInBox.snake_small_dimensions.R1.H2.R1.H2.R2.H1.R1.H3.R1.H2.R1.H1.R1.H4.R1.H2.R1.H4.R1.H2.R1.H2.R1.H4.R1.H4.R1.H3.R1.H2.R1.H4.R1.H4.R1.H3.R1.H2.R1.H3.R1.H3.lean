import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s21036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117010368419266646) (lf 57349) (lf 57349)) (node (lf 1089973376620322978) (lf 117654187360342) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 13060808272824844976194) (lf 882780299661443080) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3211559) (lf 9003056054142271029322) (lf 3211559) (lf 3211559))) (node (node (lf 2885787659) (lf 113263120072720) (lf 2885787659) (lf 2885787659)) (node (lf 4094124061) (lf 1098955282677751820) (lf 4094124061) (lf 4094124061)) (node (lf 8255283307) (lf 7748398204264028389396) (lf 8255283307) (lf 8255283307)) (lf 3318163)) (node (node (lf 14429659287) (lf 927825094444171288) (lf 14429659287) (lf 14429659287)) (node (lf 1044945627757707400) (lf 936853737799548978) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121147447) (lf 7305793449980110340134) (lf 8121147447) (lf 8121147447)) (lf 102265520603152)) (node (node (lf 2214830097) (lf 837769590544482358) (lf 2214830097) (lf 2214830097)) (node (lf 63227757748243) (lf 1062972120894373958) (lf 63227757748243) (lf 63227757748243)) (node (lf 2105583) (lf 846777890921480248) (lf 2105583) (lf 2105583)) (lf 10939662382))) (node (node (node (lf 1335443) (lf 13087244384) (lf 1335443) (lf 1335443)) (node (lf 958485) (lf 14965997631) (lf 958485) (lf 958485)) (node (lf 7315726437) (lf 7674512144379207122956) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 15944059559941) (lf 8322285584) (lf 15944059559941) (lf 15944059559941)) (node (lf 11806492703664705601592) (lf 936830092729516052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930661) (lf 8560117993903508357140) (lf 68727060930661) (lf 68727060930661)) (lf 3228009)) (node (node (lf 48932092846089) (lf 13422149660) (lf 48932092846089) (lf 48932092846089)) (node (lf 14027415693) (lf 105015709204536) (lf 14027415693) (lf 14027415693)) (node (lf 66528306077785) (lf 7231952432688632627242) (lf 66528306077785) (lf 66528306077785)) (lf 136352529055760)) (node (node (lf 56628540203047) (lf 1116994970222854202) (lf 56628540203047) (lf 56628540203047)) (node (lf 2007237) (lf 1098992671106433104) (lf 2007237) (lf 2007237)) (node (lf 8658067521) (lf 909828285704781880) (lf 8658067521) (lf 8658067521)) (lf 1116992774085738550))) (node (node (node (lf 13221666949) (lf 83570400100368) (lf 13221666949) (lf 13221666949)) (node (lf 1515577) (lf 1004413776705437704) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 7748461250260765179916) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 18143082815497) (lf 963853888912736280) (lf 18143082815497) (lf 18143082815497)) (node (lf 1459221259480481796) (lf 1004406082137194534) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242088) (lf 8707745989688981749780) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3252619)) (node (node (lf 3959660571) (lf 136352864600092) (lf 3959660571) (lf 3959660571)) (node (lf 1695823) (lf 122608163684412) (lf 1695823) (lf 1695823)) (node (lf 136905641238713) (lf 6936804531906789441586) (lf 136905641238713) (lf 136905641238713)) (lf 89620399128600)) (node (node (lf 15637880969) (lf 1117010363385823296) (lf 15637880969) (lf 15637880969)) (node (lf 1108007568553951382) (lf 1099005867393450088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 8560172059089269456956) (lf 3178761) (lf 3178761)) (lf 117658683621440))) (node (node (node (lf 13356032135) (lf 6040174608) (lf 13356032135) (lf 13356032135)) (node (lf 1531963) (lf 1004403881369075724) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 9003056020057410568204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490127)) (node (node (lf 7748434236364146507923) (lf 83569326686232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466157489772093634) (lf 1004410480452206634) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577880243) (lf 9003056024455457079316) (lf 16577880243) (lf 16577880243)) (lf 3506559)) (node (node (lf 86441664369572614215221262) (lf 6040322094) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8191291231262545068174) (lf 122608700555332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329366077) (lf 882803389405626418) (lf 68727329366077) (lf 68727329366077)) (lf 10939482140)) (node (node (lf 1941645) (lf 136352864600154) (lf 1941645) (lf 1941645)) (node (lf 1826911) (lf 7231889363602151653384) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 891820484265033796) (lf 3375389) (lf 3375389)) (lf 13423108208)))) (node (node (node (node (lf 155655) (lf 13087015002) (lf 155655) (lf 155655)) (node (lf 466995) (lf 1117010363386036310) (lf 466995) (lf 466995)) (node (lf 1876163) (lf 936823495189987336) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 1062977062656868440) (lf 3162411) (lf 3162411))) (node (node (lf 9597722763) (lf 13422690320) (lf 9597722763) (lf 9597722763)) (node (lf 8389140541) (lf 1004396185324437524) (lf 8389140541) (lf 8389140541)) (node (lf 8255266891) (lf 7231925398996240449556) (lf 8255266891) (lf 8255266891)) (lf 3473761)) (node (node (lf 14429642887) (lf 83569326899224) (lf 14429642887) (lf 14429642887)) (node (lf 58829979639883) (lf 1062954527366152242) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130791) (lf 8707745999584586399782) (lf 16712130791) (lf 16712130791)) (lf 13423370256)) (node (node (lf 4362346521) (lf 100062001102902) (lf 4362346521) (lf 4362346521)) (node (lf 12470512451469747699730) (lf 1044946177043005514) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056431) (lf 7305793459875714990136) (lf 2056431) (lf 2056431)) (lf 837769597188259894))) (node (node (node (lf 1409359877) (lf 13087244400) (lf 1409359877) (lf 1409359877)) (node (lf 65424633258023) (lf 1004384089891045384) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852630117) (lf 9002677717688710758412) (lf 7852630117) (lf 7852630117)) (lf 3506491)) (node (node (lf 1155211) (lf 819738698689249304) (lf 1155211) (lf 1155211)) (node (lf 1597507) (lf 122605479329812) (lf 1597507) (lf 1597507)) (node (lf 1941733) (lf 7305757411287486660628) (lf 1941733) (lf 1941733)) (lf 3178861)) (node (node (lf 101715094462613) (lf 100059853537308) (lf 101715094462613) (lf 101715094462613)) (node (lf 1941707) (lf 1062972119954849848) (lf 1941707) (lf 1941707)) (node (lf 70926621024313) (lf 9002839863767970807850) (lf 70926621024313) (lf 70926621024313)) (lf 107212584632344)) (node (node (lf 12282290311) (lf 109963646042170) (lf 12282290311) (lf 12282290311)) (node (lf 134154513055892) (lf 1099000918718709842) (lf 134154513055892) (lf 134154513055892)) (node (lf 8657969249) (lf 936849883469054008) (lf 8657969249) (lf 8657969249)) (lf 102265520652346))) (node (node (node (lf 4764803079) (lf 102258473926672) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558553) (lf 1044940126038065160) (lf 35737953558553) (lf 35737953558553)) (node (lf 7449927719) (lf 7231970430594467725324) (lf 7449927719) (lf 7449927719)) (lf 3211591)) (node (node (lf 1204243) (lf 819738699360550936) (lf 1204243) (lf 1204243)) (node (lf 1876165) (lf 1004417077253636134) (lf 1876165) (lf 1876165)) (node (lf 13577380161132188991568) (lf 891794095985967124) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3539321)) (node (node (lf 12550627475) (lf 117654187327516) (lf 12550627475) (lf 12550627475)) (node (lf 61028331806791) (lf 1098981670956818492) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153058410315186360) (lf 7748461271151486107698) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 89620399226904)) (node (node (lf 1342130966160039946) (lf 136347495825472) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 53332287348761) (lf 7231754255613330292744) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 7674737350748855124028) (lf 3326217) (lf 3326217)) (lf 10939531328))) (node (node (node (lf 9739988966106397196292) (lf 8321875984) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94905178124558541550600218) (lf 1004410478438940684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860044900) (lf 6936723450620822208532) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342673)) (node (node (lf 10182728842672787832836) (lf 927851484602286104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8486466157489704943750) (lf 1098983323848310826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007157) (lf 6789203551122010554406) (lf 2007157) (lf 2007157)) (lf 113260637044803)) (node (node (lf 1564833) (lf 8322023470) (lf 1564833) (lf 1564833)) (node (lf 1712209) (lf 1062972120760156228) (lf 1712209) (lf 1712209)) (node (lf 14020102025498824900668) (lf 9002920932959310135346) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 10939662364)) (node (node (lf 11142328850567594852390) (lf 136352864600176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 778319) (lf 7231925392399170682888) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 8707800059272789360708) (lf 3522845) (lf 3522845)) (lf 13423370364)))) (node (node (node (node (lf 1138821) (lf 136352529055834) (lf 1138821) (lf 1138821)) (node (lf 958515) (lf 136347495825504) (lf 958515) (lf 958515)) (node (lf 1892547) (lf 9003056017858387312648) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 11476787339) (lf 113256140750864) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 1004406080929234964) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 801722103438393364) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 48929945346069) (lf 83570400690200) (lf 48929945346069) (lf 48929945346069)) (node (lf 12175328513094792527882) (lf 846777891391242296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880247) (lf 1098969576328855590) (lf 16577880247) (lf 16577880247)) (lf 117660831105040)) (node (node (lf 6510092321) (lf 1117002670965456950) (lf 6510092321) (lf 6510092321)) (node (lf 16309182611) (lf 1099000918181838922) (lf 16309182611) (lf 16309182611)) (node (lf 2023615) (lf 882806687940509752) (lf 2023615) (lf 2023615)) (lf 109964250497078))) (node (node (node (lf 106501) (lf 83565970915344) (lf 106501) (lf 106501)) (node (lf 101717107957911) (lf 1004403881100640264) (lf 101717107957911) (lf 101717107957911)) (node (lf 958565) (lf 6789203536828359393292) (lf 958565) (lf 958565)) (lf 3440961)) (node (node (lf 5301739535) (lf 963853888912588824) (lf 5301739535) (lf 5301739535)) (node (lf 680003) (lf 1062972117538930708) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 8560136008302017871892) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 6789122479188201341064) (lf 102262903357468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14027366541) (lf 882810542942093372) (lf 14027366541) (lf 14027366541)) (node (lf 113643749955258445950812216) (lf 7748515309948968140842) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107212584779800)) (node (node (lf 1368201) (lf 13422559296) (lf 1368201) (lf 1368201)) (node (lf 48934106587159) (lf 134153237332056) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162371) (lf 1098979471933505592) (lf 3162371) (lf 3162371)) (lf 107214866743354))) (node (node (node (lf 4764917767) (lf 7516422160) (lf 4764917767) (lf 4764917767)) (node (lf 8120705081) (lf 1098983321566609416) (lf 8120705081) (lf 8120705081)) (node (lf 16040927463) (lf 882782498684698636) (lf 16040927463) (lf 16040927463)) (lf 3162443)) (node (node (lf 5570256915) (lf 819738701508034584) (lf 5570256915) (lf 5570256915)) (node (lf 12027736550504854511682) (lf 1062972118746890278) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986896947) (lf 936830092259754004) (lf 7986896947) (lf 7986896947)) (lf 3391869)) (node (node (lf 33537050976269) (lf 136347764326428) (lf 33537050976269) (lf 33537050976269)) (node (lf 100949364644900102929465358) (lf 909834889686761540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615707) (lf 9002839868166017318962) (lf 8389615707) (lf 8389615707)) (lf 100066497314844)) (node (node (lf 1053944578863022218) (lf 113263120220238) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1549291054346977304) (lf 6789068426640514777096) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3326221) (lf 7748569363040101335100) (lf 3326221) (lf 3326221)) (lf 136350381572160))) (node (node (node (lf 1188963496839159812) (lf 1116992771199516688) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7010609527555859234970) (lf 936853735249412108) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1621361844068098148) (lf 747678907909849108) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3490135)) (node (node (lf 1237015) (lf 109961364242456) (lf 1237015) (lf 1237015)) (node (lf 128107132035271) (lf 846774592856358962) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389566565) (lf 6936804525309719674918) (lf 8389566565) (lf 8389566565)) (lf 89620398407696)) (node (node (lf 1826971) (lf 1117010363385823278) (lf 1826971) (lf 1826971)) (node (lf 62128917192721) (lf 1004413780866187334) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007679) (lf 1098976173398622258) (lf 1007679) (lf 1007679)) (lf 10939760668)) (node (node (lf 3959873587) (lf 963883577471844430) (lf 3959873587) (lf 3959873587)) (node (lf 12987084341976450596896) (lf 7674674271766769500168) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490079) (lf 1044942872669519940) (lf 3490079) (lf 3490079)) (lf 113260637323342)))) (node (node (node (node (lf 1138823) (lf 13087146080) (lf 1138823) (lf 1138823)) (node (lf 958521) (lf 122606687084582) (lf 958521) (lf 958521)) (node (lf 1990851) (lf 6789068428839538032652) (lf 1990851) (lf 1990851)) (lf 3391797)) (node (node (lf 13624500363) (lf 117655261069328) (lf 13624500363) (lf 13624500363)) (node (lf 516143) (lf 891817739512496148) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 6936804515414115024916) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 48929945329673) (lf 83571206127640) (lf 48929945329673) (lf 48929945329673)) (node (lf 1053955576127045770) (lf 1004411580903374904) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2039929) (lf 6936777505910978658346) (lf 2039929) (lf 2039929)) (lf 13087014928)) (node (node (lf 1466531) (lf 1116992771199860790) (lf 1466531) (lf 1466531)) (node (lf 1728661) (lf 1044957723055947856) (lf 1728661) (lf 1728661)) (node (lf 2105473) (lf 7453376419664914595896) (lf 2105473) (lf 2105473)) (lf 100066497658934))) (node (node (node (lf 565253) (lf 927825091356721168) (lf 565253) (lf 565253)) (node (lf 9076653869361651925158) (lf 1004410478170505224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241477) (lf 8560090967907697573900) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 13892706443) (lf 83571205439512) (lf 13892706443) (lf 13892706443)) (node (lf 1728707) (lf 860285396503117862) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 7674728321559367811092) (lf 62129856946281) (lf 62129856946281)) (lf 3482023)) (node (node (lf 828750302635278472) (lf 8322023452) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1613965) (lf 1004411581171810364) (lf 1613965) (lf 1613965)) (node (lf 136905775554793) (lf 9002947950159027896362) (lf 136905775554793) (lf 136905775554793)) (lf 963877532842246168)) (node (node (lf 15637733513) (lf 113256140750912) (lf 15637733513) (lf 15637733513)) (node (lf 65426781003799) (lf 1062977062656868447) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293443) (lf 7305793462074738245692) (lf 3293443) (lf 3293443)) (lf 13423108160))) (node (node (node (lf 11208302727) (lf 4295344144) (lf 11208302727) (lf 11208302727)) (node (lf 16711622839) (lf 1004384090159480844) (lf 16711622839) (lf 16711622839)) (node (lf 16040911015) (lf 9002947933666353479692) (lf 16040911015) (lf 16040911015)) (lf 3342667)) (node (node (lf 12013707411) (lf 837753101896597528) (lf 12013707411) (lf 12013707411)) (node (lf 118211393167559) (lf 860285396771553322) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577896691) (lf 1044916484390453268) (lf 16577896691) (lf 16577896691)) (lf 3359103)) (node (node (lf 221199) (lf 102261024309294) (lf 221199) (lf 221199)) (node (lf 114912858267791) (lf 936856481008582724) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315707) (lf 8560136024794692288562) (lf 16846315707) (lf 16846315707)) (lf 13423108124)) (node (node (lf 15906349227) (lf 1117010368754810966) (lf 15906349227) (lf 15906349227)) (node (lf 50033349713947) (lf 8559955857719852957704) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 9002956967253887303740) (lf 3277077) (lf 3277077)) (lf 117661167542358))) (node (node (node (lf 13490004101) (lf 113254932676624) (lf 13490004101) (lf 13490004101)) (node (lf 1548349) (lf 1044957718492545036) (lf 1548349) (lf 1548349)) (node (lf 16712016101) (lf 6789167512429386874900) (lf 16712016101) (lf 16712016101)) (lf 3342681)) (node (node (lf 5838921751) (lf 927825092162469912) (lf 5838921751) (lf 5838921751)) (node (lf 114912455598217) (lf 1004410480989077554) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355885498596) (lf 7231970444888118886438) (lf 136355885498596) (lf 136355885498596)) (lf 10939121680)) (node (node (lf 1564815) (lf 136347495694382) (lf 1564815) (lf 1564815)) (node (lf 14027440328) (lf 1044943978019749958) (lf 14027440328) (lf 14027440328)) (node (lf 909375) (lf 7231970454783723536440) (lf 909375) (lf 909375)) (lf 13423370286)) (node (node (lf 7717937171) (lf 1117005965339394126) (lf 7717937171) (lf 7717937171)) (node (lf 827459) (lf 846751502642413576) (lf 827459) (lf 827459)) (node (lf 3227941) (lf 9003074065242245660740) (lf 3227941) (lf 3227941)) (lf 117660831187030))))) (node (node (node (node (node (lf 90117) (lf 117658683932758) (lf 90117) (lf 90117)) (node (lf 1089971177395601554) (lf 1117010363385856086) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 8707745983091911983112) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 1098992666073038928) (lf 3227943) (lf 3227943))) (node (node (lf 5033271307) (lf 117661166649360) (lf 5033271307) (lf 5033271307)) (node (lf 8389107771) (lf 1099000914021089292) (lf 8389107771) (lf 8389107771)) (node (lf 7315742795) (lf 8560054943508725055508) (lf 7315742795) (lf 7315742795)) (lf 3375457)) (node (node (lf 12282159251) (lf 963853889584152600) (lf 12282159251) (lf 12282159251)) (node (lf 1044949476249747592) (lf 1004418177570586674) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986896951) (lf 7453367402570055188518) (lf 7986896951) (lf 7986896951)) (lf 10939269136)) (node (node (lf 4362346525) (lf 109963377115190) (lf 4362346525) (lf 4362346525)) (node (lf 63228026183699) (lf 1099000917913403462) (lf 63228026183699) (lf 63228026183699)) (node (lf 2105567) (lf 8560136028093227171896) (lf 2105567) (lf 2105567)) (lf 13087146030))) (node (node (node (lf 1597587) (lf 136350381572208) (lf 1597587) (lf 1597587)) (node (lf 11363716799950966112276) (lf 127558314950719) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7852597349) (lf 7748299120674179547148) (lf 7852597349) (lf 7852597349)) (lf 3506487)) (node (node (lf 9887580933094851559428) (lf 136347495825424) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96718788228421268288241696) (lf 1004417076045676564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639371844329750628) (lf 8707691946493453205524) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3260777)) (node (node (lf 84628054252200188107210772) (lf 6442827804) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663173) (lf 122607895248952) (lf 1663173) (lf 1663173)) (node (lf 66528306077753) (lf 7305739408983605051434) (lf 66528306077753) (lf 66528306077753)) (lf 10939760656)) (node (node (lf 1324114369164197927) (lf 102262903406650) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1613973) (lf 1098992666073096272) (lf 1613973) (lf 1613973)) (node (lf 8658034801) (lf 8560199078488010473528) (lf 8658034801) (lf 8658034801)) (lf 1116999922186387510))) (node (node (node (lf 882786900221427845) (lf 1116976278524854288) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 4362543159) (lf 936853734980976648) (lf 4362543159) (lf 4362543159)) (node (lf 7047274567) (lf 828739303156154380) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 44531361882121) (lf 83569326538776) (lf 44531361882121) (lf 44531361882121)) (node (lf 1459221259480481796) (lf 1004410480183771174) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577312605488510992464) (lf 9002893894868871446548) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408249)) (node (node (lf 6107144219) (lf 13422788636) (lf 6107144219) (lf 6107144219)) (node (lf 44535523139655) (lf 1044940129527726140) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153058410315284712) (lf 7231952437086679138354) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 107212585173016)) (node (node (lf 127555698213000) (lf 7516979264) (lf 127555698213000) (lf 127555698213000)) (node (lf 1108007568553853078) (lf 1099008064269221996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 8707746011679214305340) (lf 3211529) (lf 3211529)) (lf 117660831105088))) (node (node (node (lf 7305658333200028598407) (lf 6442827792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439015923739) (lf 1004406080392364044) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 6272640663966070390804) (lf 1908841) (lf 1908841)) (lf 3539279)) (node (node (lf 1220629) (lf 83570400428056) (lf 1220629) (lf 1220629)) (node (lf 7896134315035445444742) (lf 1004411579963850794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846315731) (lf 9003074038853966594068) (lf 16846315731) (lf 16846315731)) (lf 3539327)) (node (node (lf 1319067) (lf 6442975278) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125297806) (lf 1044942878508122180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 114852675792889672658419772) (lf 8560172053591711318066) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 13086965788)) (node (node (lf 129754989936780) (lf 13422690400) (lf 129754989936780) (lf 129754989936780)) (node (lf 794719) (lf 9002776794681489833992) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 9002902928456405270596) (lf 3391773) (lf 3391773)) (lf 13423370352)))) (node (node (node (node (lf 548871) (lf 10939662426) (lf 548871) (lf 548871)) (node (lf 3825623061) (lf 117656066588758) (lf 3825623061) (lf 3825623061)) (node (lf 1876131) (lf 9002947931467330224136) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 1099005860212703320) (lf 3244331) (lf 3244331))) (node (node (lf 10403029131) (lf 136352864600080) (lf 10403029131) (lf 10403029131)) (node (lf 68723839311901) (lf 1004400583371014164) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 7305712375291212873748) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 14429905047) (lf 83570400641048) (lf 14429905047) (lf 14429905047)) (node (lf 50033081278475) (lf 1098976173398417458) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130775) (lf 9002893904764476096550) (lf 16712130775) (lf 16712130775)) (lf 113260637044752)) (node (node (lf 6509830169) (lf 100063074844726) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668770955282) (lf 1044957722653294666) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056415) (lf 7453367412465659838520) (lf 2056415) (lf 2056415)) (lf 100066497396790))) (node (node (node (lf 73733) (lf 136350381604984) (lf 73733) (lf 73733)) (node (lf 65424633159703) (lf 1004393985495842824) (lf 65424633159703) (lf 65424633159703)) (node (lf 7315693637) (lf 7231871351402665394188) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 1171471) (lf 837753097467166744) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 1044940126843371540) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 7453331363877431509012) (lf 1957999) (lf 1957999)) (lf 3195245)) (node (node (lf 88520954912905) (lf 102258876825628) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663117) (lf 1098983324787834936) (lf 1663117) (lf 1663117)) (node (lf 66527500640313) (lf 9002857878166480322602) (lf 66527500640313) (lf 66527500640313)) (lf 819744752580083736)) (node (node (lf 15503646887) (lf 102262903668794) (lf 15503646887) (lf 15503646887)) (node (lf 1761367) (lf 127558314950744) (lf 1761367) (lf 1761367)) (node (lf 8657969217) (lf 8707800052675719594040) (lf 8657969217) (lf 8657969217)) (lf 963872585778118714))) (node (node (node (lf 2617368583) (lf 4295196688) (lf 2617368583) (lf 2617368583)) (node (lf 66524816023607) (lf 1044957718224109576) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986798663) (lf 7305757406889440149516) (lf 7986798663) (lf 7986798663)) (lf 3260743)) (node (node (lf 3422724115) (lf 900819991233216536) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 1004418176765280294) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 8560181044298291658772) (lf 7852679251) (lf 7852679251)) (lf 3187075)) (node (node (lf 12550627467) (lf 6443188252) (lf 12550627467) (lf 12550627467)) (node (lf 61028197556295) (lf 1099000917242314812) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153058410180968632) (lf 828760193877082162) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 83571205759000)) (node (node (lf 1342130966965346314) (lf 136347764326464) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 66526426882073) (lf 9002641686692668473352) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 7748524327043827548220) (lf 3178765) (lf 3178765)) (lf 13087014976))) (node (node (node (lf 1188959098322862084) (lf 100059853537296) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103916399648939) (lf 891817738975625228) (lf 103916399648939) (lf 103916399648939)) (node (lf 1621357445551800420) (lf 7231871355800711905300) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3162451)) (node (node (lf 10268876947) (lf 963880281621315608) (lf 10268876947) (lf 10268876947)) (node (lf 114912455614661) (lf 860288695843356722) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121131123) (lf 6936777503711955402790) (lf 8121131123) (lf 8121131123)) (lf 10939482179)) (node (node (lf 1826977) (lf 13422559278) (lf 1826977) (lf 1826977)) (node (lf 62128917192783) (lf 1098986074036666436) (lf 62128917192783) (lf 62128917192783)) (node (lf 1056887) (lf 9002947954557074407474) (lf 1056887) (lf 1056887)) (lf 13087146012)) (node (node (lf 11142328850567594852366) (lf 13422788720) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827031) (lf 801715506368626696) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 9002947964452679057476) (lf 3359007) (lf 3359007)) (lf 963883583041880142)))) (node (node (node (node (lf 1204357) (lf 10939760730) (lf 1204357) (lf 1204357)) (node (lf 7852154901) (lf 8322416736) (lf 7852154901) (lf 7852154901)) (node (lf 1892515) (lf 9003074032256896827400) (lf 1892515) (lf 1892515)) (lf 3457327)) (node (node (lf 13624270987) (lf 1117005965339246608) (lf 13624270987) (lf 13624270987)) (node (lf 532543) (lf 882810540257738772) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 8560090972305744085012) (lf 16040943787) (lf 16040943787)) (lf 3195235)) (node (node (lf 31337759301641) (lf 1116976278525444120) (lf 31337759301641) (lf 31337759301641)) (node (lf 12175328519691862294538) (lf 1004406083345154104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781975) (lf 9003056034351061729318) (lf 16577781975) (lf 16577781975)) (lf 10939482128)) (node (node (lf 1319064) (lf 927841585239539766) (lf 1319064) (lf 1319064)) (node (lf 1089988771729391762) (lf 945870277333106768) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1958111) (lf 8560172056890246201400) (lf 1958111) (lf 1958111)) (lf 963877534855512118))) (node (node (node (lf 4630618117) (lf 819738698689216528) (lf 4630618117) (lf 4630618117)) (node (lf 135802102669491) (lf 1004406080123928584) (lf 135802102669491) (lf 135802102669491)) (node (lf 827461) (lf 6936777489418304241676) (lf 827461) (lf 827461)) (lf 3473729)) (node (node (lf 5301723147) (lf 83569326391320) (lf 5301723147) (lf 5301723147)) (node (lf 1614019) (lf 1098959680724262932) (lf 1614019) (lf 1614019)) (node (lf 16040943823) (lf 8707709960891962720276) (lf 16040943823) (lf 16040943823)) (lf 3375473)) (node (node (lf 720660063086346376) (lf 13422297116) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1941713) (lf 882808887433527356) (lf 1941713) (lf 1941713)) (node (lf 113643491687329514818043960) (lf 8560172049193664806954) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 109964250251288)) (node (node (lf 1908903) (lf 13422690368) (lf 1908903) (lf 1908903)) (node (lf 48934106488855) (lf 134148203995224) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 8707908139066776682552) (lf 3187075) (lf 3187075)) (lf 102265521045562))) (node (node (node (lf 4765048839) (lf 8321728528) (lf 4765048839) (lf 4765048839)) (node (lf 8120639513) (lf 1098953083654496264) (lf 8120639513) (lf 8120639513)) (node (lf 16577798375) (lf 8560172032700990390284) (lf 16577798375) (lf 16577798375)) (lf 3195211)) (node (node (lf 5570453523) (lf 819738702581776408) (lf 5570453523) (lf 5570453523)) (node (lf 12027664488512300269574) (lf 1098983323579875366) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255332435) (lf 8560226080294565445652) (lf 8255332435) (lf 8255332435)) (lf 3416479)) (node (node (lf 10478020867438799962132) (lf 100059853537326) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 100949364644900102929432590) (lf 909834883244310596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389615675) (lf 7231970451485188653106) (lf 8389615675) (lf 8389615675)) (lf 107214597963804)) (node (node (lf 1548459) (lf 113263120351310) (lf 1548459) (lf 1548459)) (node (lf 1549304248486510616) (lf 6936642379230459625480) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3457297) (lf 8560226102284798001212) (lf 3457297) (lf 3457297)) (lf 136352529055808))) (node (node (node (lf 10268778631) (lf 102258876825616) (lf 10268778631) (lf 10268778631)) (node (lf 9224227824150620029098) (lf 945832893937762316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16712016103) (lf 8560036929110215540756) (lf 16712016103) (lf 16712016103)) (lf 3539287)) (node (node (lf 3691192343) (lf 1117002668952191000) (lf 3691192343) (lf 3691192343)) (node (lf 114912455614601) (lf 1004406082942500914) (lf 114912455614601) (lf 114912455614601)) (node (lf 13724936103172250681444) (lf 7231952430489609371686) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212584452112)) (node (node (lf 1237135) (lf 6443188270) (lf 1237135) (lf 1237135)) (node (lf 1513271053890756686) (lf 936857586962661446) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 974959) (lf 8707908135768241799218) (lf 974959) (lf 974959)) (lf 13087244316)) (node (node (lf 3691405331) (lf 9150548944137946316878) (lf 3691405331) (lf 3691405331)) (node (lf 106390194929471083827036192) (lf 9002839845076273135624) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522847) (lf 1098986069003272260) (lf 3522847) (lf 3522847)) (lf 113262784806990)))) (node (node (node (node (lf 1204359) (lf 136350381572192) (lf 1204359) (lf 1204359)) (node (lf 7852204053) (lf 107764958093380) (lf 7852204053) (lf 7852204053)) (node (lf 1990819) (lf 6936642381429482881036) (lf 1990819) (lf 1990819)) (lf 3424565)) (node (node (lf 7453250302387237781643) (lf 1117010363385823248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564859) (lf 1004411578487455764) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 7231952420594004721684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342691)) (node (node (lf 48932092846101) (lf 1116976278794076184) (lf 48932092846101) (lf 48932092846101)) (node (lf 14027415749) (lf 1004413779926663224) (lf 14027415749) (lf 14027415749)) (node (lf 66528440295513) (lf 801734198066298922) (lf 66528440295513) (lf 66528440295513)) (lf 10939662352)) (node (node (lf 19596607492) (lf 1116992771199991862) (lf 19596607492) (lf 19596607492)) (node (lf 16443400389) (lf 1062963874087403600) (lf 16443400389) (lf 16443400389)) (node (lf 8658067577) (lf 8707755016679445807160) (lf 8658067577) (lf 8658067577)) (lf 107214598307894))) (node (node (node (lf 10000343173) (lf 963853888912556048) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925142) (lf 891817738707189768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 9002812825677532119052) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 13892706439) (lf 83567179055128) (lf 13892706439) (lf 13892706439)) (node (lf 1613893) (lf 1004400584578973734) (lf 1613893) (lf 1613893)) (node (lf 70926084186217) (lf 7748515297854340235284) (lf 70926084186217) (lf 70926084186217)) (lf 3506545)) (node (node (lf 828750302635262088) (lf 117661166649372) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15906414733) (lf 936852082962071612) (lf 15906414733) (lf 15906414733)) (node (lf 136905775554745) (lf 9002956957358282653738) (lf 136905775554745) (lf 136905775554745)) (lf 107212584992792)) (node (node (lf 1515657) (lf 113257214492736) (lf 1515657) (lf 1515657)) (node (lf 103367511432038939215151126) (lf 1062977070374420584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7674728343549600366652) (lf 3318163) (lf 3318163)) (lf 13423370304))) (node (node (node (lf 13355786375) (lf 13422149648) (lf 13355786375) (lf 13355786375)) (node (lf 136901614297241) (lf 1004393985764278284) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577781959) (lf 9002956940865608237068) (lf 16577781959) (lf 16577781959)) (lf 3359055)) (node (node (lf 12013723795) (lf 109961363849240) (lf 12013723795) (lf 12013723795)) (node (lf 113812943986823) (lf 1004403883382341674) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846332147) (lf 1062930883168370708) (lf 16846332147) (lf 16846332147)) (lf 3383707)) (node (node (lf 778267) (lf 102262098051118) (lf 778267) (lf 778267)) (node (lf 131405532717255) (lf 1004417079266902084) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250171) (lf 8707709977384637136946) (lf 16846250171) (lf 16846250171)) (lf 13423370268)) (node (node (lf 15906201741) (lf 117661166960726) (lf 15906201741) (lf 15906201741)) (node (lf 12765570287405265141786) (lf 8707529810309797806088) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326229) (lf 1044938474623008828) (lf 3326229) (lf 3326229)) (lf 13423370330))) (node (node (node (lf 13490135177) (lf 6442975248) (lf 13490135177) (lf 13490135177)) (node (lf 4362575931) (lf 1062954524816015372) (lf 4362575931) (lf 4362575931)) (node (lf 16712016073) (lf 6936741465019331723284) (lf 16712016073) (lf 16712016073)) (lf 3359067)) (node (node (lf 10268893331) (lf 927825092565123096) (lf 10268893331) (lf 10268893331)) (node (lf 128106595131529) (lf 891817741525762098) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023543) (lf 7305757421183091310630) (lf 2023543) (lf 2023543)) (lf 13086605328)) (node (node (lf 1826959) (lf 8322285614) (lf 1826959) (lf 1826959)) (node (lf 1728595) (lf 1044957722384859206) (lf 1728595) (lf 1728595)) (node (lf 115457138689183988937637950) (lf 7305757431078695960632) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 113262784528430)) (node (node (lf 102816619585683) (lf 113258019946574) (lf 102816619585683) (lf 102816619585683)) (node (lf 876647) (lf 9002857859474782650376) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 9002920943954426413126) (lf 3309861) (lf 3309861)) (lf 117658683834454))))) (node (node (node (node (node (lf 548869) (lf 117660831416406) (lf 548869) (lf 548869)) (node (lf 1089973376418857106) (lf 117655261151318) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925349) (lf 9002893888271801679880) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 9003056057440805912656) (lf 3309863) (lf 3309863))) (node (node (lf 2885902347) (lf 13422510096) (lf 2885902347) (lf 2885902347)) (node (lf 68723570860061) (lf 860278798225293332) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 6789203541226405904404) (lf 7315742763) (lf 7315742763)) (lf 3408225)) (node (node (lf 14429642899) (lf 963853890657894424) (lf 14429642899) (lf 14429642899)) (node (lf 1044949476249731208) (lf 105015306551346) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986667575) (lf 7674728331454972461094) (lf 7986667575) (lf 7986667575)) (lf 13086752784)) (node (node (lf 6509830173) (lf 927841584031465526) (lf 6509830173) (lf 6509830173)) (node (lf 12470512453668972421186) (lf 945866978798223434) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105535) (lf 8707709980683172020280) (lf 2105535) (lf 2105535)) (lf 136352529055790))) (node (node (node (lf 7158066364012550996100) (lf 136352529055856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 860264503768612872) (lf 1499191) (lf 1499191)) (node (lf 7047258181) (lf 666609716570521612) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 1206973497100812292) (lf 8322416656) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11806492703664705601568) (lf 1004418175557320724) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1639378441399517284) (lf 9002839851673342902292) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309929)) (node (node (lf 84628054252200188107210760) (lf 7516569628) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 15906463941) (lf 1062954527768805432) (lf 15906463941) (lf 15906463941)) (node (lf 66528305946681) (lf 7748461266753439596586) (lf 66528305946681) (lf 66528305946681)) (lf 13087244304)) (node (node (lf 1324114368627269638) (lf 109963645812794) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 2007189) (lf 122609640079442) (lf 2007189) (lf 2007189)) (node (lf 8658034785) (lf 8707773031077955321912) (lf 8658034785) (lf 8658034785)) (lf 100066497888310))) (node (node (node (lf 1105927) (lf 83571205406736) (lf 1105927) (lf 1105927)) (node (lf 3825655833) (lf 1004418174752014344) (lf 3825655833) (lf 3825655833)) (node (lf 7047274535) (lf 8560117989505461846028) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 10035389081661512728588) (lf 1116976278525034520) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1459221259480481796) (lf 1004411579695415334) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242064) (lf 7453376399873705295892) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3424633)) (node (node (lf 3959644179) (lf 963883575726948380) (lf 3959644179) (lf 3959644179)) (node (lf 61028331806795) (lf 1044957721713770556) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153058410315284664) (lf 7305739413381651562546) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1116982327987077144)) (node (node (lf 1400875) (lf 136347495694400) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 1099008059235991647) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 9002893916859104002108) (lf 3227913) (lf 3227913)) (lf 10939482176))) (node (node (node (lf 1122313) (lf 7516569616) (lf 1122313) (lf 1122313)) (node (lf 67623924949019) (lf 882810539720867852) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642343) (lf 6567788569145960087572) (lf 66528037642343) (lf 66528037642343)) (lf 3211601)) (node (node (lf 1946329107) (lf 1116976278525181976) (lf 1946329107) (lf 1946329107)) (node (lf 8486430125394151096454) (lf 1044940128319766570) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846315699) (lf 7231889380094826070054) (lf 16846315699) (lf 16846315699)) (lf 10939293712)) (node (node (lf 1319063) (lf 7516717102) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125265038) (lf 1044957722250641476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 14020102025499227619388) (lf 9002893911361545863218) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 10939531292)) (node (node (lf 25841409253391) (lf 136352864600160) (lf 25841409253391) (lf 25841409253391)) (node (lf 778331) (lf 6789203534629336137736) (lf 778331) (lf 778331)) (node (lf 3440925) (lf 909834882774548548) (lf 3440925) (lf 3440925)) (lf 136352865214584)))) (node (node (node (node (lf 9518817189505810874372) (lf 13087146074) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 499763) (lf 136347495694426) (lf 499763) (lf 499763)) (node (lf 1925351) (lf 9002956938666584981512) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 1099008059235991640) (lf 3309867) (lf 3309867))) (node (node (lf 11476770955) (lf 13422788624) (lf 11476770955) (lf 11476770955)) (node (lf 8389107741) (lf 860288693830090772) (lf 8389107741) (lf 8389107741)) (node (lf 16040960235) (lf 7674647256766074994708) (lf 16040960235) (lf 16040960235)) (lf 3514795)) (node (node (lf 7896026202252887867526) (lf 1116976278525394968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12175328519692063694914) (lf 1098976173398679602) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712130743) (lf 9002902911963730853926) (lf 16712130743) (lf 16712130743)) (lf 113262784528400)) (node (node (lf 4362346513) (lf 1116992771199598646) (lf 4362346513) (lf 4362346513)) (node (lf 16309215443) (lf 1062960569982378058) (lf 16309215443) (lf 16309215443)) (node (lf 2023663) (lf 7674728341350577111096) (lf 2023663) (lf 2023663)) (lf 107214598045750))) (node (node (node (lf 4630585349) (lf 136352529088632) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855638) (lf 860280996443275272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 893029) (lf 7305658327697637818380) (lf 893029) (lf 893029)) (lf 3375425)) (node (node (lf 1140973575) (lf 83567178907672) (lf 1140973575) (lf 1140973575)) (node (lf 581699) (lf 1044957719029415956) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 7674692292762348781588) (lf 7584211023) (lf 7584211023)) (lf 3244397)) (node (node (lf 101715631349909) (lf 102261024309276) (lf 101715631349909) (lf 101715631349909)) (node (lf 1712325) (lf 1098979471933562936) (lf 1712325) (lf 1712325)) (node (lf 113643749955258445950943320) (lf 7305793452179133595690) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 878301993096364056)) (node (node (lf 1035927981061849222) (lf 1116994970491748410) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106587207) (lf 129755190755416) (lf 48934106587207) (lf 48934106587207)) (node (lf 8657838145) (lf 9002947957855609290808) (lf 8657838145) (lf 8657838145)) (lf 102265520865338))) (node (node (node (lf 4764852231) (lf 13422002192) (lf 4764852231) (lf 4764852231)) (node (lf 66524279136281) (lf 1062954524547579912) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986798631) (lf 7748479264659274694668) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 5570207763) (lf 7600878297068635340824) (lf 5570207763) (lf 5570207763)) (node (lf 47834057990151) (lf 122606687289382) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 7748542319452104507412) (lf 7852679219) (lf 7852679219)) (lf 3219847)) (node (node (lf 15944730714125) (lf 7516979228) (lf 15944730714125) (lf 15944730714125)) (node (lf 43435743043599) (lf 891820491177246788) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056315) (lf 8560118010396182773810) (lf 2056315) (lf 2056315)) (lf 107212585271320)) (node (node (lf 15772115115) (lf 963883583377424462) (lf 15772115115) (lf 15772115115)) (node (lf 66526963769369) (lf 6272559592575707807752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 9002902924058358759484) (lf 3244301) (lf 3244301)) (lf 10939662400))) (node (node (node (lf 1188963496369373188) (lf 109963377033232) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916399648923) (lf 1004411577950584844) (lf 103916399648923) (lf 103916399648923)) (node (lf 1621361843598311524) (lf 7305658332095684329492) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195219)) (node (node (lf 10268876933) (lf 109961364062232) (lf 10268876933) (lf 10268876933)) (node (lf 128106595147973) (lf 1004403883919212594) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389599349) (lf 7231925408891845099558) (lf 8389599349) (lf 8389599349)) (lf 10939531331)) (node (node (lf 1269911) (lf 13422788654) (lf 1269911) (lf 1269911)) (node (lf 53331750412305) (lf 1098986069003329604) (lf 53331750412305) (lf 53331750412305)) (node (lf 1056879) (lf 9002956961756329164850) (lf 1056879) (lf 1056879)) (lf 136350381572124)) (node (node (lf 11142328850567594819598) (lf 136352864632952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1827023) (lf 9002812823478508863496) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 945863679793578052) (lf 3408159) (lf 3408159)) (lf 113260637192270)))) (node (node (node (node (lf 1335429) (lf 13087244378) (lf 1335429) (lf 1335429)) (node (lf 499769) (lf 122604673818632) (lf 499769) (lf 499769)) (node (lf 1990891) (lf 6124985642184786214924) (lf 1990891) (lf 1990891)) (lf 3506479)) (node (node (lf 11476885643) (lf 113258019799056) (lf 11476885643) (lf 11476885643)) (node (lf 516155) (lf 882786897200971796) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 8707664924895688933396) (lf 16846250187) (lf 16846250187)) (lf 3228003)) (node (node (lf 48930482233365) (lf 83571205996568) (lf 48930482233365) (lf 48930482233365)) (node (lf 15772278987) (lf 882806686598291512) (lf 15772278987) (lf 15772278987)) (node (lf 16577781943) (lf 9003074048749571244070) (lf 16577781943) (lf 16577781943)) (lf 13086965776)) (node (node (lf 1368227) (lf 9150512902146787754038) (lf 1368227) (lf 1368227)) (node (lf 1728709) (lf 122609505861712) (lf 1728709) (lf 1728709)) (node (lf 1958079) (lf 8707746009480191049784) (lf 1958079) (lf 1958079)) (lf 100066497609782))) (node (node (node (lf 172037) (lf 83567178874896) (lf 172037) (lf 172037)) (node (lf 135801968418983) (lf 882810539452432392) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906709733) (lf 7231925394598193938444) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 5301723143) (lf 83570400133144) (lf 5301723143) (lf 5301723143)) (node (lf 1630403) (lf 1099000914557960212) (lf 1630403) (lf 1630403)) (node (lf 16040911055) (lf 9002857866071852417044) (lf 16040911055) (lf 16040911055)) (lf 3441009)) (node (node (lf 828750302635278484) (lf 6442975260) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1712269) (lf 1004410481660166204) (lf 1712269) (lf 1712269)) (node (lf 113643749955258445145505848) (lf 9002893906963499352106) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927848735823216664)) (node (node (lf 12416508041) (lf 136352864600128) (lf 12416508041) (lf 12416508041)) (node (lf 65426915254295) (lf 134155384815704) (lf 65426915254295) (lf 65426915254295)) (node (lf 3219847) (lf 9003056044246666379320) (lf 3219847) (lf 3219847)) (lf 1116994973108994106))) (node (node (node (lf 9597689991) (lf 100059182383120) (lf 9597689991) (lf 9597689991)) (node (lf 66524816023577) (lf 1099000913752653832) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257863) (lf 9002893890470824935436) (lf 15638257863) (lf 15638257863)) (lf 3260747)) (node (node (lf 10134659219) (lf 9150404799263056248856) (lf 10134659219) (lf 10134659219)) (node (lf 12027736546106338197510) (lf 1098969576328912934) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255332403) (lf 9002947938064399990804) (lf 8255332403) (lf 8255332403)) (lf 3441021)) (node (node (lf 10478020867438799962124) (lf 100063880069166) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114912858300615) (lf 1004413780731969604) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255332443) (lf 7305757427780161077298) (lf 8255332443) (lf 8255332443)) (lf 10939269148)) (node (node (lf 1400973) (lf 117661166731350) (lf 1400973) (lf 1400973)) (node (lf 1549304248956297240) (lf 7231790284410349322248) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3490065) (lf 9002947960054632546364) (lf 3490065) (lf 3490065)) (lf 10939760704))) (node (node (node (lf 13490004103) (lf 109963645501456) (lf 13490004103) (lf 13490004103)) (node (lf 9224227824150619963546) (lf 122604942458892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257865) (lf 8707610881700160389140) (lf 15638257865) (lf 15638257865)) (lf 3277145)) (node (node (lf 5838675991) (lf 109961364340760) (lf 5838675991) (lf 5838675991)) (node (lf 128106595147913) (lf 882810542271004722) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712114419) (lf 8707691956389057855526) (lf 16712114419) (lf 16712114419)) (lf 10938974224)) (node (node (lf 1564823) (lf 7516930094) (lf 1564823) (lf 1564823)) (node (lf 1513262256791076880) (lf 1004418178912763974) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974943) (lf 9003056040948131495986) (lf 974943) (lf 974943)) (lf 10939269166)) (node (node (lf 7717969971) (lf 113256140849230) (lf 7717969971) (lf 7717969971)) (node (lf 843877) (lf 7231970428395444469768) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 8707908145663846449220) (lf 3178789) (lf 3178789)) (lf 1117005970372755534)))) (node (node (node (node (lf 1335431) (lf 136352529055840) (lf 1335431) (lf 1335431)) (node (lf 499733) (lf 114362027860048) (lf 499733) (lf 499733)) (node (lf 8929278100447367282850) (lf 7231790286609372577804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 1155085) (lf 136347495645200) (lf 1155085) (lf 1155085)) (node (lf 1564855) (lf 909808494965243924) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 7674674278363839266836) (lf 1941613) (lf 1941613)) (lf 3178857)) (node (node (lf 31338296188937) (lf 100059182383132) (lf 31338296188937) (lf 31338296188937)) (node (lf 1712331) (lf 936853738202202168) (lf 1712331) (lf 1712331)) (node (lf 70926621122665) (lf 8560090984400371990570) (lf 70926621122665) (lf 70926621122665)) (lf 13087146000)) (node (node (lf 1368103) (lf 109963645550650) (lf 1368103) (lf 1368103)) (node (lf 14161584277) (lf 1062963868517261392) (lf 14161584277) (lf 14161584277)) (node (lf 8658067569) (lf 9002902921859335503928) (lf 8658067569) (lf 8658067569)) (lf 100066497790006))) (node (node (node (lf 13221568645) (lf 83568923705360) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651826838) (lf 1004411577682149384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443547845) (lf 7231952416195958210572) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 113259295359110) (lf 109961363701784) (lf 113259295359110) (lf 113259295359110)) (node (lf 178127595151426) (lf 1004403883113906214) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129722695761) (lf 882786896731209748) (lf 62129722695761) (lf 62129722695761)) (lf 3539313)) (node (node (lf 1269787) (lf 13422559260) (lf 1269787) (lf 1269787)) (node (lf 1941645) (lf 1004418178241675324) (lf 1941645) (lf 1941645)) (node (lf 141303956283625) (lf 1098971775352111146) (lf 141303956283625) (lf 141303956283625)) (lf 89620398997528)) (node (node (lf 1908921) (lf 1117005965339246656) (lf 1908921) (lf 1908921)) (node (lf 1108007568553951430) (lf 1099005865245966440) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326211) (lf 7748515319844572790844) (lf 3326211) (lf 3326211)) (lf 113260637044800))) (node (node (node (lf 13355835527) (lf 113254932529168) (lf 13355835527) (lf 13355835527)) (node (lf 16711622809) (lf 860285394758287372) (lf 16711622809) (lf 16711622809)) (node (lf 16577781927) (lf 1044912086343942156) (lf 16577781927) (lf 16577781927)) (lf 3408207)) (node (node (lf 12013756563) (lf 927825091357048856) (lf 12013756563) (lf 12013756563)) (node (lf 127008023060679) (lf 882810541734133802) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443662547) (lf 1098959680724205588) (lf 16443662547) (lf 16443662547)) (lf 3408255)) (node (node (lf 188431) (lf 102262903357486) (lf 188431) (lf 188431)) (node (lf 113813078204559) (lf 945863680263340100) (lf 113813078204559) (lf 113813078204559)) (node (lf 138004951548090) (lf 9002857882564526833714) (lf 138004951548090) (lf 138004951548090)) (lf 117658683621404)) (node (node (lf 1548429) (lf 13422559322) (lf 1548429) (lf 1548429)) (node (lf 12765696389844703002650) (lf 9002677715489687502856) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3424537) (lf 1098981670956761148) (lf 3424537) (lf 3424537)) (lf 13423108192))) (node (node (node (lf 900803497552822404) (lf 7516717072) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35738222026781) (lf 1062926485121916940) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117020816129425608) (lf 7231889370199221420052) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391835)) (node (node (lf 10268893319) (lf 927825093638864920) (lf 10268893319) (lf 10268893319)) (node (lf 1044949476249747652) (lf 1004411580500721714) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121147507) (lf 8707709970787567370278) (lf 8121147507) (lf 8121147507)) (lf 100066497314832)) (node (node (lf 8191210140627507527822) (lf 8322416686) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026216531) (lf 1062958376529264710) (lf 63228026216531) (lf 63228026216531)) (node (lf 2105595) (lf 7674692312553558081592) (lf 2105595) (lf 2105595)) (lf 10939531310)) (node (node (lf 133603213631667) (lf 1117005965339525198) (lf 133603213631667) (lf 133603213631667)) (node (lf 843843) (lf 7453367386077380771848) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 9002956974950468698186) (lf 3326245) (lf 3326245)) (lf 117660831318102))))) (node (node (node (node (node (lf 90119) (lf 10939531354) (lf 90119) (lf 90119)) (node (lf 8929061901273685835922) (lf 117656066457686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 9002902895471056437256) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 9003074071839315427408) (lf 3326247) (lf 3326247))) (node (node (lf 5033517067) (lf 13422559248) (lf 5033517067) (lf 5033517067)) (node (lf 4362575901) (lf 1004393986301149204) (lf 4362575901) (lf 4362575901)) (node (lf 7449960523) (lf 6936777493816350752788) (lf 7449960523) (lf 7449960523)) (lf 3440993)) (node (node (lf 12282159239) (lf 963853891463200792) (lf 12282159239) (lf 12282159239)) (node (lf 1663051) (lf 1044957721042681906) (lf 1663051) (lf 1663051)) (node (lf 16712130803) (lf 882796792335859750) (lf 16712130803) (lf 16712130803)) (lf 13423108112)) (node (node (lf 2214797329) (lf 963870381587300406) (lf 2214797329) (lf 2214797329)) (node (lf 12470404365078690807826) (lf 1004418179181199434) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056439) (lf 9002857885863061717048) (lf 2056439) (lf 2056439)) (lf 10939760686))) (node (node (node (lf 872488965) (lf 10939760752) (lf 872488965) (lf 872488965)) (node (lf 30239992635415) (lf 860268901815189512) (lf 30239992635415) (lf 30239992635415)) (node (lf 860261) (lf 8559955859918876213260) (lf 860261) (lf 860261)) (lf 3440955)) (node (node (lf 1206980094170578948) (lf 83565970948120) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11806492703664705568800) (lf 105013293285396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941739) (lf 7231970434992514236436) (lf 1941739) (lf 1941739)) (lf 3342697)) (node (node (lf 84122774184073) (lf 8321875996) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713357) (lf 1062950674377728056) (lf 13624713357) (lf 13624713357)) (node (lf 70926621024345) (lf 828755795830571050) (lf 70926621024345) (lf 70926621024345)) (lf 107212584484888)) (node (node (lf 1324114369164140550) (lf 1117002671233892410) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16443285653) (lf 1044957723190165586) (lf 16443285653) (lf 16443285653)) (node (lf 8658034753) (lf 9002920936257845018680) (lf 8658034753) (lf 8658034753)) (lf 107214598537270))) (node (node (node (lf 2617319431) (lf 3087237136) (lf 2617319431) (lf 2617319431)) (node (lf 8120639543) (lf 122604674023432) (lf 8120639543) (lf 8120639543)) (node (lf 7449927751) (lf 9002839847275296391180) (lf 7449927751) (lf 7449927751)) (lf 3162439)) (node (node (lf 10035389081661512728584) (lf 83571205586968) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1646789) (lf 1004413778718703654) (lf 1646789) (lf 1646789)) (node (lf 13577380161132323209296) (lf 7674737328758622568468) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3449251)) (node (node (lf 6107389979) (lf 113257214492700) (lf 6107389979) (lf 6107389979)) (node (lf 44535523139599) (lf 1098983325056270396) (lf 44535523139599) (lf 44535523139599)) (node (lf 1121531563521933496) (lf 7674674294856513683506) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1116999920173121560)) (node (node (lf 58827831894059) (lf 8322285632) (lf 58827831894059) (lf 58827831894059)) (node (lf 66526963769431) (lf 5460866824533992112136) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 7453376421863937851452) (lf 3293449) (lf 3293449)) (lf 13086965824))) (node (node (node (lf 9739988966106397196292) (lf 136347495284752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94905178124558541550665754) (lf 882782499154460684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642341) (lf 6789149498030877360148) (lf 66528037642341) (lf 66528037642341)) (lf 3293521)) (node (node (lf 1946361877) (lf 83571205734424) (lf 1946361877) (lf 1946361877)) (node (lf 8486466154191170060422) (lf 1044957720505810986) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16309182643) (lf 9002776811174164250662) (lf 16309182643) (lf 16309182643)) (lf 10939293760)) (node (node (lf 1319055) (lf 136347495432238) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 1062957271447494724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 14020102025499227553852) (lf 9002902918560800620594) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 13087014940)) (node (node (lf 61026049810471) (lf 13422788704) (lf 61026049810471) (lf 61026049810471)) (node (lf 778327) (lf 6936777487219280986120) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 8560226106682844512324) (lf 3490077) (lf 3490077)) (lf 13422788675)))) (node (node (node (node (lf 1106053) (lf 136350381572186) (lf 1106053) (lf 1106053)) (node (lf 417813) (lf 8322285658) (lf 417813) (lf 417813)) (node (lf 1990887) (lf 1098953083654438920) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 9003074085033454960744) (lf 3326251) (lf 3326251))) (node (node (lf 13624254603) (lf 963883575726948368) (lf 13624254603) (lf 13624254603)) (node (lf 1548474) (lf 1004403881905946644) (lf 1548474) (lf 1548474)) (node (lf 16846266603) (lf 7748434233061047418900) (lf 16846266603) (lf 16846266603)) (lf 3539297)) (node (node (lf 1253401) (lf 83571205947416) (lf 1253401) (lf 1253401)) (node (lf 12175256455500754599946) (lf 1099000916571226162) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880279) (lf 9002947947960004640806) (lf 16577880279) (lf 16577880279)) (lf 117658683621392)) (node (node (lf 6509830161) (lf 109963377377334) (lf 6509830161) (lf 6509830161)) (node (lf 14430134419) (lf 1098989367538212938) (lf 14430134419) (lf 14430134419)) (node (lf 2023647) (lf 7748515317645549535288) (lf 2023647) (lf 2023647)) (lf 109963377926198))) (node (node (node (lf 1409392645) (lf 83564762955792) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957927) (lf 860285394489851912) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564549) (lf 9002758782482003574796) (lf 7852564549) (lf 7852564549)) (lf 3408193)) (node (node (lf 3154255887) (lf 109961363554328) (lf 3154255887) (lf 3154255887)) (node (lf 614467) (lf 1062954525352886292) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 846758099712180244) (lf 7584210991) (lf 7584210991)) (lf 3342701)) (node (node (lf 101715094446217) (lf 1116994970222805020) (lf 101715094446217) (lf 101715094446217)) (node (lf 15906513093) (lf 1099000916973879352) (lf 15906513093) (lf 15906513093)) (node (lf 113643749955258445950943288) (lf 7674728333653995716650) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89620398735384)) (node (node (lf 1515687) (lf 117661166649408) (lf 1515687) (lf 1515687)) (node (lf 65426915254355) (lf 129749620613208) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105592) (lf 8707809059874974351416) (lf 2105592) (lf 2105592)) (lf 102265520914490))) (node (node (node (lf 2617434119) (lf 6442680336) (lf 2617434119) (lf 2617434119)) (node (lf 4362543129) (lf 1062924286098661384) (lf 4362543129) (lf 4362543129)) (node (lf 6912794663) (lf 7674728317161321299980) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 3422773267) (lf 7896026202248525037592) (lf 3422773267) (lf 3422773267)) (node (lf 56630687883271) (lf 1044957720237375526) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986896979) (lf 9002920916466635718676) (lf 7986896979) (lf 7986896979)) (lf 3375485)) (node (node (lf 18143888187405) (lf 8322285596) (lf 18143888187405) (lf 18143888187405)) (node (lf 61028197556239) (lf 1004411581708681284) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389615731) (lf 8707691962986127622194) (lf 8389615731) (lf 8389615731)) (lf 10939121692)) (node (node (lf 129205167022219) (lf 113263120171086) (lf 129205167022219) (lf 129205167022219)) (node (lf 1549304248956297302) (lf 6567707497755597504520) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3293453) (lf 7748542341442337062972) (lf 3293453) (lf 3293453)) (lf 13087146048))) (node (node (node (lf 1188963496839159814) (lf 100062001020944) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 138001394393267) (lf 909804096918732812) (lf 138001394393267) (lf 138001394393267)) (node (lf 1621361844068098150) (lf 7674593213570546450452) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3277139)) (node (node (lf 83572884127876) (lf 109961364111384) (lf 83572884127876) (lf 83572884127876)) (node (lf 110514274869385) (lf 860290894866645042) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121131109) (lf 9002812839971183280166) (lf 8121131109) (lf 8121131109)) (lf 10939662403)) (node (node (lf 1269903) (lf 117654187327534) (lf 1269903) (lf 1269903)) (node (lf 62127843434513) (lf 1099000917779185732) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007727) (lf 1062947375842787378) (lf 1007727) (lf 1007727)) (lf 136352529055772)) (node (node (lf 1466419) (lf 963883576398102606) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450662432) (lf 7231952413996934955016) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3473695) (lf 9002956971651933814852) (lf 3473695) (lf 3473695)) (lf 113262784675918)))) (node (node (node (node (lf 1597573) (lf 10939662432) (lf 1597573) (lf 1597573)) (node (lf 466965) (lf 122605479125012) (lf 466965) (lf 466965)) (node (lf 1925315) (lf 6567707499954620760076) (lf 1925315) (lf 1925315)) (lf 3522863)) (node (node (lf 13624369291) (lf 117654187327504) (lf 13624369291) (lf 13624369291)) (node (lf 516151) (lf 1004410478975811604) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 9002812830075578630164) (lf 16846250155) (lf 16846250155)) (lf 3260771)) (node (node (lf 31337759285257) (lf 1116976278525575192) (lf 31337759285257) (lf 31337759285257)) (node (lf 13893197963) (lf 1004410481391730744) (lf 13893197963) (lf 13893197963)) (node (lf 16577650871) (lf 6789203553321033809962) (lf 16577650871) (lf 16577650871)) (lf 10939531280)) (node (node (lf 1400995) (lf 100063075106870) (lf 1400995) (lf 1400995)) (node (lf 2007251) (lf 1044949475577888848) (lf 2007251) (lf 2007251)) (node (lf 9445859000902036996286) (lf 9002893914660080746552) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 107214598258742))) (node (node (node (lf 4630683653) (lf 109961363521552) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 882780300131205128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 801717705391882252) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 5301985295) (lf 1116976278524887064) (lf 5301985295) (lf 5301985295)) (node (lf 1663171) (lf 1004396186532397094) (lf 1663171) (lf 1663171)) (node (lf 131407344877774) (lf 7305793440084505690132) (lf 131407344877774) (lf 131407344877774)) (lf 3457393)) (node (node (lf 828746454143238280) (lf 136347495432220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1941701) (lf 891816085010505788) (lf 1941701) (lf 1941701)) (node (lf 113643749955257345633878072) (lf 9002902914162754109482) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963859940656201752)) (node (node (lf 15637880999) (lf 13422788672) (lf 15637880999) (lf 15637880999)) (node (lf 47834326425623) (lf 1062977068226936936) (lf 47834326425623) (lf 47834326425623)) (node (lf 3285391) (lf 9003074058645175894072) (lf 3285391) (lf 3285391)) (lf 102265521143866))) (node (node (node (lf 10134560903) (lf 102258474074128) (lf 10134560903) (lf 10134560903)) (node (lf 12416639129) (lf 666609717040283660) (lf 12416639129) (lf 12416639129)) (node (lf 16040911047) (lf 9002902897670079692812) (lf 16040911047) (lf 16040911047)) (lf 3293515)) (node (node (lf 10403094675) (lf 837753097870065688) (lf 10403094675) (lf 10403094675)) (node (lf 12027736550504384708614) (lf 1099000915765919782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7718199347) (lf 8560235087493820203028) (lf 7718199347) (lf 7718199347)) (lf 3539325)) (node (node (lf 221207) (lf 102258876825646) (lf 221207) (lf 221207)) (node (lf 131405666967751) (lf 936856487451033668) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255135803) (lf 7674692309255023198258) (lf 8255135803) (lf 8255135803)) (lf 13086752796)) (node (node (lf 1941675) (lf 117661166862422) (lf 1941675) (lf 1941675)) (node (lf 67626072694859) (lf 7674512142180183867400) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522833) (lf 8707809062073997606972) (lf 3522833) (lf 3522833)) (lf 13087244352))) (node (node (node (lf 10268778629) (lf 13422297104) (lf 10268778629) (lf 10268778629)) (node (lf 9224227823600260169882) (lf 1044940126306500620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835899593) (lf 9002758786880050085908) (lf 136904835899593) (lf 136904835899593)) (lf 3293529)) (node (node (lf 3691175955) (lf 7896134288639582126104) (lf 3691175955) (lf 3691175955)) (node (lf 128107132035269) (lf 882803389875388466) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712114405) (lf 9002839861568947552294) (lf 16712114405) (lf 16712114405)) (lf 13086457872)) (node (node (lf 1826967) (lf 7516979246) (lf 1826967) (lf 1826967)) (node (lf 14027448521) (lf 122608834773062) (lf 14027448521) (lf 14027448521)) (node (lf 909407) (lf 9003074055346641010738) (lf 909407) (lf 909407)) (lf 13086752814)) (node (node (lf 7718002739) (lf 1117005965339344974) (lf 7718002739) (lf 7718002739)) (node (lf 876645) (lf 7674692286165279014920) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 9003056050843736145988) (lf 3195173) (lf 3195173)) (lf 117660831137878)))) (node (node (node (node (lf 1204363) (lf 10939760736) (lf 1204363) (lf 1204363)) (node (lf 958525) (lf 122609640030271) (lf 958525) (lf 958525)) (node (lf 1876069) (lf 7305577262904345001996) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 15944059559947) (lf 136347495694352) (lf 15944059559947) (lf 15944059559947)) (node (lf 11806208975238779568160) (lf 1004413777510744084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930667) (lf 828743701202665492) (lf 68727060930667) (lf 68727060930667)) (lf 3211625)) (node (node (lf 48930482233353) (lf 4295344156) (lf 48930482233353) (lf 48930482233353)) (node (lf 15906513099) (lf 1004418177973239864) (lf 15906513099) (lf 15906513099)) (node (lf 70926621122649) (lf 6936804527508742930474) (lf 70926621122649) (lf 70926621122649)) (lf 136350381572112)) (node (node (lf 30239724199943) (lf 102261024358458) (lf 30239724199943) (lf 30239724199943)) (node (lf 16443400341) (lf 1062972121565462608) (lf 16443400341) (lf 16443400341)) (node (lf 8658067553) (lf 7748542339243313807416) (lf 8658067553) (lf 8658067553)) (lf 107214598438966))) (node (node (node (lf 10000375941) (lf 83569326358544) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 909832137216704520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099008067021611204) (lf 7305739392490930634764) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3227973)) (node (node (lf 9346855575561) (lf 927825091356901400) (lf 9346855575561) (lf 9346855575561)) (node (lf 178125514752004) (lf 860290894061338662) (lf 178125514752004) (lf 178125514752004)) (node (lf 111225898279995991999184976) (lf 8560172037099036901396) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3277173)) (node (node (lf 1946378259) (lf 13422690332) (lf 1946378259) (lf 1946378259)) (node (lf 1062963874826322060) (lf 105015977639996) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 141303956283577) (lf 9003056036550084984874) (lf 141303956283577) (lf 141303956283577)) (lf 107212585041944)) (node (node (lf 1908873) (lf 117654187327552) (lf 1908873) (lf 1908873)) (node (lf 999917328870719638) (lf 1099005860212703327) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 882808886963765308) (lf 3350935) (lf 3350935)) (lf 113262784528448))) (node (node (node (lf 13355901063) (lf 117653515911184) (lf 13355901063) (lf 13355901063)) (node (lf 136351858475160) (lf 860288693293219852) (lf 136351858475160) (lf 136351858475160)) (node (lf 15503777959) (lf 1098955282677694476) (lf 15503777959) (lf 15503777959)) (lf 3457359)) (node (node (lf 14161436819) (lf 963853888912883736) (lf 14161436819) (lf 14161436819)) (node (lf 127008023109831) (lf 882798991828877354) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443662515) (lf 8707908119275567382548) (lf 16443662515) (lf 16443662515)) (lf 3473791)) (node (node (lf 778263) (lf 13422297134) (lf 778263) (lf 778263)) (node (lf 8781650092566125297862) (lf 1004418178778546244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926889492541) (lf 7674728338052042227762) (lf 70926889492541) (lf 70926889492541)) (lf 117660831105052)) (node (node (lf 1941693) (lf 13422690394) (lf 1941693) (lf 1941693)) (node (lf 12765696389844702937114) (lf 9002758780282980319240) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3490073) (lf 9003056046445689634876) (lf 3490073) (lf 3490073)) (lf 13423370336))) (node (node (node (lf 1812045835) (lf 136347495432208) (lf 1812045835) (lf 1812045835)) (node (lf 68723839311931) (lf 1098983321835044876) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 7305676346494193844244) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 12282175639) (lf 9150512885654113337368) (lf 12282175639) (lf 12282175639)) (node (lf 936859236700815496) (lf 909832140035276850) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147479) (lf 9002857875967457067046) (lf 8121147479) (lf 8121147479)) (lf 107214597963792)) (node (node (lf 2214830105) (lf 136347764326446) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 1062958370959122502) (lf 50033618214931) (lf 50033618214931)) (node (lf 2105591) (lf 7748479288848530505784) (lf 2105591) (lf 2105591)) (lf 13087014958)) (node (node (lf 837769598262853778) (lf 113258020077646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942187) (lf 7674728314962298044424) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 1098989367538155594) (lf 3162407) (lf 3162407)) (lf 1117010366271782998))))))
set_option maxRecDepth 524288 in
private def p21036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe26158838885a70ab416942d5855a0b521c2c2b107090e1e158838687b70f941ed43df87ca0f7a1a8c3e906a117ae31c85ea8c6f18e431b46178c72185a2ebc6390bad058634681608bcf1a342f346618d1a1982315c68d0cfd175634685d48bbf1a342ef400d8c5600322fec62b0bf9174631585d08b9318ac2e445b98d0216e233bc6810ced199e34086668b9f1a042e746b78d721ada32fc6b90cbd184e35c86128c371b1c30d46bf8da61b4233ec6d30cf9186636986188d2f1b6c34b45bd8db616f233dc6db0cf5196e36d865a8c4b1b6c312461d8db61872358c6b10d7d19d635886748b9b1b042e646658d9a1992348c6cb0d2116c636585b08cd71b2c335457b8dbe15ea36cc6e30af51a6e36e857a8d331b842bd46978db215ea200c69708011a4e34984008d231a4420045f38d3610022f8c699080105862f881608bdf17bc0b045eb8be605822dec5eb02c100362de800c8b7316e400645b18b6200322f1c18507c60fc434286d30bc605040a986d10aa6159434186db0c4a084c133c29504cd09a614a826887bb0f941ee43bb87ce0eea1a9c3e906a50c3e157830e86270abc189430d855e0c321c5c2b107150fbe1f183ee9d170fac7454e85831e3a12731c5ad1cc5190e24586429cef139c73b4e3d855638f2730c2951cc139761568e5c86cf0fb41b34319856e0c6246ac19911a90d861f6836086bf0fb41af436587da0d9211cc29d047108f614e823c847f0a7411f4277853609da139c29b04e509c614d8270835b06540d641ff833207fa101c19904050e4e15c839285cf0ad417343c587d60f121e1c3eb07850f061f583c0846f0a7411b423b853a08ea103c199040d08060cc8200840b066410241d1832e0742174c2b505d10b9615a82e485c30ad417042e3856a0b8a1dec3eb07790efe1f583be9d4b0ad47524ea384b63a8a71dc3eb1c75397e0cc8e5e81170a740454eab886e13e22eec6c70bb917b62f681609d53103c27c46718d1a19c2310c6c70c413a9e02c806106013a96030845f05d13a8e14e850d01fe08ea750c1850d1e054c2f4c6390bd1183e0c8860e87e70f8c1f94e9f853a03fc11b4e9d8d0e1b1636386c49c730ae415983a88c1f0f8c2d683ef1cca0a9222ec62b0c1d116622e84590b2d171e34085c68c23131c71c86108b7f02bc0f64229889a13441148401034e16fc34d4275853609d274dc59b09da159274cc42508d90f4e1d683d29d2f02040e54e95860a0c041ab82e89d270c1470f83009d230f2c1e489e4858710941614e8f8b0e15f42a44e8d8b3a1592745c1010781195e157848b0cae190a160c03305811a5614d84db09be09ca321c087039516ce21584850556020401985b28c171a04321460382c605b409c45db887613e22e9c62b0bb5140e206840f0ab903de1b8818f0b520f8c2578299015e098434186890db61ae42f586110db2174c35b8e8903da031406384c5098e071422280470102009c24284210396183430586810d8216e434a8603001a10040d380f70a0605842bd813d0a9a09d2744c4af053202bc0f54e878b420a8a742c3e30b520dc41f84e8385560b0621582c09d03020472a45618852158273fce310be939f615a83ed07d60ba273dc1210232326a73cc36f014904ee218842d1bf104de09b8165027539de06f8392845b0a5c1164e758b8618f2731c2931cc539ce01682c09ce318b4737c6db0c2139b636985e29cd716a41f184ad06a6131c71c865a9cd3050c1ef4e6787c6064473183f11ccb18d4345c68d0d15398e0c882a69cc3155c0a382669cbf139c06f82029ca3100472884a49cbb113c02982d69cb7066c72cc06b1c3b17dc2e1c6cd0b85327e087806c8a970e8c70e8c9e8a8f152c2bf85469caf1ab42fc4e55804e030c05242bd85560af22b0c5610949394e2008e518d521b2c3484e4f8906128a162c2ab0589393624284a29b63087c6d84e4b85821294721c63f0d5b1b0435646099c8618222ddc6430b7639262fd819a8b67072c30485b31c8f18ec1624e45842236c2045c517021608ea044c08b011119463288e438d9618ea720c0330866066a044c0190022022403e8e3f8256049c0be4e3d885e00dc1624e3b8a2e042c1e04e33830a05841f785eb0db61a0a2ecc6b10bb138b60b0867d0da617b270ec3a1044236c2303c5390a7a165a06bc3fb08d5035606b80d502f917fe2368e330bfd00160cc8e1c800700140018e2c86c70fb41b145bf8b7e181a326c6810c9938e636d86b29c6f1b2c32846478b66191a71ac6471c671b2c34e4e318d961822715c6490ca519be2428e2a8b6f16dc3374e2f800a000434fc44305a916d62da869e8c9316d43244e2d89060c42715c6a90949195e18886570c1938a632886cb0d51180636686008caf16ec32b4e278d9617fa712c44508d9388e3448e218d72174a084c1050212009207ec1070206009207dc0fd01f600924c6c0af018d0a9614982a491ab036410148c991aa263412982471191263646a898d048a239246ac2510486093c46a4e1f85ce0ddc1744e1d81b2137c1014e1b832a103c0fe81ac9c33386c70e8e189c2f385c10a82091aad387610c82091ab9386e10a8e1a9c33386470dc21f041a354270ccd410422361a70bcd47041a35f270ac25701fe04da15fc2ab057d384e015803500622f1a708c1910545) (ReplayFast.packedGroup 6 0x1962192cf731f1610b419d8bb683933dcc5248a7703922edc19283f71f210c967b981c9176e2a147cb81d715ca122c5c483251f093e467b98a851eca2de402483f51f160cbc1928b9717120d0c0418f9105a93e5e7b981c9176e29dc524802b03363dcc5428f6516f217d42fd8e370c161b045b1832f064a2e5c5c4834301060c420e4cf7314ee2924015842d03922e240418e2f0bf6173c3058e55172e0cb41628b629c5f10b4308c02b033507267b98e2b14ee10b4524802b0d3e2b940cd80810bea17ec2fc8e310b9e1ab40e480a51caa128c25284af0b3a18442df4e2b890a120c572869f1711000e1a180031c5638ba7cac421088612f42358eeb09453e4e51a804916993e4671583109f1f18342e78abe96a300d40158a2695bb02040418add0d3e2d427c6c6470c760b1222ec48b08ba190a7c5c42708662d8a103c29b053a03641034f89809201b27c3c41509f13e1614d8f831e962bd4598c20d051e2cc27aac10f1ea93e0e14d829d1f0308040ff840f003606b25b5c29b053a2dac7ac8af49eff02040524f7d836228d27bdc1b114993de62fe819a964b00ac2218049053a170434e806d08da043c129851904be2c9234fc29b03a3126404c81d089a3110c0248485033617d42fd85f70c8e1a442e385b50d3e0b5c26b84d509a201b4235846d095a3b742d186710d313dde77d846a9eeb12143484f7383662a127b8c48b062128be1088a2e8d9b16b4366489f87960f3444b489b9136210c1e4889e9edf0fa405b8160906720cc12588349edb01b47b5c5c30bee066a7b4c20f145d3d9e2188bbc9ecb0a747b1c45f00c206b27b0c5f50bf617e471b85cf0d5a0c44052836f09453d7e090806c9ebb020c2fd85cf014d3d6e02d82e692a7021c24583128c2f020c05341e9853a254c12688ba823b12bc0f486170db1044e1488113023a3d7412689671eb621fa7aec291053a254c4358f5b815e3a2430985ee9eb3137c1004abf8102029a55cc4851d2d2a165428ab9041a2afc7abc29b051d3d5628c825e9ea7110c02482d69ea3110c74c4f4f80720afa7a6c45505cd2b4e26b80d307112a1614d829d04023c8426f8a8504422b4a7a1c4af09893b761e58f4293a70a243634295852a154c34b499d85060a244ce49d18b56063476e488193a622044e8836f110d22061b8836b1101274e44489d306da278a7a5c0391e9316ec15e4eff89ca3bfa7a3cc9d044236b21a8c0b706a110062db840093470a344d14e4b8aa2167c0c28ef5051a392a73ac047005a01b473a82be9d7f3afc1534f458282154c1334f4381ea13fc1dd45f38bfa17ca7a0c501049a14ba79fc3cd078e0ef44754f3d9e7a36cc2928e0e9e7b14842958db69e7723bc79cce9113a93cde25686969e6b042c1e24ed38aa23b4a799cf3113b20f344754f31878e0f244794ef189fe14c24fec3c71161241e48d83c7120d27de0c482890b42093c15148a38b421544778489d93ee0db444e489391262844451836d13f9224e449837106de27e2449c89f06d6224a763c0b91d8d3c7607c8f1c9e5f0dc44f24ebd83223af2796c18d1d1216ac737862d054d3cae07580ed00493ca678280c49e4f011c0d34f2581ce05fc0a94f23807601f2730c1f11cc13c8606c81fe9e3f042c1e14e4b9c961592769c59f1da53c76282822c9e371a0c1f84e479c8e04e409b80ed01f5391e039807701f6391a78cc01b01dd04fe07c85051c3d0396072813e9e2f16d431e41cd8ab6073413a4f158c56050c2a8816107620f72789c0ff02693c4616c82fc9e1f19f43424f0d854a0554785c5e70c693c2632b83de9dd33ba41624f078d160fc2782ce210bdd197633e865c9e07031471086891d093c06287859686a312c41a84eff89c2165a77ec4b103d53bee2da85f69df3156c13a4e11815e12bc7084ed185163b4277bc0af01893bd62cf83f09dcb0a2c7724ef38b423bc615285671ddf1afc3174eed8cc21a6275dc1911d753ac675884c49cb716a472d8e849dd716d43554ee98bfa1912773c0b706a53b960c18ee2827f04fc0a94ee386e23aea770c0ff04753ade2568eb69dbf02bc76ec2a51d7e031276dce6d0bd917a62f486d69db30b1c19f4ed782ce05cc0994ed581fe08f2769ce5b07e13b462d082a49d9f12b41a84ecd88be0b9a765c55107bd3b2672b84a49d8f0c5c04d44c98b1a0f0a261c4c90ada130a762c18507e13b0e0c18ec18b560a9275fc5d50c693af62d682a49d7716b41528eb99cca0fc275bc0b106a13ad635b84c69d6718dc35e4eb19d5a0fca2efc5df0c693abe1f88ead8d161aea743c4b103d939ce2db86409cd715441ee4e69816216f2733c1730271396e2b38e4b8d7e1a12711ce851c46031a22ec45d0be5391e01280eb026938ce2dc85f09c3f058434c4e11818a13142eb86bc931b0b641e146e38aa21ae2370c0df09ce081236fc5650852159a07bc29b01ed1b762178e468db70f8c71946d38556392a368c02b1cb51b361498e668d970dac73542c3805a0b0a32bc0870cad16fe14c85be8d8f0a4c74346c1855639ca35cc3e51cd11a7e156869e854f0a4c15341eb853207aa346c18d13190fc61f183f085a30ab416842d7855a0b5a0f6c29903d90c46157831083d30a640f4468185263842151c29305450a8614982a0853f0a4c14f467f856a387a31cc037057d)) (q (ReplayFast.packedGroup 6 0x2e9c1d483b1075e038c0a985e10cf616f434b834f07bd128e1f58e7707322c1c1098aac88930fac1be84cd174e39dc58343d583462f042c785830a863e0a0d1cb650436223c51183eb07c20fb427483a5072e2ab45d380cd075a0ec41d78b7b1d4a2b3c2ec86390c761914320863f1c4e174433a86ad051a128c47d890907aa15442cd8e9b0daa1b3c36286970a5e12c422482470345128e5b2803707d60fb42b48b8b063a0ca41958b9914d62eec53c840d08560c6404c8ae7090a3dfc1b884a28ad3061410d859f07da0fac7528acf019a2d9401b82ab14460f8418385ef14f2020c0a685b1008a011c02582e3149616f417986cf067e12742b445ef87da0fac5b282ab111e0cd419e8b9914d62eec220842b09061a441be88f906d6242a2ecc03701d2176432086388adb0fb47cb453587460e8455682211781086e7cc8aad1f2a2eec4478a2307c20fb4487874b1202245445c8143030a086c1d0839716ca2e9c5d580371d0603341d683b10c7602cc2de85ef0d06197c48c83530ada0fc2059c0b3016a16c210dc915117206147cc8aad0b06163c5e08543122a223c1f5891b120e13fc2d283ef0d0e086c36285349f33160c1f5858f074a24545d58543120d3e5e47d83c711fd3e16484888f0b06163c5d585431f093e561998b9912330fb4480891506d624627c9c1e117753e461f58f349f170fac1f682e105c6103400c83189f0b0f1c4864f83922a13b44894899875a2dea44bc17702d60e8c09a488f911e0ccc44c488f911e2d9444b8a7905562eec16086410cea226418e8b8b1f060f445d54f8385560b0431d8e3715fe19142e88033064a020c1b484ad1f053bf605b8efc912f0cd444c488f87d60fb41968b99111e225a7c1c9f10b52028c0c28f7d93de0fc27bdc5cd0b893dce2d584ad031a0dbc7b2ceb5054d27c62d483711d0a27be75684c6912f0fac1f6889691332e641f583ed1132225e4f78a0506de225a44ccb9907d60fb4447c89906d60dc4447489987d60fb44f8836d11313d462d582a09d6b3ad43194f39832216b42a8828913a63bbe77785649c4b14641f583cd1e7129d67a883a514ea29e45418521084a38947b0c6a50c160af27a8ca5903be08745314f35857239da536ca6d1d4a296a786c05b05c5389621283eb07da3d445368ea51c4a296a76ec59f0ad1235e145828511ad0c96241842b06493b360308ecc9cff095c11e489f884a289244dc89f1135395e1088221179d394e2fa819a9c93134c26b82669c8710b40cd4e2b8b9e39225d6c08309063d825c4c45505c92df61c4800905ad2de67298b0896e7109c0cd4a35884228d45b5cefb03352d8e04180a496af0ac4068807f0b612d361fd84a2964b120c584c4bd09452c06135820495ff020c241831095f7110c02482d495cb11147934add888611b256cc20f043a2fb45fd820504c209ac5498be2955f08bc1014a93890a066c73f8e96950b145c79a4a6b85c20ba402d830494cb00c40158bc894bb10cc01c819a943b18042fb498183063c3234fc11900d919ce31b86c88a53169c15342f185e211f20e4c1ef039210cc2188b6a89a3103c203847c864b0b1472184a2852310d423e426585360a747ac420785360a7479040138026006c03e41c99e9607bc14d829d023b3c845b582211525033e222846a8007000c0e484271f0a2a12001c32d00062a1406781c9084e099408e802b033617d42fd85f70c8e171c2da8186823b047400181c9084e2a1414880350062081c7c28f8306762972103c003150a0a745848a4d155e0164103840f03590a460e4811d084e2a140cd85fb0c160b147be83371ef509960018a851eca09920c3c443009211ac035836f05a904760018a85030e1a7c08e8291090a3e0c56c42918392000c5428f651f2a09920c3c003150a3d940c382659f062bea0f4ce570945061e00181c9150a04747ca84831f062bfa08eca850006033e7c18b008007033c19c800282273de43574003830e000c0e48427150a0a6c148829d03620c940d7819b0bea17ec2fb86470b8e16d433982ad088628d450e8a43163a012403684d108da11ac16b810f04aa093428c84ff0a5207a4089898104ca047251ac443143712f42354673800607242138a8503620c940cd85fb0b9e171c7b28a3b14d62dcc72a80c3000e01aa192c32d019d061e0c380030392109c5428f6516fa110c0d88a4d00922c940cd86470bf617dc16b85c70b6a3e2423683cb1759061e19b80cf864a000c0e48427150a3d941488a3500ca066c2fa85fb0bee191c2e3860b0b6a1b0450d8b4d14ca3e4c15684431f122b7416b806b08da061c07a85b1017e033c06985eb0ce63b7251ac0030392109c0cd80030392109c2fd860b058a3df45424a258a5611b2192c003150a0c947be81c9150a3d945a68443084e01240cd85f50bf617dc32385c70b6a0b54035846b06de0cd45ab432580060724213819b0392109c7744003950a00e4018802b064a000c7be4325950a06c45124003950a0cec0d8802b006200e40e48a851eca28d45128a3b149a0cc41938a43000628fa0e4ca8503623dcc54281c9064a2b945db833b1f092b967b98a4903920c945728b630d8219142fe861095cb3dcc71581c9064a2a147b28b79149200ac1988327172e2e241a18f9115ca021c7c583109f2307540e44f8b9ef2) (q (ReplayFast.packedGroup 6 0x148455440b5953e00cc00f8425058a18ec71b860b15360aec06983ed07d63a9454382af0946285c04e83e1034a2a440ec8ab1067e120c57f83690be21b4c19285550abe12e405a41d98c7a16d432285d10c7638dc04184a3066611ac0ec831106fb122c0eb8a8883b339e455141a5953e00cc00f8425058a18ec71b860b01a6020c15784a303b217c4188837d153e034c00f84a300661094162860b055e17c42aa82bb013a127419f84a300661094162860b055e17c431d8e3701060c44192836907da0fac54d8ea5150e128c50b83e1097212ec05ac63d0b6a18ec713846d09fa1a643308353016a02dc0d2437d8aaa09e431e85b50c8a174401984250106128c50b83eb07c22ac41998aa3068a11b423585a309fa0dbc34c8697014618ac367814307ba159c1be836b140d0766241848b1562076454440d39536007c0bb858307d605ac2c78aa901a62a5c224813307422ad42a18521141a280c1e4890c81a7007c1f683eb15363a94543808309460aec2128033058a18ec7138e370cd60c4c1ff84831562147455a8397154a0ccc1c580d314d600240648a8b081e080c11281a68a3b020c019801f084a2aa4162863b1c6e0c3c31e85b507da0fac54d8ea5150e128c50b858307c2163c274851d0a42150c5148469141a2784179836b154514762118047004e020c162863b0c8a18f47138e370b9216d40d381a506260c3c035846d08d6140405b84af0912030c28e8eed06a5128e1f583ed088a110c5438ea5153512661f583ed088a110c5638ea516e10fee1ff83fb16f90dfe1bf82cd0b610f561f583ed088a110c16acac31d4a2d3a10dc3ed06f107de1f583ed159a3a945bb41a387d60fb456b8ea5170504561f582c713b1044626f80d9040902b621385ba803f068c08880ad01ce007a056c53516ca10cc08a8aad015a14d45b281f714f200cc0d1801f072e2e9c5d580cd058a18ec33583870792252a08ac3a5034504461d28aac815b068c00f83a5155a039c29a8b6503ee29e401980ad057e19142e88616815b068c0568397174d02b60fb8a791716026457380810a6a2d9401982ab0346007c51183e1074a2ab45d58115022203341948bbb1d0618ec32285b10ba2020401985b3014e02940a385570d7202b471641f79756068c00f83a5155a14d45b282d50c760cf45dd842b072e2e9c155832b066a2e2c5cc848303ee0f241ea84410d220df4073894a83ef14d45b282d50c7619ac0d183a5155a0e5c5d380cd006e007c51183eb070e07dc24c821b01ce252224cc3eb07da039c4a2421b819a19ac1c383eb07c2086c1b58a0a85ab14d45b281a3074a18e455642cf80a6113c16a421b8aa2167c1e4818b0cd60ac40668111071202cc26785eb0d1e1b641a28ef48347068c5b2821b1756163c2c18543059e0c8c5c542cf88922dec00f8395174e0eb41678343065a2e62167c3eb07da27cc1638e248437292c0d18b65003e0e8c5d58119155907de1ec814717160264194832b15ce2eec2d98a7883472f042178f4a803f007c5d38399059e2ab200fc01f1716086c0418a79094618ec0fb853516ca10ac24182af111e068c55683a51782132c3488441066a0f520d1c0e30346223c0bb83eb02d60fb45d58133075a2dec02d807b05c5086e251863b1c6e07dc00f8b8b0906068c0bb816b0626086c55682cf174e2eac24c8132859f0fac15c8e77072e0b3c5834499911e0fac1f68499075a2e645bd82f31e19086e00f8b8b03ee120c29a8b65094618ec71b831308560abc4478399174e2eac1bf837d075a086c5bd802d0d22292c220856980b639f2251c1f70a6a2d9421582bc893307dc29a8b650856223c1bf837d0932292c251863b0579128e0fb853516ca10ac00f8b8b09060abc71b831106862dec02d8e7d08821a4224cc1f70a6a2d94215801f1716120c15783eb07da00b4360863b1c6e0c441a18b7b1d4a2b3c02385b088930fac1f6849883ef07dc7c98a7883ef2eec22481f68933016c17782e2889311241d08b6488930e94556802f003e2e2c1cb8ba7019a0afc31d86451c62174c0748151168a0a3c0ec82610c862b9a0fbcbbb03ee2f0400f8b8b0106223c2c1858f07da0e8c1cc8b65174e2eac2a18033085e0b1431d821b06fe11245068333113a2e62224c4ed078e283a10dc3ed07d6223c1d68b7b1d4a2b3c00f8b8b055e068c2d88045008e0b8c03d8a4a83ef2f0419b83a91c72128a00fc21b174e007c1cc8aac803f007c1948bba803f007c1918b64803f0fac15b821b174e39dc58383ed03ee0c6400f839309ba0b3e1098bc083ef10ac155809915ce12141958a79005e02041f582b704362e9c73b8b070196223c20684150726006c16085b31cfa18ec5bd85b1059e07dc348421b84360cac53c43d587d60fb45d58a6b1131086e10d8aad06522eec447809915ce121415883eb07da0e8c1d2831d16ca2eac5e0842b05820eb4265863b16f61a442208a6a81330fb404c849906310d3e26f82048437038c0d1888f02ee05ac5d58133075a2dec03d8f8a83472eac44783eb07da068c15983a307420e5419c833706460b1c5568bc11f0a2e9c53c8bbb17161124158837f075a00bc041848308522dec17082e30882011471941a38436223c511858307c2163c0d18bc11f0a150c2a8856d07aa167c1e388b70e8e050c0c2828d0946) (ReplayFast.packedGroup 6 0xb14066863b0c8a18f41c483870c8e17442da84cf0aaa0f6416b82d100a201341a5833315a2029c0a781610d32149c25d846887ab02341658463022a0cd417e43279576084c56b4115811a160c2c784630742150c1ea83950892045204cc08d055a0b2c0fb846301322adc1938a5b016a0ca45688421090a12641d0839515ae2b2c06683ad099610041c44499863a0bf2193c32706420bf223fc08d0b060fac2c784630742150c1ea89d9072a11261d68aca87ab2b5c2908acc836b088410b83d515ae06d459743d5842e0f5456181b5162d0f5610782170b06163c231843d03762bb40edc549015b137c27c408f8c9a17ea046c3eb08c60f540d2808d113a0ae473b839f11f208440d1408d88c60f5405a86d3011a1d2c015842703ee0ac405681a3099611242ec847f011e076c5b8444987aa118c05a86d307d60fb475281e1015a068c26582b108c60f5405a86d3011a1d2c015842703ee2b442ec847f0906023c56340ad85620f5423181a5015a0e9c16a40ad811a1d2c01580ad05850b561f583ed05a9104e0158b7287ab085c36c8909011a1d2c015820f11f23e4444e82b1035e2b1421381f707da137c1ea846b08da14642ed8ad1097a2b245b985fb0c160b0c56182eb06f10f56046874b06fb00ac179c4fd0d4d023644c8463011a06941f683eb1d4a112456185f1084a00dc16282f3159218fc35686450bfa0f54206837d1c821b4a1bec425011e2b1c19e8b2515a10c9610e8ac0811b0fb41f58ea50be20bcc5648449158602341ea840d08c6038c05a84a30da62b440478039097a0c94563408d87aa104c208840d03ee0fac1f684630346108c26684991d4a112402d8ac306fa038c046821111f10df60d183eb034a0ea473b821311f1023615580b5034a1b4c01d80d9011e00e40128ac7058a023431d837d156d13361f584cb099a227473b88f8893312640d141db8916120c57181db170112661108ac507aa103c23181a50422086447c86d9045e23521eac569113107de2318441088a110c0fb874b0ad212640d285bb0db208641ea45bb8ad2241a24cc445088607dc3a58ac5042e06d436c439387260ea20fbc445088607dc47c8463041e08440d283d5874a068a0fbc1f700ca110c222844102ee160c1f5816b0b1e0fb423183d50db204e42a48121043214ac47981a309be126475283a1060112660bb858f158a08f473e801b04050f5622184450b7624242dd84df043a11142218f91113a16ec06681f7023200a41fe844107d60fb424c8ea51cfa223c1ea8ac1008a006c2e086d30b620814040826b156d12660d78ac487ab11142218f91113a03340fb811900520ff422083eb07da3a9473e888f1582011400d85c10b9216c4102864504d60b0c55b83d5010e0c9c24c45bb88c600ac0d283fd0b760b0c48045bb87ea16ea0fbc443088a07da484c221034523e61f583ed11f1241e0da8ac492030e8c1ea48f995fa3a9455d489d87d60fb45658ea516e922660d88ac4911f39f4022806c8e970fac1f68a3d1d4a28aa36cc3eb07da2c647528abc8da70fac1f68a6c8c2f00ac0238f6c8be30fac1f68f0c8a6b00fc0bb858f01b2001411e812f01dd128e0d280b503c214d20d2c0b514b206940f08ab0834b02d452c81a506562a7a0d2c6d90da62ad430b801f0946109c15785f10c160694551874b057a2a5a3a5c0b5066229620d2c6d909462ad430b82af0d2616d425e81a508d1023e1f6808f06311b662418485153e026454446d3803e1b4c1d08a968da700e432fc427015a0b1230bc3eb099613345528f35151517ce24186908adb10847ba453594ea0e9c53441139e2e3a6205ac0b5003e14d408983ed084e00c40cd85fb0c160b145b4831b173e157e16388808227157c05a801f0ada044c18e8aa28bdf011c3684113890a00c421381128bb317cc5b9456d816a157c2b6801e8227044c584456d890a00c42138399074a0c741918f4916be2d6c5b783d50562132c5bc456784f2078a2afc0b5003e109c04c83231e962b8229ac329016914767bb819a8973036407741d986860b3a069cf17058902d605a81d901a614741d184b9090600c400f84210732066c15785f50bf6182c1628b5f16de0f5426586908a3b0e9405a40d380620e9400f83990a3a2dcc2fd860b0746034a28ec1bb1722086458d44b98062007c05684b889fb17f45b944b9803e0e8c5b4842505890e0e320867507a5076605a83a50062007c21383a303b23d245b741d983b2087c10881df15e507661d1801f1f220e940eb8427006207642fa85fb0c160b145aa8b6f16be0f5457082af06ff132c1bec48b0d2107660188b7281a72e1c5aa8a4105620b0a05ac01f153e020c05a80d3152e109401982c50c7638dc0ec8aa306862bfc188837d156107660698a970066007c21282c50c760abc25183331562120c0ec8a8b1f222a94019801f084a0b1431d8e3701062ac4241831307b2128c32285d115fe0abc50b80a506fe00cc00f8425058a18ec71b8aff069a0da432285d10c8e020c1f082d70092014405381811e0a031a0ecc69109ae133455283971569034e00f85830b1e0e8455a8aa90a8614841ca8115075a2a9205aca9f003e2a6c06980b5152e076419b8ab083b30fb41f58ea5150e11245148047004e0e545528083055e128c21084831ca616c41c18690834b)))) (q (q (ReplayFast.packedGroup 6 0x288c4a44acb8b560a9a4dfc9bf0796238255bc4331e95288e55b825514452b262d584c4958f3ab42614ac58b523ac2557c1910b5a0fcc7328ebc898316ac2604a159d663b024d6c2b505660c024d5c2b505660bfa496c9ab04fe0a2c49649ab935609f44a740df81be0ea24ccc55102860f724a8c115133125265578746925f252413f828b125d25264a8827d135924e622b8948864f186c19348738a6e2852200c16d02e6026c07d41578802055c133484b80a6069a424c84910960a14439412384a60f34091428185020a0c49c484984fe0a2c4244ac189da166c0c6825113a62aee3398ef0943732641078d4090e306441f9486b84a6236a419c87110660954126886a90e321fc421824910e1214e144828710a525c62c68a1b05a125be1e4897091370f341e5896e85b7043c44d406385b6018a536cc0914da36a255bca2304961cb2558c0311c852abe3e982490f452ab62d582a2933f24d44cf8285138d2a8e1068d6a940b355c1088dd4920324045028aa3122128161e683cb14092a8e1e38904953f137c1014a898b4a169c4e1438f871e0f0253cc191030a062c456429587ce0a5253acdf304223582536c11719a111262248a6b9e663cea498c27b050e0a244984a6591c205fc49a4a5b8fca1f7c1e387d8932309444c84a599d2a115c18049d7878e26ba493c2870512249a2c9c5950b12164c2c089d69497003c00880bc9483037413681fe946b07c478e49d788b206b2273c9e9078e275a085c10b09ce08fa2f4c551028617a236dc1430db5288e398824d0f1928860c182870545241e2078415096d17a60a985e91d351a1e27c8e188247167c0738122871b0e341e0429589fe0a5201fc03f01dd17760ca8199047114ce74e8532824705fc1f786870d0a1774736890702451b3e367856488a3114423e4a1f805639642094a1b85b22832168c4b505a1285e318861b0445285620e8a0f85720ad41de44e783320ae4273841c8ad7139c1d44537871a3a2a299c5370ad614ca506c38d0779282e1c68e3a941306144254a038aa2050c2b285e902a527ce085823e93c316042c6854293b33a841f849d58d7e3b724e6c05b06c126ee0b6823e933716a41f9494b81aa04324a4c2d9096d251601584130092396248cc10b0479135626a8690913b037444e491583061b1e14586c6921f19f4317490b806238ac7bf49099cae2f741078bec920f055c0a945c18b3e1702480ca11122e0f2450448f991f2094c12388d291f3266c122891691db238c12989c891d300f403e489f93760db44e1489d84da08122f2c61b0bc9226628080f31c3d223e2d2818b079a0fca39cc5c70c191cde2a886968c9b18143268e5c8d03004434046dd8a46383217ac2f500b62e22369ce9d07e51ad636286b4897f1a2435b84be8d03006403e466d80b60b92155c2ab0db9019e015806688bb0abc22e43d5831a0f5231fc031146917c62108a1a8bc7108458445d9831a3b7a2e0c2830bc50fee22883fa859b063c16645bb8062066a2b8c033058914d6222889e8a4f108459244fd85323dba26bc18d1ded0f660c78ee2820f041c1ec44cd81fe39fa25dc03914c912ce1428f448947060c7684499830a3bd2160c2ab05810b0e15582c288ff16b43404469885e0b12224c5171e3d1006280822c87f7123421a841c87b701740be43d9835208f21eac29f1ce216fa1dbc3b71aea088464943b78422083c67040679ed6019a1a9ceff04090d2e39b873908390d260c1818d031220ba193c1f104450b46259841c859b02bc1b88f02843702c41b784ad06a506d625689f0830f050c0c28154822b092c1248912809b0e8402640cb875a2b4a026c463009a0262064c3dd0ae216f2026c04d03620e5c06480e302d605dc099808d0596118c1808115084a00dc162863d0b6a19142e4863b0cd6191c1f58187023229141d680cd019627520c3c647006e10940468a470436061c5ca40cb83160b2c0fb83e10b1e3cfc08c83c908d2291450a82d1071212b41b585a9099e134c34b8f1a8193038c0b58177026602341658463060204542128037058a19142e485d30c7601342c183eb0b1e0fb447588ed11d223bc1cb81b5019203340658ba516063cc426f8aaf0a9106d616682ad07c203a405985b1030a050c18581b51442291c5d28069076e0db404f8f28836b0f841d983ad143e38b41ed4115811a0b2c0bb83eb02d6118c5b0811501c606d451c83010266046447583ad072e2d7a0dac1b5022b118c04cc3a5034901460ef8b28809b2b34026805108fe2b0a028c08d03ee118c212803900a202d40d28a5b01320e645654099855a0eb4162863b0c8e19ac1fd82d70d22012426584d714562b5c29a8aba80a300e4212804d011a286415681f707d60f841f682c50c76191432086470cd6174c33a8115064e2b2c1d68389070e27344ea82d7099e155405980510692039c04c434981d20f4c2938143030a05842de86990d060d241f8432787d60ae473b8397064d04561f580cd01962b2c79a8aba8133013404683eb08c624ec2c1858f075a3a4456583970a8501361f58463009a0ae473b8abb07320694109839715ad013608a8ac3084a02340fb8acb075a013433685b70c92190416b8001058901360468acb075a045456184250596118c17e8099158e28640fb83e107aa296c05a802f0106) (q (ReplayFast.packedGroup 6 0xda41da847b103a1dfc25784c70d7a18dc1288aca8db706341da459b93560da42d4859b10e20ed22cdc9ab06d216a415a82b30602118c34486b7098e12b425783770ef512c6227884a876b1f5c1da875687df0ebc1ee43b9831e0dc457343b58f9612c41da87d30b361e343bb829907c606141dc83ef0d162f0434c44b19aae1dda1dcc3c7079a1f0c6168730876b2ddc3bb82990f960f8c2cf8185190e1f0c3e381430aa20ee452c87bb0d761b6c3df84b10d320ebc1da8e2d07b91b6e15982b5056e0ddc17e835f0e0a118c25587cf06e2131a1dcc143190e1f0c0c283e30eee0a641f786db0d0619ec1ee83b90d2e355e25787ce96ef1ddc057870496cb2ddc5b24c0981e60a5c76d8f248fd70ad415c83e707d21cd460487ea99a3334440e85a9104933462d185a510311ae61b683710fe51976767865d0d71321e2858a0e8f1b0ad415c850109fe1e3454287c2985b0ad415c8c0982020efa5e0c5510f8d2efe12d8f12977736b410a8dd493ab0ca41b1435986b2292a363c18513b1145e363828b13aa18ba246c48d091e165a091c28d0245042e28b810a9767086410a8ddc976312a4253841c931710147c348d391a609144c54b99820a2e621c7c50b071d2eae2c685810a911b7636e8e08974f0dc42e0498b8486238a469c8d3049e262a505c2b505ba282c20e48fd86da23f25d2c1011733142c1e04b7594022dd24f9c51713e52e467c78ab8944b111451245b1808e3d7a1c0c0490562191c2d883811ea52df622f81af011606b2353ca370d4d2dde108821f0442321a5b2cb65041e08746ae4b65996a083464b4b3f8a1a2dda582c18516fa3c3c1ee46af894a28dc357492b92620a044954aa785360a745538bb1167e3d645824b3f841a3d5c59f4aa785360a741108211154e3c845824b5383e235025a6c3eb1e012b1e0b48175026526062d0814313010f7e1f88f0f07bd0a0e1b88ac71d09055e141815693df16a478343f3895e16a41f9837113dd2cce23984790839252e4a5817c966310cc2138d9295ef094414484ed04452bd603d813695bf2ae471885f51561047608e829b1661047614d829d023a2bd20f4c42d03d22ac2559c0810b610b861f583ed05da0b82367c3ad1ea5189e21384131df62b720abc4ed0aa6166c0f882470d9e18743128156864f0c9c3134a0189ee13d420e42e188aa0b821b9c37307d20f941f189f4931b06ec18243bd927a039c4774373931a0dcc1f283e306d20e5c1de82d913b926361f383e307ca2802334c6d70c6e0a92287c6730a5d107e2c0857f16c90dce1f483e507ce0f8c1b48373140227d433483bd877e0ef40b9858d06c90dce1f283e313ba0f8c1f2880707d227d41f38a0105720dcc1b4841f12e20d940b984e3131a1634287835f062a107251bc5fd15611146228847d08aa0d92351c3e507c62772334c41f13b915860198ab30ca20b1220fc3e907ca0f9c1f18a0105b227d21bac6750d450dce164841f06e60dd40ef821f16650dd620f837316ce0dd433486a906562d4c24181dd0ac22cca334ce370c720cac5a94375883e299c20f8373080e0fa41f18a3706ea19a42e8803104423dfc10f8211152a2b7c5998af701b22c0251bc41f087e030c51b4b2d890a3b22559c3e907ca2e92539c39914e5294e26583e507ce0e1251bc1bf146d199e26583e507ce2ac42fa866b070919961f283e709963a0c739838486e70dcc5d58b2c86e719941b9463987d20f94241830c86e706f45df863914a60fa41f1837306ea12f45cc46658cca06bc56a46658cd217245c88ab30c72294c014804700da04645d9463997762e9c33386a50cca1aac31c8b6d066e2f1425e842108d60cdc5e2842116992e9e5d38bbb83822efa5d3c3e307d20dcc31c8b6d097a0cdc5e2463997222acc1f383e317562cb45d986390c8219d41e88119174d2eae5c882171565107e20f8f4a974f06ec5294ba581060c3a5cfc3e507ce03341c34b99978a030c0f08a80972b01241694b91956e0e8c5b64b8b83c22f120a2c04700d902167188085039605142d84b898a5611c25c3c48306252e06013806a96fb16a41f844e38a260f0a1e2c50f0b2e138c1e244d989b613642cb4abb831a169c55d82a6964702dc7434b2196462c840be4b7b9cda18bc14f45078a12141c20e4b79895a0dbc2624b55831a2d525bbc25b1da92dd6285854296e3142c5b2c2d9131a05cc1b24b559d7e031a1f9c5a907e52d160df854687e7063c1b883f280e339146a5406f80e2000403749a988b6165a4cec99d13512c960c68ad29613063415249a9936e09ec4d44b0788aa11f24cfc2890b423bbc4fb404d809a007a496c92d133d2c0e01482c4871b143c1c64a898b462a22506c50f14192bf62588ee695b300b423445378a1e14da48cc517123129960188ad894b30f9478a49ad935a3a4a4cdc9ad14b1177e532899a8217042c71d4125824a177c14f4ae195c22b2a4dfc9bf13892b9e2d48eaf098912fe2d484bf07e12b8e22b8357096d2b8675984c095a73b047598ac8810f021c7b84ad1884e383a567c427085a10cc6fa4067808e019a466c5a91ef9092e12588cc822f32f408b8d90959b01240238c2c92a300d45ea434986922542532c5a913dd288e2d58eb51d852616126898492a329e453248d18322062439e4115822a254412a88d09293) (ReplayFast.packedGroup 6 0x87c10e8c57074a307a0aec21f043a316c1d28c2282a71cc415a82b908fe020c0648033057e18ec3208e370cd61ac41898b87061e0fdc1ff84870912054c6e58dd706860ccc6e84153830a0f9c1d683af07162cdc06680d102a632a42f083a50d2e37342cf84f281930acc15a82b91b7a0eb46dc402f8766005c01787f9076a057440c81830efe0a640a185ab054a0324057871882bb0a2c410402f87660ed4017815d051620120aec71107b21ff2017c017005e0ed40ae82870df60f643c1415d82ba0a1c15a82b7052602ac75d836906c21c32154c2b50572312c1d68c4c852716b4149818502860a94064c3e5056a0ae431a862d02c203241d88dca82bb0614057815d050e0f64414415d852629641f740b385660ad423d82fc805f0ecc00b802f076a02cc402815506d61ff20aac28b0b5a06140a189d907e2038c3428e390d7e13a428b40b38b5a0a4c0c2814307ca0ad415c828708fe02cc0aa8dcb07620f5c2de83451e35055606483431e3502ce23f82b5057202cc1a683d71b9502ce0ae85ad052606140a183e5068a3aea017c14305520acc15a87f9104215441da829303060a2c23f83ef0bce18ac52c815302aa0f741a6802f019a36e4059863b0eed0fbe31a84a2868f0f940b085ed0d3219f41f7434588fe0ad415c8343068a0d1c6e58161075e1a6223fc2b5056e0ae46e383ad1b9d0ece15a82b705722a1450783bf190e30b427d858d01e205cc1b38949070608b431183b30e8e20443fa876f02fe050c27e878487670ad415c8a85190e30b44a483b3079a1c9c61683cd056a0ae41df8173056e283c2c683670e6a1cec27d80f1070608b43118185028613f439443b3941e13ec15a82b9150a321c61683bf129203c41c1822d0c4605cc15b858d06ce1cfc40487ef0ece05fc0a184fd0efd0e0e15a82b9185a321c542872d0f460f343cd42a381621c6200bc017190e30b43e380238832102415140178832102400b851900460a8e27c8e388047005c011875f078e1d9a011c01701c609e41da82510b4e060c15186310c6a186c2f38af709e2205200bc2790046005c1c182410766038c07783b50ae2096c3b7847f0c6a179c278881088ff11fc40e4571876a038c12082790ae21d7c0c18b7b0b3713c43fb4571876a09e42b88f1d0ea6060c14f86350bce13c43cb4571876a09e4311861d0bce18b42cd84f10ee6168415044f18306050c0a943b38706090420c84091c7213a427c84f1076615c42cdc279076a1fdc3cb8f1d0c3a18b423f88088ae30e0c71c84e90832102427c84f10766090413c83b50b36179440285711e39179679c85170daa188478e87f88b371e9c79c879a8ae3187c30e86bf0c5a11fc41085178aa216842b243b3848209e475183b289e338e420c840909f213a412082790046080c12d83b3876a0ecc3b9874d102a039c0a182230bca3c921d9c3b30aa21d8c39d80e7142e24521d9c5a1133e159439386d70c6e24521c1c3830766122e3af88050e221fe41da8ee50ff90ece20c8023040a09ac13082b509e20e9424585170ae2166c1d98c3f042e307a2cdc2b5056e331410b8d988ae3348c10b8c7e8a2f0acc15a8d89042e32da245c3ad09160acc15b82b9042e308c65d8ccd07663202278c41900460814135826105660adc15c84f10a2e0eb46fe8c5b1a760ecc6f7451785660ad415b8dfb18ae378c1d98d3689e30acc15a82b70a2e10c410c8d99187e348c2788d888a2f0eb410c848a89e315c42cd863a89170acc15b82b91b3e31046928d8f0767020c24581cb0c123d3a1c1c2b505720e0c3e583a5076608643e143b3856a0ae46b683ad1acd0e0e400841708221efc204841906960ecc1d28ea30f260acc15a82b9100a0ed41218d511a8630c46a28d4909e20e0c2b843b38ff238e440284e91d461e4c3af8185076612741da82430a2d1f2e15a82b90f96085c3e1cd45075a35223dfc10f0f8e38e427487c307921efa3e5c2b50572323c1d68c8a8f7f043c3e38e3909d21f2c07387630f7e1dca3e5c10f0f8e38e427482790ece2024410817f1406167440c47c78046005c07747c3900a1fdc3dfc551133e0ed21d9c2b3056e0cfc3af87f90fee0da472540c98cf60f9c1d683b301911eee28682388ca3194457f4777886615c21bfc77706fe106401184090566005c15c87bf09f20ea4077812f0832008c15982b70f7608641048d711bfe37cc1028f4f04c209ac31d859b1a791eee20c802305660adc0388d91040a3d3c130826b0c7638c43dd47bf8832008c1598ab70f7e0e9465e820f042e35846c8825904051efe15c82b306fe008c00b8df3075203bc09782191b211eee6d086431a4d1dde1598777156e36fa3c6c28b07691dde10a820d043a2adc1bf82b3002e36446b08cbd025e12e2398c2870769166e718864286ff166c15982b505722adc6008777150a1f6415c82b31bda0adc6f282b51bc20aa41da87e30e121de43988df10c4e104c213844304a22aec2fa837f1e591cc615981bd03661cc46c847778566106401182031ac208441078df3074a32f23abc10f1f111cc6127824304a21ccc3c88b3f0fc910ae21586c08e0b12bc3c246db8b0e15f42a2459b876a0ad415983011356166c40c83690b5a21c434786371cc611ec12888248b37166c2d583b48b370ad415983011356118c2cd87190db6))) (q (ReplayFast.packedGroup 6 0x30cc0f08d5a844f06640ca89f3032e04f413887dd0fda1ebc3cc82d904fe098c2808d5517ce189c6ac41e58c661adc31a85d50572065c564838309ad051e3e6870306261d54146838b0f9103e615c8299033206540a381e5044e1c0c3e687c1015e12bc2ce83b307ce1eec3c5850501f209a41898e1f038a1d52189c5510f8909a60cc8197027a09c43d481410ea9089e0f282890332065470c83b309d21eec13381991c32090c1d28a1a83cb051c15c8299033206540cb87d5104e1c8c40183b3015e06341f387bb0f4a090c07c8acb0c6218d43108161146a04f413887b6828f06640ca819713e60c4c11381e5027a09c40a387a50f6e09ec1da41478332065c0ca89f30626089c0f2813d04e20a241d982690f12051c3ca42698332386401080150486286c1cf8ba501dd089e0cc822705122bc41048b10844f0f8c40f41e5862606640ca89f305720a640cb8227104e1c8c3d284af0b5606341218acb0c6a18b411581e50d2e09ec2a682730f6d089e1898199032a27cc14482690306128c31a862f0d7e386427485170f2a079615c8299033206540cb82431a8233c468f822703ca0582134c31305120c4c0cc819513e60ae414c86f50ea209a4057818d048618d40b08d41044e33c2189c7d50766142c3aa8199032a27cc3c58021002a0a3418981010e5e03bc1228a1a8627066470c8397078108ae3168e6f0c6a0a64057818d0b7e08ac0b042698b422c2425186f484cf1e9413383130ea1099e28b8794838f099c1bf8268833f0ae40cc8195032e07c468c8ceb1ab2099c5f381c7033e104c01580850be90ed61218b528767106c0cc840b0d0d0c3e0cc8195061d0ec61b98b3a831723443e4818b0e5d0ebe0cc8195032e09cc138858713750e2e15c81971cb60b341c1c49d013a078a1bfc1c704510ade0ca82b686cf06340bf4347868e1c5a1a6c37106de1fb21a5c3d91d760d1e1b5870a868b063456542b985721e02189c6d70c6e128a15cc77d05721d3a187c2590f750ae63ba87871dca1be215bc25d08f6070a15ac19904223212159c5a716a90a8e222842708d90a5e28484608527168477782a08507074c13b4213830a060c0c0887a838b060c0c0870282ff16ac7b24017802e0dfa0aec3711c2105561b38378816712bc0ce81ec8157143411e402f9c6a2b7200bc02f002e027405587e30e120b343bc40ab8fbe00be00b80ab066a0acc15a802e815702ac245801701660f243a1809d0de60b3439440b38156122c00b873f0796207419a80b282a7090c4e940c985162602055c2b5002e0acc19a80ab05fa06fc17f40ab985a321c0648732814705b409a4023874a151a00bc2b3056a054c0e280170fbe0bf41b48153038a005c15982b505fa0c041bb80650e321fbc4108767030202c40638e210c66128c1da40178046005c0f782b3056a084c0aa80a3060201940ae818f1d0a1a2471080c7016202bc0bf40a38b520f241f383ab14b61ccc75187910fd21d6c3ed82970a0a12640c285510d06028c055869682ab0acc15a82fd0fd21d6c0aa87da84270dc40ae415380460f9c00b81ef056a0adc40c83c7079220943a187e31d4620a43b5880d0f3e167c0c281430aa20a5c07c82130e3a05540a986b882ab05541da4213830a0da41bb84990e3a1fcc7348682838b118c109877f05260da419982830d661af47378637076a1c642d58e89161207142b3428385060a8c26342a98b56131a149c2130efe008c00b81ef05660adc149833e854716744104293893a0a0c23182b3056a0adc38c80af0fbe0bfc032829306de1fbc1b0835f02de05cc2c6858905461acc26083b485472024057829905060f9c7378e8903da07140ce8277047e1ec43cd85570a0a1a5c23d8cd08527130c35d85d5018e06043b34283895e1dfa109c4630046005c0f782b3056e0574141849d067e27c425781b502ff1dec1bb8778815712bc25585790ade0f9c15a82b702862c141d885bd01560d9c3bd415d8b520f241e383e7056a0adc37987090e423a8c37f87250dee1c5414b80f90a0a06142a8814301461c341bb815386c20d7c05584ab068d028e2d4836b095a0572011c023190e30b4051876f0e4e0f343b340a3856a283c2c682b705720efc0b9836707060a5c27d8c2d190e028c6688153103a20443fa882d104a1c141f1855106d6057634c868b1d89054e0bf82b5056e0d9c14b83cd10121fbc40c882107ca050c256855105462262064c7df079a1f92051c2b3056a0adc39f87470e761cd43f5874d0e6616940c2855101460bf419f8463093a1d0c1b584ad097d028e1b48ec50e863cdc3414023876a1d7c0118801100a1fdc2d380a304a22452051c551051618d431785e70d7e166c110856480471d7c00b83b5100a07bc20c8409082e104414580230f263a8c1a580e713ee3c2c2cd40238b420a2c12189150c6a18bc3fb85e70d7e154427882130ac9005e1d980230ebe008c3b98023002e054c06482a9006611fc0418767057e1d8c31d86450aa20ed471b85d10322028c75d8ef306da2bfa0a9c289076900be03d82fe804700bc0a98017078e146415a82b910421e3401183a509da37641d68dcc82a700bc1d987f9100a1fdc3c68805030a146415982b902a60ea407185e882a7106420484f8805f0ecc01787f7005e005c15a82b91012054c154815d075a) (q (ReplayFast.packedGroup 6 0x1afc050871f04ba1bc438986f5018b050c79240a18e061c8c2768713056e1bd200ec40b083613e400e80a10fba03e413c8ebb0f7102de2d484c68143056423d830f003a014c1d283a106ee0ae418280650376028405b82450f3a1bf40e38798816f0ae43788741038e1cf2050c199010b351c1078c9c803b03e405b81df03ba0da4274805307da008400e830f014211ec0ac82c7060a0bf40c5833f00ca0b640c98267051e0d74086829b010a05f409e80c4810b1c6c3788703049e0212062c37301f209e415c80af018a1cf46048764818b0ae4057837301f209e41b8818f0f3a1d046048768816f106c20584f88143020c3f0408581060da402980f904f21c5c37886fd0e0603cc09283c90e1e0b1c78840838e0e0dc43ee4053810a020c02987f106da205a042c71b01070d1c029c0f904f20d3404180a1010a0d2c0294085831e16a432d8f1a80a70d3402980a10f7a020c0c782b9095e3adc10d80b715ce0ae4062830906160abc0578e8508120b340da8683004e012421084430cf6129472886a90aaa02141c083dc818b063c2d48e891e0e185205bc0a1069a014c3de8eb701060ae42d484af018a185435d8e891e86131c21080b6818b063c4f740a181421c0a05bc9531c6e19ba029c34d010603e413c805306961c0a029c34d010616a415c84af01f209e4057818f0142014c2628ac502ba3b4c35d86b30baa198473780c7004e0ae41a887bc80a710443de82b9015e12bc0c780b70c2a07b4744849f094216a41f180530cc6175c06380c5008e1b9c0e24053857202bc25780b70c2a07b4744849f094216a41f18eb704360abc0298401038a0b32200c2b9038f02bc20441c58c5203e413c82b90532009c5c88abf0aa6172c34c8085038d02de0c7868b1de9029e0c785a91d7102861a6808301f209e41a5408385720d3425780f904f20a6405081c5015e1fb437687c9103e0fa42d58b2513a20634584849f0c6a18b42ea86611cde1a3475b821b1d1207b42008027008e020c05b80a702c202142e541c581421bd2072ce270b8e16d40d3822508da3d5403640a181420a3c07c40b781e603d41ff40a1903e0d342ce8261057212bc07c827905320714050870b0e261c0c1f480b70286154445182a50cba128431a862d0c56198473786971cd62bf477e844b01c9028613080a10f910396267845c81430ae4057859d095e03e413c8b2513a22c2424f809f014218d431685e70baa198473780e50d1a3a240f680471d2e18342dc82ad04361ba2208c0f904f21f143ea81430b3e392c11086c686a30d4457e8efd1646254c32c86530b9219247c483c91cb90d3640b80f904f23aec3e64347869a0d1a1edc05f07b50d9e1288366864f0c9c73043df817600920c2c143030a0f7a204c371031e388a1a1c55105ae0b4c22383430d3619f47654401818e03140248027010601b47bd80a687ff193425843f588e20fd423743fb80521a7a1c8c457135103861c884df01c1005e00b8bb087ef005c5ba43ef802e2cca1ebc01714010efe00b8506876b005c20043b3802e25c2168c01705a10ebe00b83fa8717005c7954383802e391a07ec01701f903ee00b80fa8213005c0844025802e00921bfc0170839099e3c580f904f2099a0a3c199032a051c3c5418983be03e2092c18902490ade1458516855312bc154406180c22df2155c37315410a561b98b5885030dcc5ce426986e62e4a131c3731745089e2138a6483cf00e415541e584f60a02031c0bb00c5067e73785be82b301ec15b41479d3e1cba07cc2b901f209040a387d5104e1c8c25785ab031a0a9c0f28371103d051e0a381590306063437a41598332065c0ac854d0aa2154c13987ac82b3051c2d080f904820a9c31681bd03760ae414c841b0816056412b825d051213e40cf81e7044e098c38f41e7857206540cb84af104613b469581e719fd089e31685a105720a64113882304c714042768b490d2d089e31685a105720a640f283730d2e08ac2808505044e1ffa0cfc62f0d7e18b42d082b904d21e743d084af03ca13b42b184bd1bbd05660a385a101f20904153862d057205640cf826904c612bc1208295054d098e3a082630f390a5615c80af0c5a18d414c8199032a07941b983710d2e058427d80f1047e1e62134c2b90332065438d86fd095e27cc1d7830f0e1e1c0414a871e833f051c2d080f904820a9c0ac8635033e09a437886350bce051c1448f250de909a6153862d05720a6413481e506e608ac34b4269857202bc153863505321d04079816107c6205a0cfc2b9053215dc257871b0e8202bc079816082b318b4312814701f206f40dd82b90332065c09e827102b212bc3d9871b0dde1d0413f8263033e1e72131c199032a27cc18787fb10460f2c56041598332065c09e827102b6056431786bf0c5a39bc0a385a101f206f40dd82b9053207b40f58697089a0dfc134850509fe0a241c5826317ce3c9c50e838287171e2418787b487071684015819b05121b7a134c62d1cde056415c81eb0332065c09e82710e1e1eac3fd826903c90dfe3168199032e04f41388625032a27cc1c186e50e020dfc37e4383833206544f9862d05720a642d0815b0d2e065c09e82710c4a089c3ce87b30dde0dfe13f819e844f18b47378159057207ac0f2836f06e2089a134c27f04c62f9c6ac80c3097a) (ReplayFast.packedGroup 6 0x10f455b8b16827b160c2c781da806f062c0868aed086e02b40c583eb021a2bb479a8b1f074a2a3c0b8817b02ee05ac59083ed0a320e8458b8037027a0bd458c82bf0c76191c0a181b9157904f62198a31027a2c0c320867507a639d436c410d841a083c0864181907e20ec1e38842821b07bc0c0810c801f003c78c418183de0602086c10d074a2a420f9c03b00f612e20c5c18b03e608640fc418b8316013421b8397048205dc1f5816b07da0e9409a81f51d4a06e410b8aa9154a2a6c5148209075a048454580ad08f623aa0fac217150d062e12081770b1e067411e818b03e60e5c10b8209034a2aa45528a8b09be080c1d0801b152e0714219803915363e340a141f3842e086455a418b8482163c1d2858303e61514120858f02ee067411e81f5048205dc0b5818b119107e61d18ab716dd07d6120858f02ee067411e83a504120e64071816b003e02d4295821915062ea458780d900ce080c0878139112e103c5b785690a6a2e0c1ba83d283e708645da41f18b923e220e2c3eb07da068622a82e8831706fc09c40ef807603ba086c10d1696083458741818b1605c40afc283051d04fe4f3813f11e905760db801e82b706f400f4159884e07ca0a3ca47145629140a1c3ad1cb90436108821f15e503ce1f580f31e6a043455241418bfa297209fc3c913b504f608c811b1461049602383fa821b08845d440f381e62ad41088a8a81e708841078b0e814f011c024808c8143235c455827f1159020605c80bb0715019e06c803e80a710dc2a080ac80430dc4053401d8332065412b8e9e802b311c1088c308017019c0408769030205043ce8159021a002c00e8053068203e413c81990f9a077c0ee829f0c6a18b43158625002a028401081f10966354421881248043202c41386570dc500560cc8021002a06ec0de825d01de24241db837d07e9031e1108c848103020407c808384c20a3a040c2b9095e05640a0810d00ce02bc00e80f904f20a640cc819701021f543d287b7031a16ac7a888130c6a18b43b883e5028608ac0b0869701e615343a4827704ba2d14301408181f20a3c0ac8141021a019c02983410332065c0418081027a09dc2a68589018e1f140a18754818f056c2ce82b9095e03e413c82991ea218b434b850502ba16740a1875d018e0da45b88758818f0ae479684af015e03e413c85d9164a2d540138b90810703e413c82b90f161e543a88f51028e3cb2040c2b90b3a12bc0ac810d0016019c05780f904f20a6404083130f8a1d541f28181027e30243e0872f174a0dec04180c681030ae425780f904f23d4404085750455020607c82791ea218c431082b9095e0f540d0862d1e5a1674057818b02be0f941b9822d0ec21bac2ec8b2514462d5425080808317167415c84af05321a5c2a8815d8ec23b94403415982820434005806701f209e415c829910461e842578159101e0f943e885ab1ea220ac316822b0e6d0566005880f02861db20a0c10d00160ae403380af00a60d0407c8279053206640ca89f3061e056441187ff0fa20f9c0c68f510c6a05740b081410ed905760ca819913e60c3c3ff80f101ea08dc12b874482b303e413c82b9061e208c3e88f511e5a203c3b6882b028f18d40a185510c563c22086c00b03320654120810d0f763a7c3a2824f0fa104360868245049e1e2a086c00b021a051c0ac87b904861e3a0a3c72f04861caa086c7a104861f42041c3710106056440d40c7960a1f22005c00b048209441238253028d002e15c8067015e007402980f9018e06ec0de81df03ba04340c584af0b46002c0fa81c51c1607e435a815c838b168c15c84af033206540cb846708ca071428d8d3d18be38346b88d110103011c04041f5982607d460841f998c2030c263400b857212bc05780f904f21b9c1ea81f900163184061836680170ff41fc800b01c907e61598c13097a30420aec5a3057212bc057815d0a5e119c23281c5182607d625e82b9015e0acc20487c8838b07140f9c04701c9071615c8299033206540cb8ce719de34540f68ad5090a104c30985f509aa15ea040c027010212140e28ae503e607d471941c58c0a18042dc81f90d250396209802b0bea17ec07285f682bb06640ca81970a3634fc7078c111aea0574689418b81f209e437787cd0b4e2c2431886c503161f840e287fb078e205a0e2c7cd01f209e416c881706060da475d418b833206540cb8d3d181e38346b88d110a6205762168485008e08a2086c0f9018e07740ef81bd09de13b40cc8197042205740c5810d1a3a148468d418b9872148461b415d9ae614846b740c7818e13bc276801d014203e40cc81df03ba04961088d4f186204365968ab0818f0074050806700a60d0407c8199032a354467b81df03ba36dc6238485156217d42fc8e311c4e38dc3568ab915fe07c46d384b11b3a0d546d680c30bc62fcc0df8db4814306640cb8d17042234a2033c199032a0284033871f018e1bf474f86f104a60492063c71300ce1c7c12380f904f21c0c39184ed0aa20a4a033c713061e1bf4050801d018e06fc08681250db6019a092c6f5003a008400a86f101de039c15a8ca480cf03e413c8199032a065c0878603026e09dc071870103e20c9c5f28ce90862019a086c30f0dfa090c38140c7814200742a340a18e3603e413c82410e063d4431a862f0bce))))) (q (q (q (ReplayFast.packedGroup 6 0xc2e49d83c712810c264f689410b82269a149c29301190c0e13782008543169c15040b5800602d20a4c40f060600940a4850281fb05b404d80fc8607052c2ae410d821a138c1bf408f81f60094047813485eb028445c42e5842e086466a423b849208ea170c2491dc1048e091888685b7230c44d897881d310dc07484f885b316342c0854485af15642ad83ee85ab16440ba83c284ef156413b42d38b0e0b4a043cd3f010e3802169c49b04910b1607485da857f0c5c1b142bd89da271215cc9b709da26d2141c9a50506263a15acc5d0a46317a159c00905cd08ae1158ca2855f123c2ac837e85272d34289837e83eb26240fa89c48507055c4f24123909a223441b81231115099e79e86dc849b310c2908c4484931454288837e83030b6c0c042478a02233a11fc495011908b61d085468457083c6a742298a7614fc04641f981a22352014c029136107de4c18247136907d612688e083e307c40fa8ddf0a4a376a0fac5230a5637720f8cd871b0614846c041e7888a33ea0edcd87044232620e7c907075d071606c8024837301544e64103869e080408181a2836f07ec0e78024834b26f41248994834702ac11e845308f9062e5d68ab0830b10b42188ce282fb00c4715803116c5035633a83ce812f120c0f4406787ae019a049c097012603520bdc0d1040502160428177842e08246464171841e085c6a5416b82960524012415d8b6a0fd20adc3551d49051e1b5883e812b0254034400980120f6a0a2c009072104f6004848c823f00244a5410d80120f12079c00906a503a600484d881ab002471f40d180123bfa05ac00908b10266004860681130024044408f80120352046c0090b2d01a6004817c80cf0efc2a2405380120f6c1724051897a3932026c4df160100fe1e689c0806f113c3484029935e0f2446d400d899615b2004c00d001201440268029006e0b841d44037809a2a6c1108b8280530034086805300a201342c183eb0b1e150c535801f858e0ea2006c08f00a6002408683a3001e01340068a55147205142188f60801b002408683a3001e00340e28ab7169d0036004810d0746003c071804d006e05dc2c1858f003e150c05a808d033a097c112823f15ca019c7138a6903ce0262004c051009a002407983a3156e2d7a004c08f00a604340068051001200a4026801f0d9e295451c8221074628a2014c00d00a6050c028808f021a002401b8029074606dc5614029801a014c0a1808f006e00a411081708013013415d83a900720afc31d866b02860eb401b80e30052132c1c4800905ae07dc00f803f036e051a01fc3ad00720afc31d866b09960e2400482d703ee007c16980d1070a190433a86b10c8a17240a18433007e09e401b8069023e06dc16b844b088e0f8450c80e9079e13cc2a8859f0d2e0d0c78d40e987d613b41e68a0680d30eb41f58903116201a41e9836d0a3e1b1a014c04d006e295456b86cf02b9003604786470c7600347a7813c801b192c33a85b70c9e17242e98053075a0ab4086808f009a0fac1f6815b156a29540668119005203a4024800d07120e1c48188f700d20f4c18584d306da16940c2415b844210c4514802b1ef2193a09ec64f0bfa01341d18b6f147210c4308410d80a6023c028817b02ee05ac09983a3021e043451c8b5f005604f41e981f10cf104f60268b6f0a4204f400f410d82ee05ac09980e3021e013401f8279021a062c01c8433058a18ec32086470cea056c5d4822314aa0eb436783d30c3201241e885a50d860b5c225852e82b710cc01c82c50c8219d40878037034629141e9852102b5068e2198039058a19142e4875682f705dc0b5808f02660e8c087804d02f62dbc52a8e75034505ee218817702d604cc1d1810f156e28e430b82d4828b1d2c51e81c5003e044e29082a281332e0c54181c50169014e0298aa907462adc5b0408f837600da029c04d04422ed2026c3a1027a026401f8053009a023c0ef8ab7147229a45b08b6902322ac470e8112811f04f40268099072e2adc1d08a6916be2d840a28403087615a45b48b4f1562023c0a14145956e04341d08af9027a007c21381f700a600d40568519014f2dac2364099806e06f419a833d0742014c01a801f159e07dc55b8b6916b612f428e4053874a00dc08681a500a62a2a01fc03f014e051410e8098828b00fc1d08ab71669029e0a281b9007e05ec1d083ed014e0bd40288035043a2cf459c8b35028610cc7c641b9806e05ec0db832482f700fc1d083a507da029c17a803700a22aa454d8aa5152e00e421982c50c76191c0a18171836e2a1a053c03f014e28cc10e83a51451029e01f813d014e0e945a0821d0349029e09e801f007e029c1d283a1034a0fec2e486450586087459a4145807e0e945a0821d155100fe01f8b4b043a07e455a403f843e00fc09ec1bd006d044e0158144807f043457982211522036401b801f016a07dc531803f074604bc5a08b35146614840898ad880a30dec1cb839901e500de0c58037165e014410f8b1280a3062c028818b006e2cbc1108a8f0b1e04345768177027a08f4790826107462c5c0e98adb0b660774530413d8366062c01b8b2f003e108c0fb83eb021a2bb479a8b1f09960ac411080b502e2298458b833d06562ca415e813d163505c61d18a8e827b17cc31d4037831604345768037027a) (ReplayFast.packedGroup 6 0x42e1d2813680f3002c031843b00ea02b4253812300f206cc1e881d70215048e21d80ad094e075c0d883d100f6042e464826707c101e60e1830506020ddc091407580ea01e40d8847b00163a3c031843b03c2075c25384f50652052406e810a80eb11ec0e1830108be018c00584a707ad018e0f082af00ea01ec30184a707ba04dc0eb800b0526070c0c0833301da03ac19485af00160ed403181cf059e1022157c47b0a8d0a4e005819d036606c40018ea70a8e0c14180807508be3d8c25384a9052626b42258ee084cf05bc0f24201842a0ffa0d2c201034907161b38872833306640e2410389be040a12ac24104cd081610c8d78830310d423a837e81a306f44c6407588ae075c25484a7067a0cdc1998329001616bc10280d100f206fc0d882fd00ea02841f088c9029303f41e9407580f201d425484a7066e0a6c0a481f305ba0d72068c33708ae08140eb8333060a0bfc2318475023a0344050841b04320f82068c00b0952115c24e8337040a0d2400b85af06660abc13982dd01a207f44808181095623241d78371068e2b8415e420184aa261206ec20301ba0802243c11b02422f5a23fc19d03850d1e55b8d9683b7119c1a381da86cf15fc1b343af875e08645dd43af875e2eea238c18f141111be157827488cf085c10a821919690fb61f68da088cb06cc48c4461835608f222dc1ab0385116625684af117d115e19b804486c30d8c1b084b505cd114e5e382211795113e49e893b079222ba226cc7104423442224c25f1c7629aa1aec0df06b908ce119826f0119111e14d81fe857f009405c82be869b0d3443e441d997e083c6b142938afe0a4c22d867e86a3030c48542db85b610741a888c4883b0b6c44d896e869b0d3443d435b86b60bfa204c0d10811106625688908823382c6888ae5181d0d461e383cd1181048e0918f6281cb109c072416f8d2a176a09ec9b313d60a2c49f4045837606f41998305072206ec02281bd06660c140ef81af0846220408e825901f2075c20e8329088204f41a889e1082210641b1816f1e41107655b8dc119f205645fa406380c611320f2c92b126207921a6c36b06e221e2138cdd317ee189c6e4412394163a92022c4a903be0114056810b874a09c2022c1df069a06f4085825f094e12a419981bb035e16bc07c839108462204208808102520ca41cc836106c6115c22c839105ce011420e8ab71b8233e45fa844501c9042e12b81af06660d340dd81df03c2129c25483910246113c21180c31102042c5fc43df86de26e20a3c14711f60dbc488434d83760ccc22942cf859e224c1a684ed083502d605a808c817302e41ef410b94d6112416f810a8833106455b844688bb0dc4366445986ce0f02204c4091409114e0de8304816b02d425b444f956e312208ecab7023911367638024889716bc16e44479aa608446e24423956e36ea20ec4330862109c6fb441b956e3712080c101078215fc1494155863e0552149c5870b1a0a4a16ec4a705ba24e406880168833083410f8417956e3592138c27108361062138c21d082d052607c827304e20524157441b841e2adc6a94419956e329a20bc20d156e3222208c3a91cbe2d92204c21f15450d9e2c3858d0b220a4a1a6c2cf06ce0a341a6425392ce094c45d44018a4a14ac63043fd8b4a1b4c2d2852c80a7002403480530172009204ac2491da90246048809486bf036407943138626236c122898281770d8c1af80bb05cd079e22181e683ef0ff412881f687ff087c6cb43fd90d626d207ec17301f90fe61fe83f911c10ff6129824f13890fe61288912864f2fcc1108bd086170c2c1934315843208245f642f59a8608446cb4285862a0d8a13ecab71b21028649680a1079a0a12050c0a105ea239c13e88d8850b24bc14243ed9b4614846d343eb97e2046464e43e1956e35e21d6c3ad1a8d08165d9820487bb05a40ba813887b7059c73342b388aa0aca1eac4bd07e90f4e124823c87a3092411c43c58926125c04c40d58c82148406a43c386ee2dc2126c24d188d0ebe10f8d7c875b08446d64393895e2b1206ec0dd04e908166d88d8081b7036c102438f8406397c5cc435f85a20d7a153cacb054e2a245084285871e268414289ca87230e444db828d126505be0b7827487230a241438942861f0eb41ff42cf861e0b3c450836f13f50b3e1b58371112909b632382ce846308c41368068871f24bc49b438991be0f1c4724387828e0dc447e43858b2216142a142d38b1a0b4a1c0c4031d510c3e4528a1306da27fa06dc0db061d0dd66da82111a990dce650820f1a99029e21380a6847f124411f42f385e60a8a06fc0d901bd051e420814710710d9e193837106d6214c43c413d8a7e04f2086c4c902190d4e01c835286bb15ac1c94353806200d460e43518b0e15f42a1434d928e21441b6894c827b14ec09e83d6836f065c0db405188420142181c4e506050416082838e869701e403a800b004902d60ce80b4844f08841134347843a087c652432b98d6083c67642e585ca3d1a18cc319067d0c9e193828906550c2e1858287051a275c4e5423b8476065411b434391b6039c499432b851a24d2193c94f050e271a15ec2bd138d0c9611b823d033209220fbc24f11e507d60fb82431321045608a81f48627090c12788ca861f037403442838506279a0f2c1e51345)) (q (ReplayFast.packedGroup 6 0x1e655b832d194d01167a98f8907962b72016c02d196201145e984130bf6182c0eb81e101ea0cbc03c8cac81eb0b0c6534045805a32c421381e1183600c40dd81b10336326463485f70b6a0cdc6538535195d00b60df80f5194e07841a98433008a32645e9819b0bf6171c0d98c69005a32ba08ec1bf17a503d61d08185043206f464c40e5888a0f1a05ecce50c86340a035c07300ee05aa001c48f000602f4035811d02ea16140b485910a920e541e08aa7026a29aa001c49101ea000c0dd8a50800703940018bc281cb039408e81d706760cbc5748a7f06a22e82001c0bd177a000c22284130bee16d42f88ba1065a047207ac0f5023a02f41d18221155503d60dd813101ea081c51741318056000c023844501ca02f414e8aa7070a148423686a504be171c64f40f58442289a072c0bd084e3d9a05ec1bd091e047405e8a8d0742088459540bd837e05d40b48131023a161414e8591074215144644075834a073c47f406b80d6072408e817502d201d417d8133091a06f45468221041e2cac1328aea80eb03d408e859502f2161414e859100ea0bbc1b2807b0376124c2a4843480eb000c0ce81c300d607245a88003053a02f4179851900e902f603581dd03922aac10e8b4280d7018c07a806b14e207440018a7b017a29dc222837c817b01ac0e88065037a297c1ee848c80d707440018047004e018c05e81bd01ca030c03585c30bee0a6c5588bb68537000c0238a1e81cb074407a80bd037a000c0238b97088a039205ec1d101ea018c0018047023a16540bc829b05da0d94553855f17362c7421680bc85370744032847e83a303d40e88a4314e203d408e82fb172e2a9c00181bb163a14ac0b341d1823a000c14d849505da0bbc524844500c6293421084bd08d6112c3508a2d0d5a07442938a3e892b05e42ca80f506ca124e2af811c81eb018c07a44918742047207ac11d05d60bdc17c8aa7023a0e8c0018491176e292407a8aaa89232d44001844516e6029c2fa85fb0c8e171c24883cb1cba28ec0928a9889232d440018445014e14842138617144e29441328f68891f0e8c08e402580e601dc01240d381a614d223fc47f0005123614e88c908f60c4a160c5fb0c160b02245c5ab14410ab60c18528806f0ab401b41ed895e07b2238cb991c76080a0fcc20703f100b601685b08113072404442e7807a0b9a1a9c2bb06a50b560c8847081770b4405d42a79cc60a9a081c4370205043616a810c8913090c43644779c360dfc0d5820288df13dc23b854681eb046407a446791de20dc1b888f086df26c41b889b284db08846fb4185830a11ba0f4c02b033617bc2fa836f04d906160f481bf17ba337423381850912329409081b30c2e31da244c1bd03d11146228888083d307a419c8c2883d307a419b8ce283d30cb466a8323199e00c46708427175a2dca05ec1210179035e21384bd01ae07a2240ca370cb10df61be85f088eb0824024446788ae32940ef846688df2adc661441781861b420e4c1dd074607241d28417009208345a3441787460724108821f15dd0f1e2ff8ae487770dfc169c1ab012908f60188f7e82cf00c4179415982ce05cc09a40fd9116220c1e3888681eb10b430b40bf81fa0b4c11e406180c23b32037c44502b101260248cef00de35ac05f8d7501ea2fb402383bb1876030c50f43bb80de35ac05f8d75009233bc22280f517da07842098d770bee16d42f842e780b60bbc03e40f581ea00c461d80390672359207ac0bf1aea01246778445084e14740378d6b017e35d425e8d77037603060ef8e18817f105c1d18c97037a085c6a8406f817e35dc1968d65007210b4774806e817f0cbc6b280bf008a354205fc04919de02fc6ba81bf17da00e403785fb0b8e16c46b840bf80de17dc2da85fb0c16012467782c317da06ec6a885351ae101be0378c3b156235dc52e832f1ac901be1988a5d1ac9012602481b117d9012623781b31aea2c3458584750092359c0d780611d9a3544031806f1aed012620985f50c8e00ac21382ad088601244a2862702b62bec7a980c1017e168c25684ff079603d41dd86bb0d322de424086910a9e0b9a1ddc67102c22d5c1dd4475835e11d2237c1b31aea06bc6a881b117da104c2fb85b508dd11d661d81dd1c31056e2138049017901be0308ea5068201bc061815b1ad501be0d98d75082617ec2e38d71024201ba237c1b31aea109c5c48d708857173c72a415b9d9a056c1758d691aca1944215444b884211ac7758e4c84a7094c128824f1189111e44783cd0a6510d64648b1c8837169c297440980623d742dd43ff99fe0844675400d856200321fbc3071db10f7e2ee823909be0dfa0e5c48503950f4e50a82a8857b3d3415e42df88ee0fda148c381052102f60158f6c80ab015405e41c585be07121b3c21f1bd50d762578ad2869b334c1108e04868f26cc49f89df019227aa0d3c445034d0b9e21686ae828b0514173413b886604ea19ec0f908dd0bf6106821f17d90b765f0864317f90b3e786866d0a263a2a15ececd03850a4e608822117b1091e27f824684cf037c0bd424b869a227c1b883de82f7111c0bd41cf849623720c0c60307b6026a0a4cc0f04222faa031c1df00c5048e45989fd116d01e66588c7b17a6306c213835080c7115c0314075958e097a031c2c700ea018c005812300f2) (q (ReplayFast.packedGroup 6 0x324203cc00b00f1019e0338085037e025c0de83a501ea0cd404c81e2816f06f41e34099801611ec0de8437051e0de4118809880cf11cc29c853d037a065c0bc8066810b11ec1e2846707ba002c1ef80b7079606cc23d81bd05ae040c04242d7831e0f1421b846305ad0f2e23d83c5106d0b5e16b8099079502161d2808487bf0f1423d88f0816f0f7423981b308f60f141b480b711c63aec366827907bd02de1ee8369078a0f8c1a48463078a20c425780b70d761a2c77a884487c70f741b483c508c60f8c45d88c71dca229a1f1c18f095e23321efc539037a10dc46981a30f760f7c0b6810302f23be21eec47b078a23ba1e5c45911990f1e079835504f90f160df81bd02150eee28081ce819709f46bf8d411af2032c6bd41cf883619cc29440a589fe073a003c00701490ed61e888c8830706340c18850875b12b41d643b197aa083c5f443ad8b46131a079c3a101e5062e018818a83f306940fc42ed88720bb4583415b998e334c0ad8bd6858b0b14445435f86260e441f041878bce18ac1af8186806700cc31443a9936a0a2c4a04395825a064a1c5c445088634321c4c389037636dc1d1821703090e2655b8df8870f10b4568420b837a1192063c0c70432082a1c2c4a3121e1b8a1becdc119f201bc5fa4317862e0ddc19f42559e7a095413e436384ba0aba038c2ab00e10cc62038362851b01ec19840c5851a0312119c40b04650d962168e4c803b00741b2416180720582140c257050106560ca847686cb095c1dd42f585560bd20bdc4e713c502360bd82350119082e0c280490416031a1b1c41509be0b8200ac2ab00290d7e04e83f70dc50d5608c813484cb09946db435383ba0bc2069c42501a50d2e2448876816702bc0c685ab16120f4c31684631cde02cc0e1433b91da093c1288916866311ec182432185560eb218fc0390062313a103c129025a01a2093c127040d026627a82d101310c6e535827c861b1684334851685f7134475542f183760e8c1d081da800701cc001408181020ed41b18361071a0b420aec15d0d55024604881e2852f2eac14b42df805a085c50d40818102056207aca6d01ea0faa169c15506c905061d2802c81970504065400380060e2a162cf2f13d10b0e16a8213126909f62a5827c85830e9409a42b3888a17c47758526855b0e8c13241b7874e04d20a3c387028d03ce55b8bee81b706dc06d408d811a09bc079423d843a08f2155c21908e90a7603d860285372b7c703429590f620d41e6887e85230a2c75d4269885a1022132c221026b04d464e8ab7065a326a11ec21f030904d609a8c19156e326c1d08265030904d609a8ca3047a035c650423d847a06fc5e8423d847a08fc651423d8522328406181b318ce011c5c085c50b9a030c11e82688523109c06b8ca306a209a209ac135066e326a09ac2bb02690a060058403081a0b4a134c1d718f109960ee84e903b500be01786ce84c704c4193423f818610b42dd86d10bf6001c21542338806101416f423185ae3a3a051c163014501f619683a88023004400c800300f9058601589508263085c098403f937e0e241e4803e806700cc0b04229806617aa103c0571e4507461a58f5a838310dc22a82f081ab002c1c5403387ca0f8c4ee83e507c60fa44fa8377006603541d282aa81ab00cc06a839704d1035606a8b9f028316dc3208f4e81ab1a8c1188295074200ce01980d50382074452b40d582820cc406a41c18746050606a80330452050419a831d14fa299c53786390caa38dc2db863b1c7a295c5298a7281ab05040e0814104520a0410380390cc900ce06a814104520a04019820784d208841cc82aa806700cc0e0c2950746088415540338066199206ac14101aa10a40e080330cca1584103831d1709081e0e0814101aa10a42b081d1063a0e6454e41d1844205020e0c1d10382050410383a304422a72103c31b03a3050406a866716ba08841cc8a948383074406ac22901aa0cb45b340d5846208a40a0842f00662ebc2b08b8d01aa08cc5bf40d58452050406a8bb907ce0f8c234863b0c82191c33a8207079e293c29281c1164d08ce1f483e506aa273a118c3e907ca0f8c1bb89f481ab0f9c1f180d508d108a60a081df0666087c1d8414184622a041318141178a08cc5c7832f04522db2119c141178a0c7c131423182822e2a114c4330ac1081e1f483e7172905061318141065a2db20a0c14115020b040a08ab1150107461f4848115fd05060a08b6d0662098a0a0c26302820c845c7414187d20f94241830d028219620e7c5a70a1e0ab2063c0c7030a07261078048818f084406340938362133403e40038006024a048c003012105160018144836f000c11841a5800608ca05ac003016904060018100833b000c1af40538006014a06dc00301b5062600182b282f3000c1e24175800608fa047c003011d03a600180e882d7000c1624169800608a2004c0030011047e001811e81e7000c079409980060262046c003011901a60018068826b2adc64d41338412085c64941318432061208ec1b71df103d62438a6c80cf152423c8066812f06242538063052201e627a83ee805b2adc6538339012e32c460d811d005a32cc55885fb0b9e00b46598079195a3954003842d082d035e35380d6812f2adc653802d196601e465684bd06460ce465580971835) (ReplayFast.packedGroup 6 0x622b800103ea09f2000c1b103be020401f8065093a02dc1858001038102de05080810952129c1cb8100814306c4040803f0952129c22b80b71e46016c08485af0141042614b81e2816f020400981d703be12a4084803f08ae3a3c05b834f050d02de25484a703a21a541398275002e080c0b680b68213115c0b780ad03ca0b7a050c12700763c8c192805b1192042413e408183be115c0508329066612a40f081d700e601dc1d78081110102861948333066e077c22b80a11102076c0dc8f2281432adc050428788ae048a126c24d08020ad2142c99d084509de1b78876810b0b14042424b86d21142124c45703be0eba123c03f038500e601c834a84530a640578228848b309466d8cc90c7e336204bc18d109d002e0058096804b002c012423980160cc2001c00b0005020600580808463002c118406b801601aa05fc00b017d08be00583d08457002c15f40b9801602e2080c00b0201014e0058052812b002c04a408f8016023a10dc00b05c1079e0058248802f002c00b41e380160f5a0e8c00b077d073e00583b2838b002c16841a780160e0a07dc00b01f5052e1108c46823b08846cb40f99b4612f46d2407580ea08aa069c9e713620c344ee4039813e0dbc1b88243131d00060a381bb05e207141f0843b05e214ac1048001007203e40698cea81f300ec07c800509be044406c89191e9e18f42da8e990882079c0e8837f00b6052c08e40018a56109c67c8d53144a001434e82251c4e069c00082f2838b0bc46e18cfd0072034c0dd8d84838306d401681c105e2071410b8d78838b00b401a865f028d07060a382f108ae109c7a58dc2836b2adc5fa83a1156e2fd45fd83a3044200b2003c02b0186001c20b41a19b6e04f61088d4e813f278c444818f13d6277c49f89b3068e04f41c2809f11460c3475d848308520db47278e29062105e605680ab153d055e4268371127d051e0a38157005a0e840bc4197842e00b20bcc2211bbd055e1d18147956e3702086c9b5021a27920a0c43d0159045655b80a5184204541108c58822b0e84627410d87523aea084c00b14d61a04084810c811b03640464079822a115c03c81df05bd04561d3811482470b7c03cc21500f1045622b80c08207213443b888d070a221207ac431070d03ce12e83a3026e06fc11640e990da222c43a8157111902ee14781e5005902de12c8460816307dc18d40a985123aea052c3a30033006469781d31b7602dc00c8d2f03a636ec1d28366814300640eb8d2e803300646f480a103be36ea050c0191bd2115c05d4019814a36ec05d801901410296052842d03ba313c18f8a92803302c462780a9003202ee10a8d8c803300640588c4f03ba36ec05d8deb007e379c20985f51c4e06bc6828ae5044a00141068d5e817702c462781dd043e36ea058c02b014a10b4549401981622ffc65c80a50032379c20985f51c622ae462780a9016f087465c4019803208846f540b1837602c2054c1dd1b7502960528deb074a02a4058cd8d042e32e2054c0a51bd606bc01f8de71a0a01bc05040a584c2088465c82111abe02947908225045e34140dd8bff1c5e17d47138ae5037a379a052c2191b1902860dd8bfe812f14dc0e282d10509019e033844f04f9021618489e480f3087409a4075842e082464a406780ce22b412188a880cf093c1228928807f019c01f801903822834755403f80ea019c1e28901007e0d2400c836908c601e4127817f095e0b6a03cc901007e0da40918287012d01d60de827d00ea085410b814080eb021400c806703660f140de846300f22464050807504f902860de8067036601e448c801906d20f142748463069201d40508377014a270c4cb83bb142102961a480a5015210640bf40a9814a05fc7b98573039e27e2052c9b911c227144c48a89075a1ad47a040a188c60f140338019037a06cc03c891900ea09e41b484e91d760a540508377036a237422389bc80eb045447c883306ee06d403a40a191c623e44e48447138501e613c801906d2019c1e2846300f200fc4808349012f0f4c16d407980ce01e400c8279078a0da41a48097155e0fe204bc3c500ce0fe40338437015a00641b481b3037a13a423180971392177c2578966812f0ff427d84ff0a0208e44c3407984f200641b48067078a06f4231827d007e24047a886330d6e0aa416d4019837e002c04b8067086e01e400c80ad09f2074c147838d02da09da03cc1bd01e609f403c8067078a13a40508917116e246c472848b0c5e1afc15b890c814300640de827d00ce10dc056827903660f1427484630142168c052852f0d9218dc150803e814b13ec11c8246814322d448280a511c5006600c80f9012f019c1e281bd086e06cc056898b0769006600c81d500ce0e841e281bd07c2025c34a8eaa812f028413e407982320b0200cc019058e021200cc09700ce16bc042833f0032019c4c580e9037e0d6c18c4019803206fc03c808580ce0bea03cc3a105fd0066033843708aa0bb423e8097003202a418b401980ce00640d0820b05da0b2c1e281bd09d2118c03c827d010a224c0a3824b06920f3415381cf0c6a140433089971326086c4374085956e363203cc075106623e405886cb0229019e1d2847b037e021405b83c500f20c4c29e853902ea1054005806706d211cc23d8437041602ec44040998412)))) (q (q (ReplayFast.packedGroup 6 0x13c4071801e815b25f4492828b000225dc0568eba8127033c049896904f6024c4b4897d07b221a2049c0010192033c0498965124a02b42e04093819e024c0658ba7123d024e42c8849108e0a4406e809b0126183a06ec36910b603cc14640cb84fe0f62064c0c90195033e4ae895b10ae25641b880a912ad032e04e897e819302744b480c312fa0dc412886cc818721a404ec09d10ce216427682511e72218204ec09d123e249449383d8813b000404e8965052202b61b480ad013d0276772896709da259404e89608127219442d80c30792024c42f40c386d60dc442e40b385223b94251828b06d218d40c38860815b128c1458635030e25d2055c0ab037a02b41d18af4815b02ac06581dd007e06f417b81bf057602b41d182630166032404d80c30262052c09a40cd8abe0292065c1bd007e03061d181da815700fc0de83a3037e04dc05580cb01920aec23380c081970e8c0df8262815702ac1d181bf037a04dc010827c819304841aa40ab837e06f41d181db03ba074c0ef80ab014102ce098827c8157098c0ed8279026e027c02781f704fa04d408c8343013623cc45e80b309da02aa060c32d015902ae2168d2906a2311a010c47b08c6027c189820b009e0d2405582891d82093c04d802111dd02ae04f887712be26c401483f280bf11ec0d981bf041602ac02f82bc816f03d40cd40b1838a292a02ac05504422f6a056c0a505c9007e2a889991d1a0dec274801e81270ddc04940a385560682050c13104c902761b88e4a813720d441e882f108a0a2c000883f070a032475d8307013a0da476c8466812f119c75d4095895e06342d582a506ba0f4c316842101ca067a049c3c3083e08cc0e7408f956e34cc0378ce4811704c4042c06500e72adc006405b84da32fa02cc2111a89013e4f3804b813e16a44468371031e1f9c4db8ebb04f22674039896c807b096c59f80ff0a1a04e45df80590076024a019c20d009100c617e81b480332adc6c9400d801a06fc03b400d80220064006805b026900660088077166200640008d95010a0cd461e800d026a05440a6814f1b2603341588d7903a634842428031162a06c42dd8cf315be17d4222869115663924025804f00650036008807700320cd461e808b03a6348400683991b1d00360008d951b2600f459885bb0bea00341d28d96807b111401e408b9af20e9410040858022006404283351879021600880190002365418e82691b15020608e813480b7363c1cb811c807b06c46794019802201dc01e80191b26027c25e80011b2900f60d880191b26018c6ca84bd166233cc06780d70d4230f435681d506ca3482008c07700220cb401e805b064606fc19c83a1049a02041f6405b80ee004402d81bf066e0c8c07c82c7013d016e0df805b01020d4c6224081885a062a02dc4bd02ba149a01ec2ad074236b2008c077066e02146d2808b0102016c008808f0269004603b803d066e0e9c0088199027a0152040c077066e06c4040408f84420e8402a408b80ee06c403b833705de02066cd8cf5074201dc19b81bf1b6609f4213805504aa088456e81350d3a191c0a18080810b01dc196808500ee06fc19b832d1b5606c4183808b011e151c12a82c4811f0b9c02d83a7073610f40ac82cf00160d82045c33719ea36ac0df8db31b360764323869d0546146412a843d074e02b403a4085837e0cdc6d981b119ea36ac21382ef1b36076432786470bfa1a741518255033600d40db4081873a36ba03bcab717de0e8455b8bef07460c9a039c0f707e1019e0fc819c80ab0e24609403984260b5404b82c2804b060406a400188ae000401280c0802f31446f881671a0d00060008039065e018c21d84f909ba005c2d7837902d60d5c0fa807280730004031843b09f2136c00b802503ae077c13983a1013e0a0c142837101d1000601f84571756146400b806303be00041238f6300720cbc0aa83db06bd00e622b839104e20cdc01c83e0802f009422b808b0876018c253822f0476086c766816d02e6005c02a806680e7018c012845703be0e44065406780c6115c058405580c6115c28c80a1007e077c02a8bab05a60554440899d04e1005e21d802508ae129c00b822e80ab101c2078072804b009403b80630626115c01280550406103c20381d703fe077c03b80631cbe138419e816d0782019c13e8029027e0a2c19b83e080ef009402a820303fe018c203840f08ae0004301807383be075c19e405588ae009402a801b035a3e042c9840f03ae077c06e857d046205ac19b826680ab0cdc03184570002091c06f402580c6009200bc1ab002d00960128457094e12a40f380550366068c48c8ed502da05940b9818900e60b64169815511020922039c4a908ae127418d8a6b04960cec1fc825306920e4a02ac1df004a115c2a380550356005c0fe899d03e2021202ac4570002070a012c00108ae00fc26f845b002d000622b8081007e02840008bab00e601dc0128369110208ac075802511020da4040803f08ae00045d5808f0141009619980a108ae077c03b8073036202540008081007e2eac04d802500aa028c0028e168147115c047c15913a9015607d845700aa023c0b1812b01c2005c14b810505c5026e0f080a10102075c1d2845702b2028c194809a812b000405081b1167d000622b80a10952129c00081b10129) (q (ReplayFast.packedGroup 6 0x110c636402195ca305200fc00308a62b946174017800601545728d14801b0e2c05340098002030400081df074602ac0508131065a04d41728221188e035c6da400580062f8c1108bcc8003000410f8005001206f40d78ab7074a001e0018df7180a01bc6854001800a06f40d78001156e001a004c005037a06bc0008003156e001c10e8c6b197e01bc5ea400780060df2002c007074a0012003c001156e08041028dc4800b000403d8135043a0f82000c003001a00140ee84bb000206f4567819b0bee16d42fd86770bea38c40108f21003a09ac13088d5082a103c52081af01b22adc0248017000e0344180836915c6019c2cc85af00720e5428c825d0012011c25c8359023e01a41d580f1079e0c741f880bd0d1e01bc2f7822900fe007a003cab700022b3c0cd85fb0b9e171c2fa8e31013e12bc003825f021e04a409680ed0c2e3e240298d00800f027c0008acf048209741a48007014a0c7405e806f0bde27c40bf89b0804300140068003037a008c18080d104b200844c58ae30b5e019a010c001000a06f421f800d000a095c12c8020804700341d2800503a6096411281af037a00340ee80e303de007400184bb00022b3c0cd85fb0c16173c2fa8e31048209e41478261009e3d3c02480170046023c15c8adf1bf1008e04f8001159e009c318861b044613b444580070129008614781fd097216bc0c980670162036a002c005000200fc55b8022800b00840068003038600141808305004a262c57185af0119009655b8001004707740e98083005e08646fc8c5515be34d2002c00d0046008400181c3000a2adc11a81a9022209bc13084df113a262c06c804d0002077401781f701aa3b1c2d780b4804700340108001156e008c790826104d607d40ee802e8047000421f8003038600840ee81d3046a06a455b800d00020364001828f04c2065401785af03ee05d40124021801a09e401180291e420984135847b000200fc09d8279156e077400e802f00420864087801b18a900be6908d9515be30f2014c47b000200fc09d81b308c6000c48c805f167e00e4010809f00ee09f40148ab7003a33cc6c481e907a5008e011800c803f37d40e58d32802f2f2401a8c02801b077455b803d007606f4001801f060a00340d781d303be2b3c0b0819b0bea38c400b8f5904be0984087831d017a185c16e401f956e00f40ef803b037a2b3c00681af09d209e400b8f5904be0984087801d0092006e027809f0072034c00f817d0205005e01e800309be00ec006898b002e006c70a8043070212dc14781fb0172064c06d401b834a0a3a00bc5af001b00ec0d7803d03a606f426f81df0006146412c853f153e3d6472f8303071e006c13081691336051455b81dd00060584567819b0bea38c40248017001a2ae46968d3117c200bc699403b807a00ec025c003048e00fc1cb830108be3a9c4d68e3b035900ee01e81df0006058401f8acf033617ec3058279000604dc0258f4f0075012e46d809711dd01260018c53179201bc615403b807601dc600811b17a900f655b803d009206f402d806f035e342c1108c6a8093000c5ea8221180900f655b8131010100ee73d8116806b2ae45f0401384420722007c0490a42358a006ccc11bea342401a82f2800706ec001806500e6003c03d82f103e62adc006400f80060774007801307460be4055806500e6085c10480630116050401d40138026003a01dc07500da305c06b8176802702ac116400f801e000c0328073074a07cc15540119ac630d40b38cec801f0774009400380060e8c0dd800300ca00441d081308007003c02b812f0256000c04481a6801b019400682150412354a001c00f00ae04ac09380010096015c1d2800f03a6015c01e81bf0362000421f8ab7025e00ec032800d03ea000c05f403d837e04ac097812700023a3c01e8547000a01ac025c04b025604bc0d3406b82be01ac147405780ae07740dd807b0109015e0dd80138002021403d81d3010a085c05d82610121003e03281bb002606c4049801111d2015c0078131087a05e411b83128127004c07781bb010a07dc0dd8085042a085c01681dd0362024c3dd83128127004c0df81bb0a8e0d3c1308001042a085c01681d301232adc60e8cc115be31f203dc215032d01b609983728097022404840479be20a8c6834027853e3d440c1401f895e02bc1dc81c7059a3a1424f80270d0639bc0f681eb008e3a5c39c806c803b007c025807b14f2007442c896511760dc44b08ef50d0a39b4062891e80f7007c025809d003a09744af836300f6042a025c01d12d1007e4b1801d803a007c0648978803f00740568251003e1174061401f84a202b44318923068a18bc35f897b09da0adc4b9401d803e0074056885b12423b94025401f92d6007600e80ad013606344bd828901963b0200ec0ad01360dc4366809b015a0dc400f80930482093c157846f09ea02cc00e80a9118d007614e81cd003902ce121809b015a2554772891c813721a44318847015a018c059401f813621a400f8846813709e406783d90159007e1638279019e064423d80ad1dca007c55689f702a6090404d885515ea0abc03d82810a1a3a8c0838239073e11c44d6401f815a3b9431a862f0bce18ac35f801f10c1033e13c897b015a16ac4318b09019718bc35f86350c56179c4918973003f) (ReplayFast.packedGroup 5 0x774018814700de0ffa002c457037a001400184bb035e02dc2fd860b00162adc00080070422003c008400b88ae03d4000800302921b0453a40098002087c0194005837a06bc1d180010026000c48483b7030a08440378c648003000419c80010742001400080ab001206bc1d18003047a00b40da8147044201bc67f400580020e8c0e98009035e0004055845701ea000c70980b70bea17ec2fb86471c4e171c2da800d044a002c00280250822009c370801700360bac00e8c0717be0c3c606401d80de0114686401b8006343c0378c0a800b115c00080ab0006384c05b85f51c4e08840028c73003a12c41758cca800b088422b80010156000c70980b70bee16d42fa8e27003e008400286e104c200ba002c4570156000c70980b70bee16d400f82210bea03d400d8023000a0bac2758521090a31c401b8cc8801700240068259044a115c00080ab0006384c05b85f51c4e002c0e981af005200943708449082100a6004800103a606bc014402f95be318c0378bcc8053115c05580031c2602dc196801b844217ec2e780ab0006006c1498c2719063a04669401b844217dc2da85f90d5a115c0018005003e0144637806f17ad00360048457000202ac0018e13016e17dc2da85fb0b8e002c0d78e5f04be146400d8023004e003417983f505d6345425e8d0e804f06140018e0b0526049468940238156000c70980b70bee16d42fa86470442008c175801d003e0bcc1ea8c6e8047008c66c8cd718e6050c665401b8012115c00580010156397c0018e13016e074c0d7828f04c2006c0c2807d005e119c1de80e702ad006e2fb85b508ae088401480268017002400082571482006c005804101b2081c46a80b900ba103c29b82e88053001400f8adf182a044c612401f844231d40898cda803b000c00f400b8012115c00080ab0006384c05b801b04ae09740d782c71cbe17d471b80031dae074c13c800908ae090400080ab00fa0a3c1308039003a00bc2af827706820b2419182a7010e002c014863502f603f43458e8501a500be08a829b1a7100a62268e031bfe0acc706401d809e13b4162810c800b318c03780048037002412b8a4100020aec00d804101b2081c05c832d0199006e00082c70012115c00080ab0006384c05b85fb0b8e095c72f825d021e074c00e81af04f203d4147826100fa00a40c2801b08a6317c56683fa8053000c110802702b6091429082c4803f0a4c6138cdf047e0d3200bc01701ae007a012c225000202ac13081fb03fa0092013cc2719062b7c66f4021800600842294025804a31847078adf1a7d00960c28003002e007c56f822715ca339a011c2f3014e))) (q (ReplayFast.packedGroup 3 0x31c2138009008a002c02580608023003c000800300ee085c5e7400d800202ac002800d00da0e9c00082ab06e900360028001001a38641d38122801b00140008003001a01dc18a8209042e0e9c5e7400d801a001400180ab038607741d384130bee16d42fd85c70bea191c0158427000201e41558015014601c406b80450642004402c8d9c80230bac030400d800a0032007c209041e04d2006c0010742031a005c0011916085c6a24009800205c404c827c800f2adc6b14005800e00140d781bd074a002455b800100060ec2004c001001201bc55b841c8013000455b832a800f0e84002c009035e06f40008003000a) (q (ReplayFast.packedGroup 1 0x4004803f003208240034003800a003400183a50013000455b82f480070014008800308c6070c006816116e617dc2da85fb0b8e17d4323800f0002) (ReplayFast.packedGroup 0 0x28003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21036 : (runProg 6 (evenMask 217) (s21036,get4 s21036 0) p21036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s21036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4688,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1283 u90 90),(R (R Z5853 u109 109) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6843 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3500,Z7816,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4860 u36 36) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1506 26),Z6099,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2705 49),Z7076,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3756⟩,⟨⟨(R u79 Z545 79),(R Z5035 u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1868 u108 108),Z6422,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z3025 63),Z7353,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u15 Z760 15),(R Z5587 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2099,Z6596,Z2099,Z2099⟩,⟨(R u127 Z3250 127),(R Z7638 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4720 u112 112) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5934 u108 108),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u49 Z2542 49),Z6894,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3575⟩,⟨⟨Z258,(R (R (R Z4900 u72 72) u112 112) u126 126),Z258,Z258⟩,⟨(R Z1628 u24 24),Z6143,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2764,Z7115,Z2764,Z2764⟩,Z3795⟩,⟨⟨Z585,(R (R (R Z5092 u36 36) u78 78) u87 87),Z585,Z585⟩,⟨(R u102 Z1954 102),(R Z6474 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3085,Z7424,Z3085,Z3085⟩,(R Z4044 u72 72)⟩,⟨⟨Z935,(R Z5661 u96 96),Z935,Z935⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6650,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3268 63),(R Z7662 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4748 u72 72) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1394,Z6000,Z1394,Z1394⟩,⟨Z2594,Z6976,Z2594,Z2594⟩,Z3637⟩,⟨⟨Z364,(R Z4960 u87 87),Z364,Z364⟩,⟨(R (R Z1735 u36 36) u38 38),Z6252,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2881 u24 24),Z7135,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3854⟩,⟨⟨(R u15 Z621 15),(R (R Z5155 u36 36) u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1977,(R Z6516 u108 108),Z1977,Z1977⟩,⟨Z3112,Z7567,Z3112,Z3112⟩,(R Z4110 u120 120)⟩,⟨⟨(R u84 Z1016 84),(R Z5741 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2238 u108 108),Z6708,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,Z7694,Z3351,Z3351⟩,(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4808 u72 72) u87 87) u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1447,Z6056,Z1447,Z1447⟩,⟨Z2645,Z7035,Z2645,Z2645⟩,Z3686⟩,⟨⟨Z455,(R (R Z5008 u96 96) u112 112),Z455,Z455⟩,⟨Z1812,Z6312,Z1812,Z1812⟩,⟨(R u113 Z2953 113),Z7171,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3885⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5459 u87 87) u96 96) u109 109),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2025,(R Z6552 u108 108),Z2025,Z2025⟩,⟨Z3195,(R Z7592 u108 108),Z3195,Z3195⟩,(R (R Z4170 u78 78) u109 109)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5781 u36 36) u109 109),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,⟨Z3451,(R Z7736 u108 108),Z3451,Z3451⟩,(R (R Z4578 u36 36) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4696 u109 109) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5860 u120 120),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u113 Z2528 113),(R Z6864 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R Z7846 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1513 26),Z6112,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2717 49),Z7097,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3761⟩,⟨⟨(R u79 Z556 79),(R (R Z5047 u109 109) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1885,Z6442,Z1885,Z1885⟩,⟨(R u127 Z3049 127),Z7360,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4012 u36 36) u72 72)⟩,⟨⟨(R u15 Z764 15),(R (R Z5604 u96 96) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2107 u42 42),Z6618,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3254 127),Z7643,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4728 u120 120) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1356,Z5960,Z1356,Z1356⟩,⟨(R u49 Z2546 49),Z6900,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3595⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4908 u78 78),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1659,(R Z6152 u108 108),Z1659,Z1659⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7119,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3810⟩,⟨⟨Z594,(R (R Z5116 u78 78) u96 96),Z594,Z594⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6488,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z3089,Z7433,Z3089,Z3089⟩,(R Z4064 u87 87)⟩,⟨⟨(R u84 Z951 84),(R (R Z5671 u36 36) u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6672,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3272 63),(R Z7668 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4756 u72 72) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1400,Z6018,Z1400,Z1400⟩,⟨(R u49 Z2607 49),Z6982,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3644⟩,⟨⟨Z406,(R Z4980 u96 96),Z406,Z406⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6268,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2885 u24 24),(R Z7140 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3864⟩,⟨⟨(R u79 Z656 79),(R (R Z5179 u78 78) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1983,Z6531,Z1983,Z1983⟩,⟨(R Z3122 u108 108),Z7572,(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4118 u126 126)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5750 u96 96) u120 120),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2249,Z6721,Z2249,Z2249⟩,⟨Z3359,Z7698,Z3359,Z3359⟩,(R (R Z4538 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4812 u72 72) u87 87) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1471,Z6064,Z1471,Z1471⟩,⟨(R Z2668 u36 36),Z7057,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3696⟩,⟨⟨(R Z481 u42 42),(R Z5013 u36 36),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1817,Z6346,Z1817,Z1817⟩,⟨Z2965,Z7320,Z2965,Z2965⟩,Z3943⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5463 u87 87) u96 96) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2030,Z6564,Z2030,Z2030⟩,⟨(R Z3203 u46 46),Z7611,(R Z3203 u46 46),(R Z3203 u46 46)⟩,(R (R Z4178 u78 78) u120 120)⟩,⟨⟨(R Z1151 u24 24),(R (R Z5786 u36 36) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6808,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3458,Z7752,Z3458,Z3458⟩,(R (R Z4588 u36 36) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4704 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5869 u112 112) u120 120),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u113 Z2532 113),Z6882,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3536⟩,⟨⟨(R u65 Z232 65),(R (R Z4879 u72 72) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1553,Z6128,Z1553,Z1553⟩,⟨(R u113 Z2738 113),(R Z7102 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3765⟩,⟨⟨Z569,(R (R Z5051 u112 112) u120 120),Z569,Z569⟩,⟨(R Z1894 u38 38),Z6451,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3057 127),(R Z7391 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u15 Z768 15),(R Z5615 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2119 106),Z6628,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3259 127),(R Z7647 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4736 u72 72) u87 87),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1370,Z5984,Z1370,Z1370⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6959,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3616⟩,⟨⟨(R u15 Z309 15),(R Z4915 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),Z7125,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩,⟨⟨Z612,(R (R Z5137 u78 78) u126 126),Z612,Z612⟩,⟨(R u102 Z1963 102),Z6494,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3094,Z7447,Z3094,Z3094⟩,(R Z4080 u96 96)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5713 u36 36) u96 96) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2193,(R Z6686 u108 108),Z2193,Z2193⟩,⟨Z3317,(R Z7681 u108 108),Z3317,Z3317⟩,(R Z4500 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4765 u72 72) u78 78) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 Z1407 26),Z6026,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2621 113),(R Z6996 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3661⟩,⟨⟨(R u1 Z424 1),(R Z4987 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1786 u36 36),Z6288,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2927 49),(R Z7153 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3874⟩,⟨⟨Z688,(R (R Z5192 u78 78) u126 126),Z688,Z688⟩,⟨Z2001,Z6538,Z2001,Z2001⟩,⟨(R u63 Z3127 63),Z7577,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4138 u78 78)⟩,⟨⟨(R Z1075 u87 87),(R (R Z5764 u36 36) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6736,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3380,Z7712,Z3380,Z3380⟩,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4836 u72 72),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1494,Z6074,Z1494,Z1494⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7063 u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3722⟩,⟨⟨Z512,(R (R Z5018 u36 36) u120 120),Z512,Z512⟩,⟨Z1850,Z6407,Z1850,Z1850⟩,⟨(R u26 Z2983 26),Z7332,(R u26 Z2983 26),(R u26 Z2983 26)⟩,(R Z3974 u72 72)⟩,⟨⟨(R u79 Z750 79),(R Z5497 u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2050,Z6572,Z2050,Z2050⟩,⟨(R u63 Z3240 63),(R Z7626 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩,(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R u26 Z1236 26),(R Z5825 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2478 u46 46),Z6822,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3465,(R Z7760 u108 108),Z3465,Z3465⟩,(R Z4638 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4712 u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5890,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u113 Z2537 113),Z6889,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3564⟩,⟨⟨(R u65 Z239 65),(R (R Z4891 u72 72) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6134,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z7107,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨Z580,(R (R Z5055 u120 120) u126 126),Z580,Z580⟩,⟨(R Z1923 u109 109),Z6460,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3071,Z7412,Z3071,Z3071⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5648 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6644,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3264,Z7652,Z3264,Z3264⟩,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4743 u72 72),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1389,Z5992,Z1389,Z1389⟩,⟨(R u113 Z2570 113),Z6968,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3620⟩,⟨⟨(R u79 Z341 79),(R (R Z4920 u78 78) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6242,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2860,Z7130,Z2860,Z2860⟩,Z3830⟩,⟨⟨(R Z616 u108 108),(R (R (R Z5147 u78 78) u96 96) u126 126),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6500,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z3099,Z7473,Z3099,Z3099⟩,Z4100⟩,⟨⟨(R u84 Z1006 84),(R (R Z5728 u96 96) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2205,Z6703,Z2205,Z2205⟩,⟨Z3325,Z7688,Z3325,Z3325⟩,(R (R Z4514 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1429 84),Z6032,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2633 113),Z7021,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3670⟩,⟨⟨(R u65 Z440 65),(R Z5001 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1796,Z6298,Z1796,Z1796⟩,⟨(R u113 Z2940 113),(R Z7164 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩,⟨⟨(R u15 Z732 15),(R (R Z5450 u87 87) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2010,Z6543,Z2010,Z2010⟩,⟨(R u127 Z3163 127),Z7585,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4150 u36 36) u78 78)⟩,⟨⟨(R u86 Z1111 86),(R Z5777 u36 36),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2313,Z6745,Z2313,Z2313⟩,⟨Z3417,Z7722,Z3417,Z3417⟩,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4851 u72 72) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1500,Z6092,Z1500,Z1500⟩,⟨(R u84 Z2688 84),Z7070,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3732⟩,⟨⟨(R u15 Z531 15),(R Z5031 u109 109),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1857,Z6412,Z1857,Z1857⟩,⟨(R (R Z3013 u90 90) u126 126),Z7343,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z754 79),(R (R Z5504 u87 87) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),Z6590,(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,⟨(R u63 Z3245 63),Z7633,(R u63 Z3245 63),(R u63 Z3245 63)⟩,(R (R Z4332 u36 36) u87 87)⟩,⟨⟨(R u26 Z1245 26),(R Z5833 u112 112),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u49 Z2512 49),(R Z6834 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3491,Z7768,Z3491,Z3491⟩,(R Z4680 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4690 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1285 u90 90),(R Z5855 u109 109),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2525 113),Z6846,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3501,(R Z7826 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4862 u36 36) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1507 26),Z6100,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2706 49),Z7079,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3758⟩,⟨⟨(R u79 Z550 79),(R Z5043 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1869 u108 108),Z6428,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z3031 63),Z7354,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u15 Z761 15),(R (R Z5598 u36 36) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2102,Z6600,Z2102,Z2102⟩,⟨(R u127 Z3251 127),Z7640,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4360 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4722 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1311 26),Z5942,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2543 49),Z6895,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3578⟩,⟨⟨(R Z269 u38 38),(R (R Z4901 u72 72) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1629,Z6144,Z1629,Z1629⟩,⟨(R (R Z2776 u22 22) u38 38),Z7116,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3797⟩,⟨⟨Z588,(R (R (R Z5098 u78 78) u87 87) u112 112),Z588,Z588⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6476 u108 108),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z3086,Z7425,Z3086,Z3086⟩,(R (R Z4046 u72 72) u126 126)⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R (R Z5662 u96 96) u126 126),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6651,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3269 63),Z7664,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4464⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4749 u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u26 Z1395 26),Z6002,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2597 49),(R Z6977 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3639⟩,⟨⟨Z366,(R (R Z4962 u87 87) u112 112),Z366,Z366⟩,⟨(R (R Z1736 u36 36) u42 42),Z6256,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2882 u24 24),Z7136,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3859⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5156 u36 36) u78 78) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1978,Z6522,Z1978,Z1978⟩,⟨(R Z3118 u108 108),Z7568,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4112 u120 120)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R (R (R Z5747 u96 96) u112 112) u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2240 u108 108),Z6710,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,Z7695,Z3352,Z3352⟩,(R Z4532 u96 96)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4809 u72 72) u87 87) u112 112),Z139,Z139⟩,⟨Z1464,Z6060,Z1464,Z1464⟩,⟨Z2647,Z7053,Z2647,Z2647⟩,Z3688⟩,⟨⟨Z459,(R (R Z5009 u96 96) u120 120),Z459,Z459⟩,⟨Z1813,Z6316,Z1813,Z1813⟩,⟨(R u113 Z2955 113),Z7172,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3886⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5460 u87 87) u96 96) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2027,Z6558,Z2027,Z2027⟩,⟨Z3199,Z7594,Z3199,Z3199⟩,(R (R Z4172 u78 78) u109 109)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z5783 u36 36) u112 112) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6792,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3452,Z7740,Z3452,Z3452⟩,(R (R Z4580 u36 36) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4698 u109 109) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z1291 26),(R (R Z5861 u120 120) u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2529 113),Z6868,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3521,(R Z7847 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4866 u36 36) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1516,Z6120,Z1516,Z1516⟩,⟨(R u49 Z2719 49),Z7098,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R u79 Z557 79),(R (R Z5048 u109 109) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1886,Z6445,Z1886,Z1886⟩,⟨(R u127 Z3050 127),Z7361,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u15 Z765 15),(R (R Z5605 u96 96) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2108 u42 42),Z6620,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3255 127),Z7644,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4730 u126 126),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1361,Z5968,Z1361,Z1361⟩,⟨(R u49 Z2547 49),Z6922,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3613⟩,⟨⟨Z300,(R Z4909 u78 78),Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6158,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,Z7120,Z2806,Z2806⟩,Z3811⟩,⟨⟨Z602,(R (R Z5127 u78 78) u96 96),Z602,Z602⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6490,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z3091,Z7443,Z3091,Z3091⟩,Z4070⟩,⟨⟨(R u84 Z952 84),(R (R Z5704 u112 112) u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2189,(R Z6680 u108 108),Z2189,Z2189⟩,⟨(R u63 Z3273 63),Z7671,(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4757 u72 72) u78 78) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1401,Z6020,Z1401,Z1401⟩,⟨(R u49 Z2608 49),Z6983,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3647⟩,⟨⟨(R u1 Z414 1),(R Z4981 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨(R u49 Z2920 49),Z7142,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5183 u78 78) u109 109) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1989,Z6532,Z1989,Z1989⟩,⟨(R Z3123 u108 108),(R Z7573 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4119 u126 126)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z5752 u96 96) u126 126),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2252,Z6730,Z2252,Z2252⟩,⟨Z3372,Z7699,Z3372,Z3372⟩,(R (R Z4540 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4827 u72 72) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1478,Z6066,Z1478,Z1478⟩,⟨(R (R Z2670 u20 20) u36 36),Z7058,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3697⟩,⟨⟨(R u106 Z489 106),(R Z5015 u36 36),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1845,Z6402,Z1845,Z1845⟩,⟨(R u26 Z2969 26),Z7321,(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R Z3955 u109 109)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5469 u36 36) u87 87) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2038,Z6566,Z2038,Z2038⟩,⟨(R u63 Z3233 63),Z7617,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4180 u78 78) u120 120)⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5787 u36 36) u120 120) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6813 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,Z7753,Z3460,Z3460⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4706 u109 109) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1298 26),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2533 113),Z6883,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3540⟩,⟨⟨(R u65 Z233 65),(R Z4881 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6130,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z7104,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3767⟩,⟨⟨Z573,(R Z5052 u112 112),Z573,Z573⟩,⟨(R Z1896 u38 38),Z6452,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3061 127),Z7396,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4030 u72 72) u109 109)⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R Z5628 u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R Z2135 u109 109),Z6631,(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R u127 Z3260 127),Z7649,(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4738 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1371,Z5988,Z1371,Z1371⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6960,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3617⟩,⟨⟨(R u15 Z315 15),(R (R Z4917 u78 78) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6167,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2846 127),Z7126,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3826⟩,⟨⟨(R Z613 u108 108),(R (R (R Z5138 u36 36) u78 78) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6495,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z3095,Z7450,Z3095,Z3095⟩,(R Z4084 u36 36)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2198,(R Z6687 u108 108),Z2198,Z2198⟩,⟨Z3318,Z7685,Z3318,Z3318⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4767 u72 72) u78 78) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1410 26),Z6027,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2622 113),Z6998,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3663⟩,⟨⟨(R u1 Z426 1),(R Z4988 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1787 u36 36),Z6290,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2929 49),Z7155,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3875⟩,⟨⟨(R Z694 u46 46),(R (R Z5432 u87 87) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2002,Z6539,Z2002,Z2002⟩,⟨(R u63 Z3128 63),Z7578,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4140 u78 78)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5765 u36 36) u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6737,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3395,Z7715,Z3395,Z3395⟩,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4838 u72 72) u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1495,Z6079,Z1495,Z1495⟩,⟨(R u84 Z2682 84),Z7065,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3724⟩,⟨⟨(R u15 Z518 15),(R Z5019 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1851,Z6408,Z1851,Z1851⟩,⟨(R Z2986 u42 42),Z7333,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5499 u87 87) u109 109) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6574,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3241 63),Z7630,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u26 Z1238 26),Z5826,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2479,Z6828,Z2479,Z2479⟩,⟨Z3467,(R Z7762 u108 108),Z3467,Z3467⟩,(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4714 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1304 26),Z5915,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2538 113),Z6890,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3566⟩,⟨⟨Z244,(R Z4892 u72 72),Z244,Z244⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6136,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,Z7108,Z2750,Z2750⟩,Z3774⟩,⟨⟨Z581,(R Z5056 u126 126),Z581,Z581⟩,⟨(R u102 Z1951 102),Z6464,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3079,(R Z7418 u108 108),Z3079,Z3079⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z5650 u120 120),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u106 Z2170 106),Z6646,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3265 63),Z7658,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4745 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1390,Z5994,Z1390,Z1390⟩,⟨(R u113 Z2572 113),Z6970,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3632⟩,⟨⟨(R u79 Z344 79),(R (R Z4955 u87 87) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨Z2870,Z7131,Z2870,Z2870⟩,Z3831⟩,⟨⟨(R Z617 u108 108),(R (R Z5151 u36 36) u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u102 Z1969 102),Z6507,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3101,Z7478,Z3101,Z3101⟩,(R Z4104 u109 109)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5729 u96 96) u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2212,Z6704,Z2212,Z2212⟩,⟨Z3326,Z7690,Z3326,Z3326⟩,(R (R Z4516 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1430,Z6040,Z1430,Z1430⟩,⟨(R u113 Z2634 113),Z7026,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3680⟩,⟨⟨(R u65 Z446 65),(R (R Z5002 u36 36) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1798,Z6304,Z1798,Z1798⟩,⟨(R u113 Z2943 113),(R Z7165 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩,⟨⟨(R u15 Z734 15),(R (R Z5451 u87 87) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2015,Z6544,Z2015,Z2015⟩,⟨(R u127 Z3165 127),Z7586,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4152 u36 36) u78 78)⟩,⟨⟨(R u86 Z1112 86),(R (R Z5778 u36 36) u126 126),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2317 u46 46),Z6746,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3420,(R Z7724 u108 108),Z3420,Z3420⟩,(R (R Z4572 u36 36) u109 109)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4855 u72 72) u96 96) u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u26 Z1501 26),Z6094,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u84 Z2693 84),Z7071,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3733⟩,⟨⟨(R u79 Z539 79),(R Z5032 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1860,Z6414,Z1860,Z1860⟩,⟨Z3018,Z7344,Z3018,Z3018⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5505 u87 87) u112 112) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2083,Z6592,Z2083,Z2083⟩,⟨(R u63 Z3247 63),Z7634,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4340 u87 87)⟩,⟨⟨Z1273,(R (R Z5834 u112 112) u126 126),Z1273,Z1273⟩,⟨(R u49 Z2514 49),Z6838,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,Z7775,Z3495,Z3495⟩,(R Z4682 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4692 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1286 u90 90),(R (R Z5857 u112 112) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2526 113),Z6847,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3505,Z7831,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4863 u36 36) u72 72) u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1510,Z6106,Z1510,Z1510⟩,⟨(R u49 Z2707 49),Z7095,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3759⟩,⟨⟨(R u79 Z551 79),(R Z5044 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1870 u108 108),(R Z6430 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 Z3037 63),Z7355,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u15 Z762 15),(R Z5600 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2104 u42 42),Z6607,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3252 127),Z7641,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4364 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4724 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1341,Z5954,Z1341,Z1341⟩,⟨(R u49 Z2544 49),(R Z6896 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3589⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4902 u72 72) u120 120) u126 126),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1630 u24 24),Z6148,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7117,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3799⟩,⟨⟨Z590,(R (R (R Z5099 u78 78) u87 87) u120 120),Z590,Z590⟩,⟨(R u102 Z1956 102),Z6486,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3087,Z7428,Z3087,Z3087⟩,(R (R Z4048 u72 72) u126 126)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5668 u36 36) u112 112),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6656 u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3270 63),Z7665,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4466 u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z4750 u72 72) u126 126),Z88,Z88⟩,⟨(R u26 Z1397 26),Z6008,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2598 49),Z6979,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3641⟩,⟨⟨(R Z377 u24 24),(R Z4964 u87 87),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6260,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2883 u24 24),Z7137,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3860⟩,⟨⟨(R u15 Z630 15),(R Z5166 u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1980,Z6524,Z1980,Z1980⟩,⟨(R Z3120 u108 108),Z7569,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4114⟩,⟨⟨Z1023,(R (R Z5748 u96 96) u112 112),Z1023,Z1023⟩,⟨Z2241,Z6711,Z2241,Z2241⟩,⟨Z3353,Z7696,Z3353,Z3353⟩,(R (R Z4534 u96 96) u109 109)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4810 u72 72) u87 87) u120 120),Z141,Z141⟩,⟨Z1466,Z6062,Z1466,Z1466⟩,⟨Z2652,Z7055,Z2652,Z2652⟩,Z3690⟩,⟨⟨(R u26 Z465 26),(R Z5010 u96 96),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1814,Z6338,Z1814,Z1814⟩,⟨(R u113 Z2956 113),Z7297,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3895 u72 72)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2028,Z6560,Z2028,Z2028⟩,⟨(R Z3200 u46 46),Z7596,(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R (R Z4174 u78 78) u112 112)⟩,⟨⟨Z1141,(R (R Z5784 u36 36) u112 112),Z1141,Z1141⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6806,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3454,(R Z7743 u108 108),Z3454,Z3454⟩,(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4700 u109 109) u120 120),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5864 u109 109) u112 112),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u113 Z2530 113),Z6873,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,(R Z7848 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4867 u36 36) u72 72) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1519 26),Z6122,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2727 113),Z7100,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3763⟩,⟨⟨Z562,(R Z5049 u109 109),Z562,Z562⟩,⟨(R Z1892 u38 38),Z6447,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3051 127),Z7369,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u15 Z766 15),(R Z5606 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2112 106),Z6623,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3257 127),Z7645,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4732 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1364,Z5970,Z1364,Z1364⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6923,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3614⟩,⟨⟨(R u15 Z305 15),(R (R Z4910 u78 78) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),Z7121,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩,⟨⟨Z603,(R (R Z5134 u78 78) u112 112),Z603,Z603⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6491,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z3092,Z7444,Z3092,Z3092⟩,Z4072⟩,⟨⟨(R Z969 u87 87),(R Z5707 u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2191,(R Z6682 u108 108),Z2191,Z2191⟩,⟨(R u63 Z3274 63),Z7672,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4494 u109 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4758 u36 36) u72 72) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1404,Z6022,Z1404,Z1404⟩,⟨(R u49 Z2609 49),Z6986,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3649⟩,⟨⟨(R u1 Z415 1),Z4983,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1783,(R Z6276 u108 108),Z1783,Z1783⟩,⟨(R u49 Z2921 49),Z7146,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩,⟨⟨Z676,(R (R (R Z5187 u78 78) u112 112) u120 120),Z676,Z676⟩,⟨Z1990,Z6534,Z1990,Z1990⟩,⟨Z3124,Z7575,Z3124,Z3124⟩,(R Z4120 u126 126)⟩,⟨⟨(R u86 Z1058 86),(R Z5762 u36 36),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2261,Z6733,Z2261,Z2261⟩,⟨Z3375,Z7704,Z3375,Z3375⟩,(R (R Z4542 u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4828 u36 36) u72 72),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1479,Z6068,Z1479,Z1479⟩,⟨(R (R Z2671 u20 20) u36 36),Z7059,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3699⟩,⟨⟨(R u106 Z500 106),(R (R Z5016 u36 36) u109 109),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1847,Z6404,Z1847,Z1847⟩,⟨(R u26 Z2978 26),Z7322,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z3959 u112 112)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5472 u36 36) u87 87) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2039,Z6567,Z2039,Z2039⟩,⟨(R u63 Z3234 63),Z7622,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4182 u78 78)⟩,⟨⟨(R Z1154 u24 24),(R (R Z5788 u36 36) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6817,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,(R Z7754 u108 108),Z3462,Z3462⟩,(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4708 u109 109) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5874,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u113 Z2534 113),Z6885,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3542⟩,⟨⟨(R u65 Z237 65),(R (R Z4882 u72 72) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6131,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z7105,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3769⟩,⟨⟨Z578,(R (R Z5053 u112 112) u126 126),Z578,Z578⟩,⟨(R u102 Z1900 102),Z6453,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3062 127),Z7397,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4032 u72 72) u109 109)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5630,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6636 u108 108),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3261 127),Z7650,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4450 u109 109)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4740 u72 72) u96 96),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1382,Z5990,Z1382,Z1382⟩,⟨(R u113 Z2568 113),Z6961,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3618⟩,⟨⟨(R u15 Z318 15),(R (R Z4918 u78 78) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2849 127),Z7127,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3828⟩,⟨⟨(R Z614 u108 108),(R (R (R Z5144 u78 78) u96 96) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6496,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z3096,Z7452,Z3096,Z3096⟩,Z4092⟩,⟨⟨(R u84 Z1004 84),(R (R Z5715 u36 36) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2199,(R Z6688 u108 108),Z2199,Z2199⟩,⟨Z3320,Z7686,Z3320,Z3320⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4800 u72 72) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,Z6028,Z1413,Z1413⟩,⟨(R u113 Z2623 113),Z7000,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3666⟩,⟨⟨(R u65 Z434 65),Z4989,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1788 u36 36),Z6291,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2930 49),Z7157,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3876⟩,⟨⟨(R Z695 u46 46),(R (R Z5442 u87 87) u126 126),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2004,Z6540,Z2004,Z2004⟩,⟨(R u63 Z3136 63),Z7579,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5775 u36 36) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6738,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3397,Z7717,Z3397,Z3397⟩,(R (R Z4550 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4839 u36 36) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1497,(R Z6084 u108 108),Z1497,Z1497⟩,⟨(R u84 Z2683 84),Z7066,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3729⟩,⟨⟨(R u15 Z519 15),(R (R Z5020 u36 36) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1854,Z6410,Z1854,Z1854⟩,⟨(R u106 Z2994 106),Z7341,(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5500 u87 87) u109 109) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6580,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3242 63),Z7631,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R u26 Z1239 26),(R (R Z5828 u109 109) u112 112),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u49 Z2509 49),Z6829,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,Z7766,Z3488,Z3488⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4716 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5927,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u113 Z2540 113),Z6891,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3572⟩,⟨⟨Z247,(R (R Z4896 u72 72) u109 109),Z247,Z247⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6139,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,Z7111,Z2753,Z2753⟩,Z3793⟩,⟨⟨Z582,(R (R Z5089 u78 78) u87 87),Z582,Z582⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6466,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z3082,Z7420,Z3082,Z3082⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z917,(R (R Z5653 u36 36) u96 96),Z917,Z917⟩,⟨(R u106 Z2171 106),Z6647,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3266 63),Z7659,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4746 u72 72) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1392,Z5996,Z1392,Z1392⟩,⟨(R u113 Z2575 113),Z6972,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3633⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4956 u36 36) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6248,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2871,(R Z7132 u108 108),Z2871,Z2871⟩,Z3832⟩,⟨⟨Z618,(R (R (R Z5153 u36 36) u78 78) u112 112),Z618,Z618⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6512,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z3108,(R Z7482 u108 108),Z3108,Z3108⟩,(R Z4106 u112 112)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5730 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2236 u108 108),Z6706,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3327,Z7691,Z3327,Z3327⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4805 u72 72) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1440 84),Z6050,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2635 113),(R Z7028 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3682⟩,⟨⟨(R u65 Z449 65),(R Z5004 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1799,Z6310,Z1799,Z1799⟩,⟨(R u113 Z2946 113),(R Z7166 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3882⟩,⟨⟨(R u15 Z735 15),(R (R Z5453 u87 87) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2016,Z6547,Z2016,Z2016⟩,⟨(R (R Z3175 u109 109) u126 126),Z7587,(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩,(R Z4166 u78 78)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z5779 u36 36) u109 109) u112 112),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2318 u46 46),Z6747,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3434,(R Z7726 u108 108),Z3434,Z3434⟩,(R (R Z4574 u36 36) u112 112)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1503,Z6095,Z1503,Z1503⟩,⟨(R Z2694 u120 120),Z7072,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3735⟩,⟨⟨(R u79 Z543 79),(R Z5033 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1865 u108 108),Z6416,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u63 Z3019 63),Z7351,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5507 u87 87) u120 120) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2095,Z6594,Z2095,Z2095⟩,⟨(R u127 Z3248 127),Z7636,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4354 u87 87) u112 112)⟩,⟨⟨Z1274,(R Z5835 u120 120),Z1274,Z1274⟩,⟨(R u49 Z2516 49),Z6840,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3496,Z7807,Z3496,Z3496⟩,(R Z4684 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4694 u109 109) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1287,(R (R Z5859 u112 112) u126 126),Z1287,Z1287⟩,⟨(R u113 Z2527 113),Z6855,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3506,Z7832,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4864 u36 36) u72 72) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1512 26),Z6108,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2712 49),Z7096,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3760⟩,⟨⟨(R u79 Z555 79),(R Z5046 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨(R u127 Z3045 127),(R Z7357 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4010 u36 36) u72 72)⟩,⟨⟨(R u15 Z763 15),(R Z5602 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2105 u42 42),Z6608,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3253 127),Z7642,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4366 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4726 u120 120) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6898,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3593⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4906 u78 78) u87 87),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1631 u24 24),(R Z6150 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7118,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3800⟩,⟨⟨Z593,(R (R (R Z5101 u78 78) u87 87) u126 126),Z593,Z593⟩,⟨(R u102 Z1957 102),Z6487,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3088,(R Z7429 u108 108),Z3088,Z3088⟩,(R Z4052 u78 78)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5670 u36 36),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u106 Z2182 106),Z6664,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3271 63),Z7666,(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4468 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4753 u72 72) u78 78) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1398 26),(R Z6012 u108 108),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2606 49),Z6981,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3642⟩,⟨⟨(R Z378 u24 24),(R (R Z4965 u87 87) u126 126),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6264,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2884 u24 24),Z7138,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3861⟩,⟨⟨(R u15 Z634 15),(R (R Z5169 u78 78) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1981,Z6530,Z1981,Z1981⟩,⟨(R Z3121 u108 108),Z7571,(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4116⟩,⟨⟨Z1038,(R (R (R Z5749 u96 96) u112 112) u126 126),Z1038,Z1038⟩,⟨Z2248,Z6713,Z2248,Z2248⟩,⟨Z3357,Z7697,Z3357,Z3357⟩,(R (R Z4536 u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4811 u72 72) u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1470,Z6063,Z1470,Z1470⟩,⟨Z2658,Z7056,Z2658,Z2658⟩,Z3694⟩,⟨⟨(R u26 Z471 26),(R (R Z5011 u96 96) u126 126),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1815,Z6340,Z1815,Z1815⟩,⟨(R u113 Z2958 113),Z7306,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3931 u96 96)⟩,⟨⟨(R u79 Z744 79),(R (R Z5462 u87 87) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,Z6563,Z2029,Z2029⟩,⟨(R Z3201 u46 46),Z7604,(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R (R Z4176 u78 78) u112 112)⟩,⟨⟨Z1142,(R (R (R Z5785 u36 36) u112 112) u126 126),Z1142,Z1142⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6807,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3456,Z7751,Z3456,Z3456⟩,(R (R Z4587 u36 36) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4702 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R (R Z5865 u109 109) u112 112) u126 126),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u113 Z2531 113),(R Z6877 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3525,Z7852,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z227 65),(R Z4877 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z6124,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2731 113),Z7101,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3764⟩,⟨⟨Z565,(R (R Z5050 u109 109) u126 126),Z565,Z565⟩,⟨(R Z1893 u38 38),Z6448,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3056 127),Z7382,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4026 u72 72)⟩,⟨⟨(R u15 Z767 15),(R (R Z5613 u36 36) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2113 106),Z6627,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3258 127),Z7646,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4430 u36 36)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4733 u72 72) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,Z5978,Z1369,Z1369⟩,⟨(R u49 Z2549 49),Z6931,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3615⟩,⟨⟨(R u15 Z308 15),(R (R Z4911 u36 36) u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6162,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),(R Z7123 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3817⟩,⟨⟨Z605,(R Z5136 u78 78),Z605,Z605⟩,⟨(R u102 Z1962 102),Z6492,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z3093,Z7446,Z3093,Z3093⟩,(R Z4078 u96 96)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5711 u36 36) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2192,(R Z6683 u108 108),Z2192,Z2192⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),Z7676,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩,(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4764 u72 72) u78 78) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1406 26),Z6023,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2610 49),Z6994,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3651⟩,⟨⟨(R u1 Z423 1),Z4985,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1785,Z6284,Z1785,Z1785⟩,⟨(R u49 Z2926 49),Z7151,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3873⟩,⟨⟨Z682,(R (R (R Z5189 u78 78) u112 112) u126 126),Z682,Z682⟩,⟨Z1993,Z6536,Z1993,Z1993⟩,⟨(R u63 Z3125 63),Z7576,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4130 u78 78) u87 87)⟩,⟨⟨Z1069,(R (R Z5763 u36 36) u109 109),Z1069,Z1069⟩,⟨(R (R Z2263 u36 36) u42 42),Z6735,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3378,Z7706,Z3378,Z3378⟩,(R (R Z4544 u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4834 u72 72) u112 112),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1480,Z6071,Z1480,Z1480⟩,⟨(R (R Z2672 u20 20) u36 36),Z7061,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3703⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5017 u36 36) u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1848,Z6406,Z1848,Z1848⟩,⟨(R u26 Z2980 26),Z7331,(R u26 Z2980 26),(R u26 Z2980 26)⟩,(R Z3963 u120 120)⟩,⟨⟨(R u79 Z748 79),(R (R Z5495 u87 87) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2040,Z6568,Z2040,Z2040⟩,⟨(R u63 Z3238 63),(R Z7625 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4184 u78 78)⟩,⟨⟨Z1235,(R Z5824 u112 112),Z1235,Z1235⟩,⟨(R Z2477 u46 46),Z6819,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3464,Z7758,Z3464,Z3464⟩,(R Z4636 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4710 u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5882,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u113 Z2535 113),Z6888,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3543⟩,⟨⟨(R u65 Z238 65),(R (R Z4890 u72 72) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6132,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z7106,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3771⟩,⟨⟨Z579,(R Z5054 u120 120),Z579,Z579⟩,⟨(R u102 Z1901 102),Z6456,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3063 127),Z7411,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5647 u112 112) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6642,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3263 127),Z7651,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4452 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4741 u36 36) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1388,Z5991,Z1388,Z1388⟩,⟨(R u113 Z2569 113),(R Z6966 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3619⟩,⟨⟨(R u15 Z320 15),(R Z4919 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6236,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7128,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3829⟩,⟨⟨(R Z615 u108 108),(R (R Z5146 u78 78) u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6497,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z3097,Z7460,Z3097,Z3097⟩,Z4098⟩,⟨⟨(R u84 Z1005 84),(R (R (R Z5716 u36 36) u96 96) u126 126),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2204,Z6702,Z2204,Z2204⟩,⟨Z3324,Z7687,Z3324,Z3324⟩,(R Z4510 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4801 u72 72) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1428 84),Z6031,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2632 113),Z7008,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3668⟩,⟨⟨(R u65 Z437 65),(R Z4991 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1789 u36 36),Z6292,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2932 49),Z7160,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩,⟨⟨(R u15 Z731 15),(R (R Z5443 u87 87) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2009,Z6542,Z2009,Z2009⟩,⟨(R u63 Z3140 63),Z7581,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4148 u78 78) u96 96)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5776 u36 36) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2312,Z6741,Z2312,Z2312⟩,⟨Z3399,Z7721,Z3399,Z3399⟩,(R (R Z4552 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1499,Z6090,Z1499,Z1499⟩,⟨Z2687,Z7067,Z2687,Z2687⟩,Z3730⟩,⟨⟨(R u15 Z524 15),Z5030,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1856,Z6411,Z1856,Z1856⟩,⟨(R u106 Z3005 106),Z7342,(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5503 u87 87) u112 112) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z2057 102),(R Z6584 u108 108),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u63 Z3244 63),Z7632,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R u26 Z1242 26),(R Z5830 u109 109),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u49 Z2510 49),Z6832,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,Z7767,Z3489,Z3489⟩,(R Z4676 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4718 u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5930,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2541,Z6892,Z2541,Z2541⟩,Z3574⟩,⟨⟨Z249,(R (R Z4899 u72 72) u112 112),Z249,Z249⟩,⟨(R Z1627 u24 24),Z6140,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2755,(R Z7113 u108 108),Z2755,Z2755⟩,Z3794⟩,⟨⟨Z583,(R (R (R Z5091 u78 78) u87 87) u96 96),Z583,Z583⟩,⟨(R u102 Z1953 102),Z6472,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z3083,Z7423,Z3083,Z3083⟩,(R Z4042 u72 72)⟩,⟨⟨Z934,(R (R Z5659 u96 96) u112 112),Z934,Z934⟩,⟨(R u106 Z2172 106),Z6648,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3267 63),Z7661,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4747 u72 72) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1393,Z5998,Z1393,Z1393⟩,⟨(R Z2593 u82 82),Z6973,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3635⟩,⟨⟨Z354,(R Z4958 u87 87),Z354,Z354⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6250,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2880,Z7134,Z2880,Z2880⟩,Z3847⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5154 u36 36) u78 78) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u102 Z1973 102),(R Z6514 u108 108),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z3110,Z7487,Z3110,Z3110⟩,(R Z4108 u112 112)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5739 u96 96) u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2237 u108 108),Z6707,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,(R Z7692 u108 108),Z3328,Z3328⟩,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4807 u72 72) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6054,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),(R Z7030 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3684⟩,⟨⟨(R u65 Z452 65),(R Z5006 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1808,Z6311,Z1808,Z1808⟩,⟨(R u113 Z2947 113),Z7170,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3884⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5454 u36 36) u87 87) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2024,Z6548,Z2024,Z2024⟩,⟨Z3192,Z7590,Z3192,Z3192⟩,(R Z4168 u78 78)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z5780 u36 36) u109 109) u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2319 u46 46),Z6778,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3437,Z7731,Z3437,Z3437⟩,(R (R Z4576 u36 36) u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4857 u72 72) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1504,Z6098,Z1504,Z1504⟩,⟨Z2700,Z7073,Z2700,Z2700⟩,Z3739⟩,⟨⟨(R u79 Z544 79),Z5034,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1866 u108 108),Z6418,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z3024 63),Z7352,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u15 Z759 15),(R (R Z5508 u87 87) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,Z6595,Z2096,Z2096⟩,⟨(R u127 Z3249 127),Z7637,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4356 u87 87) u112 112)⟩,⟨⟨(R Z1282 u90 90),(R (R Z5836 u120 120) u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2518 49),Z6841,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R Z7811 u108 108),Z3498,Z3498⟩,Z4686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21036 ok21036)
